import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x121812)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xe5dc4250)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10616d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x104177) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbd5732e4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61b43584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x123896)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12a824)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xea1cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722a452889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e638c69873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc4d82302)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x72064)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfb5ef25c)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c53867)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c428831) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4688b1)) (.fork (leaf 0x11018f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdd5b3364)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12964b276))) (.fork (.fork (leaf 0x103145) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf75e725a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be35c63897)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1662ac51883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852))) (.fork (.fork (leaf 0xe214427811) (leaf 0x124898)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb8569236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c5b8a7)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a625449883) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf24e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43683d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12f8ae)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de39c71867)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe6dc638a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436869) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xbf57723a)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf55e3258)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61ac2582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629451883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021f43d86d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x104147) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfc5f13e0)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd1d9c336)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb255d2b8)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdf5b724c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2a4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x102151) (leaf 0xd95ab248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba56d236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10615d) (leaf 0xf15db256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4781f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xff5f725e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69853)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1308b0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d239c53867)) (.fork (leaf 0x14624c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe65c5388)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10c16d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x202384688a1)) (.fork (leaf 0x108177) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf45e1258)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x14227448821) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1962ac45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5563234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xecdd2254)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722c454889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7506a)) (.fork (leaf 0x17a2744681d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfbdf025c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10b13d) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1298a2)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x11518f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639471863)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x109145) (leaf 0x11e88c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c62cc51883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb956b236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf05d9256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc29833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe3dc024e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfedf625e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e899) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcf597242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c436831) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1161ef)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101153) (leaf 0xdcdb2362)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e434859) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc05792f0)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d82a)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd65a5348)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394568a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc758730c)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x720d412815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb355f2bc)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeadce252)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61d439833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdfdb824c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x6704e)) (.fork (leaf 0x17a2844e895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12e8ac)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x133836))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12581a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbc5712e0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x128820)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2022043f871) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xffdf825e)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x130830))) (.fork (.fork (leaf 0x107131) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239c63867)) (.fork (leaf 0x18622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x121892)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c668cb)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe65c5250)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10a16d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3946686d)) (.fork (leaf 0x10f18d) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf3de0258)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61b43582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12a8a4)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e638c59873)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11f80e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x73066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfb5ef3dc)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10813d) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x129822)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11318f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x105145) (leaf 0x11e80c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x720dc1a833)) (.fork (leaf 0x1c62ac51883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744888d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12b8a6)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec568ab)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe35bf37c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xfe5f525e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee39c71867)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xced96242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c436851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x114a27)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbfd782ee)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd5da4346)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb6d66234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61dc39833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021f43d83d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107147) (leaf 0xc758723e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfcdf225c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623445883) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd259d338)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea5cd252)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf61d439853) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc357f2fc)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x17a2744d81d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x104151) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbbd702de)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf1ddc256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xff5f73ec)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de39c718a7)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xcdd94242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43b859) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11d88a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c69897)) (.fork (leaf 0xd618c2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x14e29451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd55a3246)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb5d64234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xed5d3254)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61d439833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021f43d875) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x101147) (leaf 0xc658523e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfbdf03de)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720d419825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd1d9c244)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe95cb252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1422744c895)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13c848))) (.fork (.fork (leaf 0x10c145) (leaf 0xc2d7e23c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x1422744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf8dea25a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xee1cc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10315d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1660d419823) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x122814)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c434851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e42c839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102145) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124818)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021f43685d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc7d8830e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12f82e)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3182b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x123816)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeb5cf252)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622a452889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc4581300)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x17a2744a88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfadee25c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10216d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12589a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x125643484))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbcd722e2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c828)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1288a0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1322240c809)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xffdf83ee)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e944f143998732276a1dec79912f623aa1ddc78f0fa10ede405824087670c7c4ee43a184aa13421cec64b13c10e6e2d189da87331adc1c643958926279a051c9db0b46028a118c835046220ea1c6c9db13321bc21c5c7a110690e2641e8a8110750e060ec89d886ef25e44a389c286bf235c46c824086bb22bc45989f286ab26944ed433d908a0cf21a0c347069208fa19ec84904890c6608f812104850c4e3f787f304810c1e4cc89da85ff0d141a1823e85fb0f141e587ed11110bee72d8e6a84df09bc65a42f984de32ca17bc26f19610bd61378cae85e709bc65640fd81fa2f2a178c0fd17910bbe07e8bc685db03f45e242e581fa2f0a12dc25b17790b3612d8bba8597096c5dc42c184b62eda15fc25b1769097612e8b9e857b09745ce42bb84ba2e6a15cc25d17310ade12e8b96856b0a4459c42b385222cda158c29116690abe1488b328557060c58b426b84d62c1a154c26b160909b61368af8852709b457b426195d20a4c1308ada854f0a4c56b42a593a20b9214ec9cd059905664e6815881472744051403d939a00f214dc9e10f2a24844774297849216043fc8574852b33243d28cca84df32a40008caa84d31bfc38087030e0a09143f187e713e5099e0ea89d882ef27440ba817684c7015c4ee425f810e01f212ecb9304962e5212dcbb1176605d64ec817513b619544f142599742289c5d140fd977e093c5e040f381e62da2005c00b16f22da412c800b04ca0a445bc80fd16522ce45a5800b16f62d845aa4259967a287c59f40fd96d22c7c50b8b2080170a5407e829116760994596826f163a09ac586825d04b6097c131826704b2002c7348e671539002e0058aaa84b3096455c426784ce2b0a131c26315a1097e12f8ae084b7096c578425d84d22bfa07ec29104ca060c135826d169e2d4459e8b3f16722ca45958b1f16322c1c57c80fd04c2097456c8adb15aa2b240c28ac681fb2ba407e8ae2852b2d945aa429385262b141238ac6852709745644291965e09345984265830609bc58d418385220a4c132826104ba2bac5768ae515b22b6c56a8ac903062b1a149c26d15f50a461358b0884df09bc136826915f909be1358b0a84db2bcc0018af484d72c041248b0284d3096c1328aee84b7097c12d8ade84bf098c12f8ace84c7099c1318ac084cf099c1348e671cca2a6a134c00b1551099e12c8ab684cb096c1308adc84b7097c12d8acc84bf098c12f8abe84c7098c1328e651cc62a62132c00b154d098e12c8ab484c3096c12e8aca84b7097c12d8abc84bf097c1308e631cc22a5a130c00b1549097e12c8ab284bb096c55d825d04be397c72e8a9284bf002c550425d84b22aba12dc25b04ba398472f8a9484bb002c551425b956209664e88aac8017273454f40098012293c00542578012293400542558012292c00542538012292400542518012290c0054007801228ec0054005800a280c003424f800a2804003424d800a27fc0034003800a27f40034001800227ec001424b800227e40014249800227dc0014247800227d4001424593a6273c4f7424393a227344f64241939e274c4f5423f939a27444f4423d9356002a11dc951001508e645f800a846f1ed400342358f66001a119c7af000d08c63d58006845f1ea4003421f8ee2002a10bc669000d0856333800684271994003420b8cc2001a104c65f000d081e32e8006840b196c00342038cb2001a100c657000d07d631a800283a718bc00141d18c5a000a0e7c62b000507363138002837f16cc00341bd8b5e001a0d8c5ab000d06b62b78002834b15b400141a38ad2001a0cac563000d06362b080068317157400341898ab6001a0c3c5230005061628c80028307145c0014181800e1454002417f800e144c002417d800e1444002417b800e14340024173800e142c002417180061424000416f8006141c000416b8006140c0004169800614040004165800613fc000416389de00220a6c4eb001105262738008828f133c0044145899a00220a1c4cb001105062638008827f1144004413d889e002209dc44d001104e6225800882671124004413187b60022097c3d9001104b61eb8008823b0f54004410d87a60022085c3d10011042617f800482070bf400240fb85f6001207cc2f90009038617b800481bf0bd400240db85e6001206cc2f10009035e177800481ab0bb400240d185820002065c2bd0001032615d800081730ae400040b7856a000205ac2b3000102ce158800081630abc00040af85520022056c2a7001102ae0c680048153062c00240a783120012050c1870009027e0c28004813b060c002409b8302001204bc17f000902560be800480f705ec0024079828a000203bc13b000101d609c800080e702e40024071816a0012037c0b3000901ae058800480d302bc0024067815a0012032c0ab0009018e054800480c3029c002405f80f6000202ec0770001016e0388000808f01bc000404580d60012021c069000901060338004806b0194002403380c60012016c061000900ae02f800480530174002402780b60012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xae428d8c968573144c65242af85ee0abc28d8c94855f144c65142a985ea0aa428d8c928553144c65042a7854e0bbc1368ba905950a9e0cd8bd485270a4c17682c105722e9a149c19b17a5075615781d50a0a0aa414982a70a2915c601d89d487cb0f944f188cf13c10f2e1e589dc892f09242bd857480fb0924042807c88af092c22b42978ba21ab414b41c7910a29a444641c593ae071451281c68927279c24b8a41092507460e889d68177093405d456f892e279a247c48f13cd126624c89e6880310044f1456d8df2276a2b5c6f513b515a637b89da8acf1bcc4ed45658d1e275a1b2c36513bd158e000878a8ac3094c4a9455f91da27822aec91913c5095612a89ac8ab700143db44f384ae13ca074c0e913a9156641089de8aaf20744ef42c380020b0a2aac81f13bd094612888c68297092c0a5436386c6277a1b3c36713bd0da61b489de86db0db44ef436b86d6277a2a9c24f0cd51546124807c81c7038c4ea40ed81da2752072c0e513a9039e07389d481d703ac4ea402f848e00ba0edc1db13b1100e20189e28a9f10244f14407880e278a202c40513c5114e129845283af075c4ec41cb8396275a036c00300d9070e0e189d6886710cc4f2442d885a2792218c43113c910be21789e4855b092c31b4007800e0ab218ec31d13b910d621a89e48a9b23bc4f0454b8d16275a2a4c68513ad151e34689d68a8b1a1c4eb454391e627822a0c25713850c8e19189dc86370c6c4ee453f92ce279a29ec8e913c114ee4b889e689f725b44f344a792d2279a248c49113cd104e12485748013002427d440d881a104c4f842bb95061f52158c9e11282129c264403b807614fc4eb426d857609b45c38b7f16fa049c4ea426d856227545aa8b5904da2cf40618b3e8a7331fc1438c7c8a6b35b423e8d6e8a670c0c184823e8a5f220c5418888877b0ef44f0452d93ca10cc51e84308a2b145457345098a1238ba294c5091c590ac61588b728a0b141458941d583aa2c8a293c9df0f32229c40d452598a61c1c62a45239ada212c6b7452184ca22dc30481128a3f1f643eb894113ae00ec4ea451d86160c14442451b991e099464645198de2276a28bc9d501ca286407144378b9e1cba205c7430e610e7603b807504cd07760ee89d886f309944ec832180ae099a159c16d13b10aae423884313e50a860c98436852314c43e842658542276212ec40b13cd096e07e84c084b30de442589de83070c844ee4157848e149a07ec157073a275a079c7f90fea0902078cd1b066a3472066c887150e220a005c2590a2e03f412d826b175e097415982ab0016060c1328291171e2df45c88b3d16aa03c459e8b7d161e03344ea40f1962e2cac0798b3d16fa03c458f40f396722c9c59b8b4d16c203cc5ba42ab85562d1c5aa8b5c85672d541598b6116ee002c5c8451783362f6212ccbed17d6145c5ed825917b9145e1358bab059a0bc415ec19b17ad09ae15e851705622ddc13582b316c5145e5c682b116e22da45c58b7f14462df2158c26b16ba2d52136c261168509ae13082ab1691098615885170a3209ac136851504c114662828b148a2f0754592451593ba2764572805915c5144e64d80071939144666b800519b1143e672830b19cd14366cf88b71b39142e4f08e0312863802284c9e11c56129c71445079c96095c72642b59ca6002472a42b385562d3415a81d504ca2ca2155c2b30a0e1414155450783aa2c9a282cb0f13aa024c588419b979a066c5e68671179d066e4eb8bcf0336279214ac9dd1996332414a82e313c5140e04589d48a03059c0f181dc89ff27640f3804b07010766629827d18a9075658f839b164102564ec81d5012a076227ec24d0485139e4f387f709cd13e66f284111bcd13de0d1824489eb27844778a7f11e113c60308065044d13be039806f044d13b625389e0892b12544f344eb8d12275a274c0530635129e4bf84a713cd139e4bd88c912e10a1e3a6828713ad07264eb819313ae05540f181c889c30a2c07444df87da0fac11f44db887210ec4f844d18fc21fac12244cf93be1e6444b87f712f6132a185c9e506162772266c9df103e29fc41044cb9036277a264c8eb13c1131e6f289251bcd13061138a0d045512f61858430897710cc4f244b98d361a844f944b793b2277422183810636075406b809504850ede40683b6896b26644ed403180622752258c6b50d6612be3dc82408953202c244c7b91109121e3af86b70e6911f642b885104890c7e18f89dc88e7302460f447193ca0f7c215446f894a129c232c82313bd0fde4f283df08550f3e41f8a61107907460e883ce8403276c4eb820107ee1be222ec66d08af18fc31b442b88562792228c9e3132a0d7c48c444f9c26094c70a444d9a7e3552225cda904a236aa21fce35087d11263cc89e0888f28fc24b44458df6276a175c44705d5110e18f89dc8407080c71f443f840638f220ec91f123a27ca205c499146a123a1fcc79d13c108264eb868904121a1a1fbc21304161a12100c20113ad0fd619089dc87df191412243dd864227721edc4a5092905e6223817887b3214c4f942039c72095471d42018402080c34243d78d821afc12043c390120f0a1eac9db10020e344cc82310dee081412243d3837e09121e8c17507310f3e0e686868787201c12041df83be2762152c2a5077f) (ReplayFast.packedGroup 6 0x14622cdc75f0d6a166a34ec9250836278a2c5c09113a9002e352858b0d762fbc358869d00151aee153800a8d6318d45ed46a793ca36d41f28db68d4b2e8407e8ba283ab07544ea43b187622752350ce4905691a76136826a8d3713441d94049809200c401746999a0e343a347c937126a0912346c3ad075e27c2345cb7f024e2df2344c9e10f2a1f6411b853c8d0f0e9c1cf46858f1e1322315c8970c55034e06e80d306c91a0602986748cf308d4117883e8ceb00dc017467391420e9c445466b92862782334c2df0585199e11a822f10711996084837f0485189631287d88cc70cac12146618b4220d232fcc0303f2301232ecc530e16315232dcc0f0cb32fc4160465782ce101a32acc0d181e18d45ed82c08c9f35846ba459b8b361462130cb5504c1192e01d80e485f72fc415389d91822304c31a8bf917b609b20eac2fb00760752321cd250c7733ec687463998061a5c60246379bca24dc6f3402d81d200b40724635980607ac60246278c4e276a319cdc71bb118c66148c308c5f314c3868c54840b15a410285188c5b11940de84ca8c571e6c0ca4629996e0fe465c43b19b220ec46c946278b3220ec0df85688c3b1bfc30e462594aa1f5a311c647124614f2302c9db0e021812310c2ad0481187e33889d68c3b1c144f9461b9aca35e203fc07f0aa118666bc8d8885c30b84161418d8a8a06342a346179b9618566ee8dec85e3096412142bd8b8e14341018583057a10fc17846138e060912308cc31188d183e34f85488c1b085c103856c8c171e640cac7d1032a1f62303c4a50921149e4ef87991316132a063c9df1316149a062c0c5018e08fa302c6510ad9180e0c9842a8c031cbc53987348bff0844106830c8bfb0a1c39a45fb832e08fa2fcc66f0cda09022fbc53102ad17d60a885f382da052a2f8c9df0b02262c2f645ef8cda115a2f6c9df0f320dda2f5c8cb119a09022f4c78f0ac5179e019804101d5179649089230489178e4f1899713b517864f384a5042212522efc75f13b517764ea8283010a03922edc75d0e7a1cd2147c28f0e690f9e1f483e7047d17660f181e70485102620489e28baf067c01743b18762229c4ef430d861a0c3c11f45cd93aa00ec450889701ca172e04889de8b9323444698240841f083c0a8822486ef277c44b84ca84af227412b875506ed15fe4ea80ed141e039a2bec08d01d115ee6e28dda8af337146eb42f59b72365417a45779ae2360a2bacd491ac515ce6a48d5c8a37348469b4513852a342a287ccf71a15142e67b8d108a13144c287450798b231b21e8c3d1188513966168c4289c730b462442e585ca307a0cdc19b17f5130e5f08bfa85e7066c5fa42c197c22fd2154c2a90afe348a154c2950a36343214ac29505520b041798cbe852b0a5467c42a989860aa42be8c84898711742bd8c6e88bb102c2bc8c5a88170f442bb8c4487a30f442ba8c2e87a30b942b98c2085cb0afc1728c0a857f066c15f8bf684bf092400982ff04bd066e15b819b17c50f360c981a10816275a19dc24b11a61afc22e42a3873609941e8415f8546057a16ac3cd05a90b4e26182d282b7130c0ad433989ca0cea174c4e505d10b3e27183388527138c167426184c22db4149850b17090ade13082b70a0e2dba227c44f0a11145628a85088b0b113c2c245c78a2a16122e2cde31be5170e6f08df28b83378c6f845bf9bc237c22decdbf1ba116ee6df8dce8b73363417c45b79ad635fa2dacd691afd16ce6b58d7c8b6335a46be45af9a7e355a2d6cd411aad16ae6a08d548b53345c69645a79a3234b22d2cd191a5d168e1778d028a231444682426f98f209ba2cecc7b04dd165e6288c648b2b313c632458f98a2319a2c6cc271871002e0058c168b17002c60a42618b1609845a2458b96822d6a15ace4305690bc672082b4859b390c72342bd9c82391a135c26b17fd0a9e1358bfc801709ac0058c0084db0a9c5f2426b8b160af417882cd04da09ac5d6458b854e2fa22c3c2a717cd0ad672282b4840738dc10145099c4e14222c2ce250a1114a671185288b073884294444f9bfe113a28acdfd089d14366fc85148a0b37dc28242f99b360be217bcd9905ed112e6cb844b0a1a368a225c44b1b5d15fe684851b852a33d2177ccc505dd144666382ee85db330c17642cb99820b2a287ccbd05810a56179850f0a2232ec14a8ccc8a23144466d450f8a1e33a2137cc8b04dd0ae664482b8855f321c157451399060aa2179c57d05e6144c640851b1921144e2898c9e8afb31ac2bdcc570af331042bbcc2b0aeb30742b9cc0705cb2fcc15fc19b17bd0ade5c182928337142c0cd82e5057e2e945c082b68337066c5e8450b96d6141e5a08b5683ab2b540ea42fb95a6075215ac2fb056a141c72842b5856a396217dc2fb0a16141c727450b856a395a227c44f1c22142c704444f889e386a28ac5151c1e142c7034515889e3862282c5051c1a142c7024505889e385a17cc2f90a1a369a17cc44b1b650bde17b850d1b490bde2258db085eb0bd42868da085eb112c6d642ef85de0bd414a8cd485eb144467142ef8a1e33c2176c2ed05de0a5466942ef8a223382176c50f19dd0b2e16582ed052a3342176c51119bd0b2e2878cec85830b041658295199d0b2e2888cdc8583143c675426f84de0b0428d8c988583144c65342b985f2))) (q (ReplayFast.packedGroup 6 0x120c4ad80cf12f62782067c24b076e277c29783cb0f06283c1b389dd07f2033c4be89e0819f1dbc4eb860104ca27844a0854d01fa089409980cf01ba121c3c081148f07277c04883688f03015c4ec47698056137422f84830ed225643c0876912b2137436a478193be1eec44289d5114202441b447698ed200ac26e845f090625944ea878101221b543dd870d06d11e0636a89de8e9305ac0b287488ed320043b4477f8ebe14623b4c72d12e51d0602b84428e1b228444243bb8e822782015c4dd00560eec386876907ae277c3fb86d48ed3275438683bb09ba00ac4ef87f70496117c242852f0daa225c1e58241110a0c2c3b486010efe1de40ce89d88eff1da4300826513ba27640ce876c8efb27643bb876c8ef309941e5877793ba2764027831f008a0e023b4c9df0fee275c3b4876f13c2024c4bd85ec8ed3277c3fb87688ee327844bd88c90e81024e04989d48ed317c44f047558d1e000c121474f809a090a3a4c7430bf21cc23a0c55f14da150a392c6b7132e25ca38dc2b302951c363dc83bb09ba00ac4ef87f7112e2212228c04d02310eee01585d30ba2277c3fb89e10b9225ec4ed86b70e5a25ca110c7a10ac504264be8972805700ac38d84dd08be11fc236848509060eec214877113ae1d541dd830b04962004228870d13ae1d0c3578755049601d411089e112fa1c9435785d302121dd43bb82428e4b180439887490cde1c92386c74f02951146228807501fa27843b488851142225c4a0836501c2090c386866f0a6215143a687670a2d1c364ee804d13ae1c3421183d70c020994133470d93ae20043bd83d70c02099413344518eaa052c11382250e5a0a1c22886b713b511460ba8801061611440ba88010496174c2e8824113b205b44f1835f0f420f0c2b187790ab911463008731110a1d2433788a1112e11441b289db0b3e03842b582430e1a1c2c001847d0e8209123bdc8d10ed51da640085d30ba209042dc84238f42108a228c24b048205d4159876913c611441af83c30ac61de647389e08eef00cc3a9410981b204244f0840112fa0f0a3bac9d903b628240ee47558eaa053c0a54773812e089a3b8c9d502a21dbc3a7814a890f173c243476f82a20a0c112476d80ae12da3b5c7b90bd11da63d087a313c60acc20044238f4610021ddc9d9033a10c21b8c6710861083e19889f082670a2c112412f8e220c62015c71b09ba134c26b845f08fe11b42428423084204bc10789d70056174c2e881330ba2092c2e9824113aa1754091828113c203a42bf8945114200ec3dc83ba8267092c120813313c100ae0a5814f06e203ec12180450056076a099c8010f7216e409981450ec91d9e019802703b51d1613286f10c0104be12580750e9e089c1128147012e02bc09787150ba61744120813313c104be097813906e1121e24389da86e3200429783cb13ba0c7c39c804d0e8904be4f8812f02160dc412189dd009a0c7a099c7b90b721d9c09987648ecf27c409787a30e711d963d087a30a9d1a164f082410b921a123b1c8a1112e0d923aec5d30ba212ba3acc24106be1e843dc85628eaf17542f3474f8e9e27823aac16113b1083e4f0815102961cb43aa86af041e0a0c4ea4755900205443aa897d12e623244f1816d13b11d56112828313a91d4e2ea871f01d9178e0b685e28ea309942b6474f92fa1abc400872d12e623244f1816d13b11d264ec826513c60acc37d81dd080200a43a2c0d904851d063cf88388e7327740c18a0b06451cb64cc89da8e5323244ca89728e4b23241e147218e6a09940ef471f8242275238dc09113a9042606c810913c223242a74717822a018c08847158ba60eda1e1c995078625ca389c7d9032a08d41224711844a027c11445e1824604944f8405980b227722b7c9e70ade0fb42f084de8adf279c252856f0932083417f45e185fe1782171c2e313b91c3e34582b68d4f12941b2438391420f2c1c1888c8d4b27640b381e303b516e62e485e8857b27847058ddf0b8a1bac15e426d8d4a2fc44ec89d717ba18d41368bf918190bee35282fa8b0f382c15e45159c1614521d8c3b10b710bd635383b105e91416705850488970ec422545098d4a161a14ac6290a110756352862903aa0a5468842cb8c520b2a176c62905d9168e31485a2854f1a9415347098d4a09b20cdc1d50d4a066a135c6a504d5144e0ea86a50c52144a1e8c6a503aa0f42205c6a503aa102a154c1d50d4a18a41548d3685e7075435282f288bb0754352845d18d90b9635281d505c90afe35281d5057d0ade35281d5056d098635281d504c11636005858c8b8f382c2e3444f9c16113a2c2ce0b0b091436705850c8b7b1a9c2de45bb8d4e16ea17bc3b105ed0be61d88d8f05f11c1e3538dba8dff1a9c6de46fd93aa048401c80ec8aaf03ac50280e88aab155c53d85548df705b413346f981c2090a275c9d70aca29b427546f793ca067c21546f598a609ec62a46f385c620fa29fc9e70d6e266429f46f18d6e276a377c59910711bb635b84870ebe29cc39746eb9bda37bc2638dd51bb11ba66f2868f1bcd1b9e6f28de7125a24cc1ae46e583aa1a945f882e48daf0a0c07244cb8122024c26546d58f761b4644b88848d9b27540738a0d01d51b266838d2b0d8f343c6798cfa8d8b349c679850e8d87080c35ec583087e1a8235dc56714ea) (q (ReplayFast.packedGroup 6 0x279426b84d30f7e30f44ec866f100a120c70f89dd00ae1f1c1e587a502260a6471880bb0116275205dc53918d21bd46148c19167e098432a8c231862311c62e8c71055e0b2c17d8c25186a31342e58c7505720bb46808d071a261b242c6859704de14442d28d331a7a16b46ac8df51b82360405d84890d420dcc1bd834f0b6227c46a283b10aee35442dd8d651af2362417b86ff1b9608ac383844b1b0a35d46b08d4d1a7634946878cf319f512264ef889709111f1e52088050a5d0c461888d1a8f8b225c28e47c1980612e460247bf823e27523dec06f00e608a23dbc7bb0f721e92034c06900e208a23d2c7af0c0209943d247a38f4614823d7c6b50d6609023d3c0730f4d1ea603887a784520a1c3d446eb842a0912350cd6d06fe35ba095cb7f02562df22e2ca41100a14ba115c9e11b82371c6ef85c50b8e080c350843f0b061bac286414d8902116c3ce87b7029a1ebc23d8a4113ae276c4ee822b0f6a0a1c27888050f7a1efc27784f104560a1c3da89d913ca023c1a1866f100a22842978a83112e0f2c45a89d506c61e9c08c83f90bf20c842f989e30f42158c2f589e08f7f221444483cb0f4e1ee42fc47bd900a08ac4ef87bf0f7a14ba3dfc89711091e76034879c8f7b1ed414384f107961e9c3dc85f88f6f276402b89dc8f6b0a1c35ec73314ee1cc232dc7350e661ad42fc46198dfe359430c82f6829b116c240865b0902116c03884f10b9e17540a683cb022e046450489d8829b116c24084f100e2173c2ea87af00d6276c11282870d7a2d540a6465b898227522bdcd751ab235822bbcd1b0f663472199cd1d1a360cbc4ee414d94822014699853918d230f4614848118322cf45b4826105f6309461a8c4b0f5e2f6c0388b7d0e12066c32d8c231862172c63a82b905da1bd46238c5d18e20abc1658d010dca1394283829519fa345422d84ef00d62234679850b1a5634f42c6859504de14442d28225029a09c413c8d6d08d238c46c084831c3e27946fa84d71ab20ccc44b8d44866711342d88d51076235946bc8d8905ee1bfc2de82f593ba341c2878d271a7635346b08d751b0a112c3838dcd0af60bd42bb85730a36346c68e832f066627c23d9c33313b91ec62bb82f48d7b17542e789d70ba21af435987b90ef11af64ec89dd00ae046c13287370f7217e22bdcdc91bbe17146e085c70af6080c6f786bc8f5f116c24087af00d6089414189d48f5f13044ea47ad93e207a41c047ab8f8634723d3c6b50f4d1af628686bc8f531ccc3988a7713b512be3dd84ae8f4f1cd413287a58ebe276402b81128f47015c4ec479d80e2089a32ac50917e22fe432a89d88aaf155c4ea479b81f6090a115c22500d608aa3c9c9db187a14946238c5c8e1f27545aa870e8f17168c63a85a90572113417685b119fe0ec468985bb1a5216fc69e85c71aa2080c6b286a11af210fc3c4cd890b060bdc3c3c50d0c2f1bfc30b45018a0227623c2c9e10c8a13223b6c7ff1006090238ac8030b3e104a368c2b306f110360918125081a0c622cdc5cf0b35172e6318c3d188d12a644b87f70daa12a4120459b900222d4297447f8796200429744498fee1b421e9c65d0c5e09121dfc41713e10b8e17183be83ff08142b483d3107107f60fe81ff13e10c8605e80bf047d054e0228242819f1bfc6e5402b93aa00ac26e845f09061e140a980cf064211244f0847f02a2275a190c9e110020c8223fc0fd00ee18044a0826509920ef44ac80dd0a5e0f2c3c1814f110a0c2c3bb824301aa037c39c43c38e8e24f42a043218e2a054c241845f09ba00ac4ea824b0eda054c26e80cf090611fc22f802b13aa1e1424283c312fa25ec2e589dd02661dbc398873513ae2764132859b0ce2178c19043c38786278c2f989d88edb09043dd878311090f0e0b2824b0785033e38a815308da11fc3c280cf049612144b0895d0f0e1eec12087890eda27823c4c07513c223244f1840701421064200824305c6000c3478593107206f4209478782a613744b0848308be00ac4ea878311091db6464876d13c51c560a9848308be137401589d50f0612a20a9c5d10496174c12087b9090611b423f845f0056054c38a878711a227823c3c56308461e8415989e28f0b1adc4ed4783912e172c3a44781895222143dd83d68e3702442674419883224944f140cf93aa033c01584dd08be11fc24284830e362784464876d13c51de62e985d104811db62f989d886ef024404983768b3727640ce814b02ea276c2e8859b0a5e18041e582650f020e6c20980930e92221418589dd0ef21db23c0c3cb13ba015c3b4c1111432044a2f9c19d0be51d26450889706d11cb62e987488e3725844ab871b0ba617442e489e08e371c6c450889713be02441b4471b80ee22144ee84bd0cd6112407e853c88930fe422480dc819f11b412580cf0ba61744120847f0e36108c3d082b313c51c6e241845f0056092c06787150ba6174412081530f72158a2afc6b7090f26644b941538ba6092c2e8824113aa0fe43c680dc819f275406784870abe0fe40a983bb13ad157e067876908fe12142af819d13b1157e125814b0e3605d439689e282a7054c2af4487819e13743b4802b08be120c243472d8e5a0f0c2ae87a107ad121e12583b701ba225c25483d712e61cb206ec9df06da283c1b340cf89ba1da4015845f090a) (ReplayFast.packedGroup 6 0x89405782268e0f275c01d828303951bfe1d3870c8df7225c450874901c20d9216dc2db05851aee4f382ff0c0d1aa61ef84348b5b06642d646a18642097a340c9dd00ae0f1418d467583d207944f8465b906a2a1441b46558f1a03cc2b14643900e0e2a31ec5231ae90f6642683d88c5302441124619900222d4441460398a609dc62a4255930a09522c7c58f189630f22fac9e112fa13222dec0c30e6116ee68d87e91a390ec61d885bc85f30be42de42cb85f216ea157c2af05950a9e1538c1084d709ac60945bd8dfe16f2177c6ff1b990bb6176862905de34122f9c2ed1a0117a61768cfe8bab26944ed428b8516275225bc777096d0ade00a82b68b732754090832101d505be0b785b88b8b26644ed45ad817e1a022cbc19d0df515f633883f68af7180c4f2418f831e17d22aac9e712f623244b4425f801a097a17dc30305f5064602881908a73202c3bd43bf9bca379c27c83be87c70f8c2f9451f8aaa277a281c6ab0c7a19b415642c987f2273416442c787f2273416344c38a12130a244c57d13a911ee35d89da88b7260427d43e7933213ea1cfc9e709be12421b8c99513c50bee1f0866885ef362417b405580aa00ba15bc3e70cd10a1e3548486836b0f141cf414d890201a453480c313b20f2c0a68021003e116c4ea8319022e086c51281b513ad030e06189d4836b2784240806914d227644ed83cb0042007c22d85d10ba617544ea8319022e086c14389dd00ae045413281b50f1e0dc20dacdc1148236041e5806914d227642ea801f0042275418c81171ab20c4429c848108b6086c63486f51852306459e812b16aa0adc32a8c23186230f46238c5d18e20abc1658d0719e60bec6128c351896172c63a82b905da33fc68986c90b1a165c13785a30b4a20146998d3d0b5a16c41d885bb16d205345128bdb0dca139428382950a1e33ec6878d271a76354c5f889e11282217443684691c62120c70f87d9036a33cc29c86f5185204ac37284e50a0e0a54287824d0a360aa417a8d1a836b37d40da43718f5e17e439b42f58c72134208bc1171412046205dc3b10b7501a60a684811832290440284691c6236042418e1f08b62cfc05d89d717ba05445128dc106e222244f284d709a631a46fa8cf300d22754045822904f209c417a4191817e064433a42f58a7230a42c686f5187a165413785a31a8620146fa88891a0e1c2459f8311025634cc6c088b516d2098417d84c3184a30d46258c6118ea0ae41768cff1a2616942268b55057e11ec60784e51846141c6188295188e317463882af059633ec3648d0f1a7a35446ac85b1076216ec30c82f480d30f2c68389dd1b82086c0348709062204ac37a8539183230a42c688051a66023c17f8d59045222d413c8271187a2da42ca805304c209bc08c82fb0986168c05f8c2516a630d415f8c4b181e31846118c7518620ae462382ed18ba33fc6388d13055e16941658cfb0d92343c69e85ad0b620ec42dd847b09ca141c14a850f1a4e34ec6a981b50a360ccc2bb89f088f70afc17284730c6a2fba1b8c48108b6053405d89d7144a01a40a888a10a062754071803705fe225c4ef43118d42148c4ef41b59b8206d202cc05913b106d66a78d671af236240da421d822e282c08d421b80c2019411440bb9482201405d89db09121cbc10d80bb09020dc422d847b0e9a0c444ea87a9043a228428b84e10ae202fc28f421b8436221228fc8a10042006401e8897007e277c1b182d306860a761fc829c891312244ee45119aea112e3838d8508951226240845b017611ec3a68a41062220143d4822900ca276402b85210a5d11ee399873114ee276a1b8c481029a0c4422d8a25037201a44ed822900ca290440285171142221444489dd07961eda188c08b13a9087603787a684371eec3dc87ae836b0bdc37f8dcb04561c1c225857b1b0902ee05d88b50b8902ee4ed853918d230a42408c1905f6309461a8b3f16d2098432a8c23186231342e58c7505721bd42c6859704de0bb428889e509a62fc44ec8df51b82053407e824d003e29044028d3308d238c46c084831c3e116c23d8c3d188e317463882af0596340405d806700c201946ac8d6d045206d45ed82c104360f2c4ee8d0700ae344c2d286c91a7a16b42d883b10b7633cc67d8d0f043a27844a089e513ba29cc3e28897063e0dc444281390f7210f432d844104ca056c1ce8158843b35146a88d651af2362417b86ff1b9608ac383844b1b0a35d46b08d4d1a7634946938d1b1a3a143c26882950c72141c23984e484372904402852e817714e46348c290902306417d8c25186a2cfc5b482610caa308c6188c4d0b9631d415c82ed0dea05343df8c3d188e317463882af059634042c6859704de144405d821b043a01cc13c827113ba35b44f284d309ae27646fa866f0ce237044f08a41100a34cc2348e311b02120c70f847b00ae0c444ec805713ca19bc40287c506e212241e5852e891320144f287c50f4a1e4418f813913e204b419788970f72147c28b431193be35141a28d591a0e344c2d286c9089a34f42d88d51076235942dd8d791b120bdc37f8dcb04561c1c2258d851aea35846a68d3b06220f2c29743118f4a0c446838421063e04e44f88cf30666190a188c431061614cc03a8cf3084617a467d88cb1a1e10041888d24817712045b48a4108d2)))) (q (q (ReplayFast.packedGroup 6 0x206a479c5eb0ed60902478c24f09a123be4bd88c48f1b232c3c6479199fa33cc40346d98ba617443bc85eb0f220882309c6a30c261b62476c4ed12f61242475c97b090d1e4e3c982ae91d333cc42c43db8c0e29141ed48e7948a1242472c2610581236668988d79a52214246acd590ae50f6e19f83da9133344c69485af0b622262467c4a5012208a2463c49f0bc1226668788510b22359444c416f8f8e1e043dc87a102dd039e6798806818f03b4073857f0126031a462c8c90e491a6634c8590900f142c4298d070a1d0a566148c3d0529156644b880714ba1562249c4ad093e124a41bcc5318aa076441b48c39bca1d546f3487d9a9a21f2350c2ef0455191e17f86468d1f0d1c334465580260054350459d8f7205c432a42ed8b3a0bb2137c26f05d9168e2ce85a2859b09bc2d1420384060b322d7c68f0b5d23063478d5290a31a3c6a842a7854e2142135c26b10a10ae663b82b88d87303c361478b80161e2a45fc9dd0796015c18f47cb8f96278215bc011056d11fe1e2847e82df05ac0b7481f8186207a2cbc59713b122f635988cd0ca617ba0acc0fd02b122ee01c812103ce012c03646ad9aca1ab242fc5e110be27c245cc6530efd22de1088085044922c61328114915b3594431477f93b616843bf48ab9af235646b242d985b20b0a22ec3190229020604c8080852b117414a487d9af2358443e46479ab2191a431c0bb1af2218a418c35510611cee351873a915335646b0455b867a17942ad82448f2f0f5c3e346159ba6278c4f08dc1098e18522c3c5bf0b0d11ce23984e28ab71e7c3cb855a914f243c485847a84db09b436148539a4e214a452c2650e6d052618c8116828705240a189f09147093c3e444378ebe10da44fc2ef1bb9226e01c81ca913335e46a682f71ac20be428882bc912b31d415c48919bca10646f3479b808a1e6a440cc0d0d8521f617b8d75019e112c11545919a4a214a24bc591092d1c061068211047d0e4e1e583931119194601d87d08c8f350c2d545538ca2248c32387010aa521ee1138a25045121e62398c3290ef11cc27245299a3634742dd87e513e510fe294843e90eb33f468748719ac221ae69288531a990cae68d832b1a391b1636288528f131a3c1018d51059a359415a8d790f1210fa434c82d000a0f4a426cc33187a1e4c623884c90cb358428842af98e20aba040c0810aa1218e17b85bf019e37746f6850d03e918562df80cf0b0f18542c348619bca06b46f3485f8532045242dc98b09912166287851a8f1b1e34110451f9092147a418c39b0cb51bbe42486ee8b27164c1c447c78fe21f1a362cd0719fa343c362482d98a6207462a481b82a2052a303c9e7067e181a404c24d04891f5e6a78d608b07160c21f45ab905a20c42d5478b905a20c43c542bd90620bbc3eb82bc845720c4115474d90620af2372c81b10121b922c3c8310b0d146e416851a83ab206c404874d03a916be41685ae889b20b4226419b9012066a289c8091036144a1e8c80910360f42205c8091036102a179c80905e51176404881b08b90b96404881b05c90afe40482be84c320241304473903611ca2c6c81b0b19002e40d800b184e30ea101c831040510fe418843e90a720b469d485190363092361c81b18451a3e4168d3c8c271c0430942a9903620b44048d07055107d641885850d8506b620c824d0d1d03ce4ef89e10f32073c12080f3035a17b20e7c1cf03ea1322426cc5f18521392425c97b0122277a2fac6410be920f640d880905e611cc35882e4906f09cc4f848338f32201a418ce310baa38ca416cd31100a34ca411cc4d0b9520860ba85d51226101a3a0c74113b9207e1328734903b09ec13b82429037306460d86b98d72276a40ccd1b0fc23472356cd790d59205e0678ddc8bf706642fd45078a0e0a52408c839151220da407c66b085d2036120876d0ac5202e4ee830506351c3e3878809967a030c59f47878bd2344a356c2f70f0d1aae35586ad0481201e4ef889708c91ff60ce819f06811fd64ea81210fe50db61578c5d18e101be1b2806f06d90abe3a682ae852b1d3414a42b98e9a0ae22cec74d0b3909be3a6826e8a271d3428942a98e9a0aa2250c4a109e51fce4ea80390afd1fbe4f283df086112c63dd84b08f171d3461b858f189609bc3f1878a890f200424346178ca605d420045ab99f634543f385a51a7a16ac6a885b11aca02ec6bc85bf05ee185c2c347e79a2a1b223f1cc610b961494318441988321a7412143e587ca27923e6c99f0b3e196a3e5c7cd151a1f2a3edcc030d3e30123ebcdc11b8d1d5634e87548dd7063437585468f9b2044407853c8f97204440784c889fb0cac27e47c99a36347407886628f8f25ec39446a993ca1aa45178470817302e44ec47818f021afc3bc45658aca29542a347bf800a09123aac4190ea9115e04580ee81a3100404d854e8197234c22b40b988ee120c00b801106820d0c4ef80b90196034400087c713b620143e488d90ef21efa3e4c72512f627823e3c4010af605d44eb89e106761de43dfc9dd00ae11fc18d432393ba0c8c50581828f6f346c2688d1c8f5327743d3c05706351dee3bd82ac8f4b194c156477b82ea194c200477793b6263c382c7050ad51d3663f828b18f909ae1358bf117f118862e486208e5f14f454684c88e1b13b44bd8368815f) (q (ReplayFast.packedGroup 6 0x15c3bd85ef056213242a6846b095a05d44c58405027a27c42f082810532046c0eb821b008a106220fc4d3148e135c02b83930fb21f441d987b30ae20cbc42f849f095a0e5410682110bae08fa1dac9e3127e27543458b5509ba1fb44938d07112e27844a08cf30a4635646348d81148e2da4130850904d6002c02b80471c3e0004058831b07960e4c1e082fd187a12c406185d10ef237d42fc863f02922f6c32c86e5109a0abc67d8d0f064a30dc61987370a8a151c2c78c4b0b9609942b887ab059a22542d485910bd21f9c2d783d31a860d6c366831902ce07c40eb432589ba1fb46838cf318d221341578cfb1a1e030c61e89d5112e27844a085231ab236042698a4709ae002c1fc828b0e8630a461a858f18960b343f184e5112a17a468987e70b4a16bc0f083d31a860d6c04880e909ee0c641aa80d083c333cc2c888070aee23e20a4c3c113aa225c02b8193097a058c0d981c10d9a03dc18c816703c102de4f083f902920f941ef83ed13c602dc1858533128209243f688970fa214c44ed8221117a090205bc9d507f205241ef89e30fda225c1f680b70642278402b83b500ae0f14192829d05a20ba4152880a876b249c14e82d105d20ce4152831b03060f2c1e0888d076a0f941ef89e313c2250449183ed083e04e42c989e1117a276a2c9c4af049208fc02483370fd6134419e8592876b10bc0cf84df04920ed4257429b853609121dac8bd13b50526023825d13c20fe44ea8149076a0c2c4a4893d11da27844a088970fda0d5423288f7111a20ac322853d042e081c325c5670ad629dc4ed43b5876a011c4ea89e11272052402b842b086a1bdc4938193033a192c3f6852e807b15c401e464b879622fc18d813901620a7411f82d30422110424884a308790ed649f89d50186011c12e83550fda278449c805707f2225c49383b5079622fc4368959063618ac3e887d9016215c419787b30fc20cd414e82d105d20a9425984ad13b6217c3778289048a093c18c879704850ed649f89d50292249c679804704ba0d544f0893918d21a2c5aa8b6904c21424135800b1c3e10ac21a819317b619643728c371866163c62685cb059a22542f489db0fda341c68985a513c2174444b888d095e18fc3dc85f91bea33cc06185231ab2360463489d500ae0fe425888bd13c621341578cfb076a192c2918d591b020d6c0b18d4306662262325c4f70a8e151439b857104ca1b34325831891e312b44ed86d913c520fe17180b10cb608fc1cd807d842201f236cc7ed117a1b623cbc08b01d9192e0f8816703ad13de14587190c4e0ee64ea80e90c960c643e7854b049e19e427b43b599f6375468985a51b822784048808b1a8616ac44c80f111210b1e4ea80e90c960c6447887ce82c70d6c0b182c7076a0b4c1dc4149927e011c12e89e100ae0c141e288f512720c941ad88a107520e8c4ac82c705a20ba406083f906aa052441f886f117e1f643d9868101621e5a4a7c5d30ba223ca41fc7ed0182196c1cd811104ca276c4a741498fda030443f88730c5620fc32d833d0736093c0a4492393c21914491854c92a325444f04699862a346c34c49518c8a254429e495381aa037c0c1493f927e254c1ef89e3116a0c144ed85a1133e196c171868092bf1f3c0d1854a92b30b8c18d4953916a276c2d0893f09ba0c14023842b0ffa09741aa865b05c61a024a8c207042e159a4a7c6010962223a4a6c5710f9d24fe3f6893e929727844a081bb087a0a243888159044906ee14181bb0449252610682110a65251e2688945867a250e29b87ce927f22d42e7852e927b0d841a9849091171d0c35587308bbf1ae42ef86008d0f225c257888a8cb3130c32c86c2852f350c2c883d2808f1a1c02387f707be278c0b789e0808f2754023866f052e17444ed892913c1117604a845c9277225c48cc4af072512a6192845c852f1a1c3fb8919008e19b433880570f8a1d14215845f090a1fdc3e2847f09521da418d84b7073601940588717052e130449ac39d0641011e4ed80470ba2174c49489e0864b035406f8324808f011c34389349273251421a49358fee1f1402b86d508fe0c6c058891b0492276c49489e0808f011c4ed85d30ba224a44f0492f81aa037c18e49298d6e1724475492781aa037c191404792321d144ed86b70f6a1cc43a189d50fee1f14242845f00ae11fc3a0831b0ed2037c058821b0056245c1908047025f04bc08a4917922e0c6a48fc6710855246e37b8911085524662cd86878d0e27520bec9e102fa060432286eb0a7924460ce823e8d0f0c1426e87f113b627844a088ef13c60f7c060842b086a15ec3fe83c511ea015c34383a910161d04058813912220b223cbc2a5095a12cc42f478d928225ec44b87290d821afc25787d10f1a14c43cb4917816208fc0cf84b6922707b40f98242922310f41698440920f1cc45338736920b317415c48ad8b62230445648b993b6267c45c49038f7a090a480cd290b5d0f4614a83d10a4a141a47fc7990fa121f62b78d428d1f1f2412687b687a737044288d650b6a02ec43e430186021a3a15ac3d3000620b2101c203056923f61af872491f320dc283451f9316162428f48f78c5a1c4c23248f5818206d2451c5f31a25071601c81c48943228c3db416f912e05ba146c28d0941231e25188c6903729842224197832e) (ReplayFast.packedGroup 6 0x63e335843482c7067c48840a98cd610c204dc09b01521dd20a4c17504cd02de3a18132816b275442f85e1025a1b3202fc27904ea090a02dc5e113e20a6410e4047816e0d4c6a187fb016a278449f8b6904c21424135800b00ae011c70f83f91ab2148c0a4830b060a25246c08cf30592250444b82930c562234683834d13aa2d541e5834b0d1624bc02d805f00ba066c63481190766048418c8c37105a093c4ed8c3d0b1e0cf447b8c4b059a156427687e318521c4444a8c31050617a46238bdb1a26317437285a5055e139422686c90a0e1e446fa83d282bf103c0b14149816e0d4c05a82c905260d3416882e919e6148c6ac8d430ff624fc5b482610a1209ac00580471c3e27545aa868b033631a41d98c370b1e0b340af84dd148e36041a588971a0e249c02f82c7127e015c4ea80b702be11a43fd84dd124e0d4c05a82c905260d341a5805f00ba276c12484d3148e135c16882e913c2063c4ed889713c20c5417e82d713c2057c26e80b70ff60d4c05a82c905260d341a58249127618fc3368897127e0bf41c9805f124e291c4ea868b16aa2da40a48bdb0dca0ac445e89da856333cc49f89d518d22da4130850904d62d54345819b076630dc6198c4d0b9622542f4800b0b1e0b3405b87fb02be13746838d130b4a0d4c05a82c905260d341a5805f0026291c0238e1f06720ac44ed42d78b26278a0c7c31b12b2046415281250632059c0c78407117a164c36a88f2858f346c45f87390e8216a444682a5089a05246fa8bdb0dca30cc62685cb112a17a46898d2907a61a6467d82af1099063e09e8163882a217a0afc05702be110c4ea815f1a3633cc49f8c6916d20984284826b00162d54345819b076630dc2c782cd016e0d4c05a82c905a20ba42918d591a86370402b80471c3e0e3c6c08d07124e0f742d482a51bea1aa42268bdb0b621b9405d8c33189a172c44a85e91a2634a44288d651af20bdc067874d1b8e112c6ba8d611a9a1a6467d82af1099057e4ea8897016e0d4c05a82c905a61104149834d05ae057c16882e90ff624fc02b80df031e225c05b8353016a0b24169844105260d3416b815f13c21fec1e5838f078222341a587b90f76004c124821100b6017c120816307be278c45e89da831f0c6c15283df031e0d2c009821100b6017c02e8119024a058a0c7c3df0692246a0b1c0df13aa27844a083f9085610d40c9813902c610f425182891296147c163413f841a063a05bc93f008e02dc26b84dd148e134c634813f061602cc4a484211bea275444b83f913c225043ec8d8100ae35643f688850726341c49780c3053a0b44174832506660c7415289db112e0fe44f089410fb22754061832506661fb42918b6904c22d54284868b03360ecc3e8857104d6164c6ea8c3d1a3633cc6e089e11c3e0fe41ad83f1072a13b41b088f71a8618dc3c5435b9a3627546f2878b1a860d6c36683190bc207bc22943b38cb21ac4440433380ae1ecc197885e864b127c478839483c337d4286413f93b602dc26e87ed112e27844a0805707f204fc45e899f0b26221417e84b1095e25643a0859f0e2a125c41c87cb0c8a251a09fc9d5127e02dc26e87ed124e225c26b805713c60ed409f80b7076a278c5aa893f16d2098428489d50d16066c26e87ed124e341c44b89e1128233cc6348a4704d6002c02b80471c3e0fe406185d1083e21b43dc84b1095e17e4125863f0bae278405b84dd0ba20fe4023893f0fda250444b89d513c60ed4061841f095e18fc12587b90bf237d4436868b16aa249c6838cf30a4635646348d8109a6291c26b8b6904c21424135800b00ae387c14587430e961cfc6148c350b1e0b3415882e3079e2124423884303c2212467982610a1209ac0058c29186a163c1668df513c627543458b55112e27844a087ed0a4635646c083f9062a052468d8bdb0b5219643728c31109a31342e582af112a33ec2f486990fce16bc1e98d4306b60244409802d01d20ee429e811f06320d5420c832483c30ecc0f083f903221a0c41f87cf133a13da0f0cbdb0cb21b94618884d189a172c157889519f617a46878d130fce16942d785771a860f4c2c883330f6e078431c840a8baf1cdc5f882650eb61d84179883d0d8630cc61b8c4d0b96163c2d188950bd2344c2d2833905c60f3c1fa81930292117209fc88505fa12c41d9860104ca165c190845d0e2e04542548671079a245c0b387b5042202140eb8711027e231a2c9c8bd0ba212bc36c43f5908a21244f0818d0a8e1bac19e853d0d2a261c15543399bea249c14e82d10672278c4ea8d0713c2250467985231ab2360402b831b07ea0f040a4884d0a8a0abc2b887c30f5633ec3648d0f0b5e16441e98d4306b602442dc86cd066e0c6420781670809102e5f8840a8aef27541fc835b01220b1a27bc7e913e50c960b384068563278426e85d1095e18fc3dc85f91bea12c443680c313c624fc4ea868b16aa249c5238b6904c214241358057008e387c18d83c102922f6c32c86e506490a5e6798c6916d20984284826b001630a461a858f059a278431f8b5513aa1a2c0cd84dd0fda341c4a085231ab236042f784c90c9a2fc4179883d0d8630cc4268c4d0b960abc44a8cfb0bd2343c68987e70b4a16bc15882e3079e212440987b7052d0ac62698a4709ae015c18d83f50782278431f89e31282))) (q (ReplayFast.packedGroup 6 0x9ac14889291c3e1a2c5aa819b076604e46fa8c3d045e0a5c068853d06ee074c359824b19e631a461b8c4b0fc622542f4800b0b1e0b346ea89e31b02134c52384d71b82067c0c9816317b61b9442682af00b60d2c6a184a505fe19541ca839b06aa15ac28c883b043e1c643b083f4805f10c401783c10186225c4a08799077e016c1408123047e03b40c880490ae2257c430402f877a33cc130850904d6002c345819b076630dc2c782cd00ae148c0c8802f17b615c437287cf0a96151442681a30e860abc19e82c7094a11921dec23f0672129417f8655072a0e6c0838355095a15ac28c883b043e1c643b083f50cea0e02093c12701d90ee610b881b0c1906ee67982610a1209ac005868b03360ecc61b858f059a341c68985a51bea37044f084ed131630a46188c4718ba0abc67d86c90696343c2d78d430b62024405d85bf0b8e080c2c1850d1bda377406782f71af2359446080f109ca1b945ed81930b5a10c438081ba8673350c31687b70f15016e3f682b107820f2c0618de509f20efc20b82810246016c076809911221d5401a884909f61ce214bc9e31a0e27844a08dc105be0adc1a182970e7218b426889430dd108be4f080c509ba17443f6893b0c7e19b412582b107820f2c6798c6916d20984284868b16aa066c1d9826b186e30f462587e3112a17a409c8df50016163c1668941112e1e6414889291c3e030c6ea8d070a4635646c084d3148e135c6e0804709da262c46d8c291bce30c4623829701a20ce427682610a1209ac005868b03360ecc61b858f059a387c2918d59033e064c0b18bdb0dca2134157834b1a86204c17f8655072a0e6c117433988620b1c157884d18ba1b9441b843917b50b1e6148d071a2616946798cfb0d920d2c68785af1a8616c404880bb037616fc5ed85c70dca080c272858301e20ce2117c355107503463f68057112e291c108846b0e02058c0c88049005e15c43e7854b03460cf41e782e3045e1ce406884fd04890a5e6ea89e318d213746c08a4719e60b7c15b834308d2350c068868f0f1504e64f08941018a137444b8799052217444948e1f0186278c3f682b100ae291c09c89e11282137444b8799052217444948e1f01861fb415883cb127619b431f86b31bea216c14b413992b21d042ce87790f5e17e431f85ef099213d4326898b1bea0a5c436860b0fb209d419a81ad104103164f089410f32225c14880c502720b1c1f289e10f3225041ef89e312461fb418089da8273279c4bd87f102720f9425386c1062904e64f08941112e1e64148813913c6015c18a82490ba2246c17e82df06350c564f383b5112e27843cc84af077a2232180c057112e25043cc859305fa25643a0841909a21f3c29b855a858f0c043f680c5039e2da44ed89e102de387c3cc82c7123e31a402b889719e6164c45e899f05fa2214297831b12b212c425788b31bea10ac30087310492167c20981930eb61d2c48d881117b60aac16f88150b76350c251430193b6278c4f08941112e1e641488047062a24a4124830112350c5634580c51c3e341c2918d591baa278c0e78b6904c21424135800b18d236046798dc113c2011c61e8b55033637d437b842b0d520ecc0ce8bdb186e1b942c78c4b109a0b343f182b9055e17a467d8d130b4a0c5468985a519e633ec6ea89e31b82278438082df056e0d0c23a86471a86034431b868f11310c5635d8d43062a16aa180c0b9056d073e3f682b08273279c4f0879909ce15543b888c911f616741eb40c593c2250444b879905221fb409c83e5077204e41f289e11282225c3cc829107be0fac1f689e3018a015c1e2840b0b3a27844a088970f320a444ed8593133e1ebc0e786010ce209943af83008773279c4bd84a707ae116c29c43018e2e12da09cc7ed13c20c0448f87ed13c21e6409c89e30f1a102c21587fd04ba0d540e789da8603279c4bd836113b5073e3f6889713c225043cc8593117a0ee43e686b50b3e104c437873110221f2c33f88fe827327844a088970f320a440238301039e015c1e280c112b210d437b842b12361c043fe824911ea276c1d183a91252097420d8493096622fc09c885e839f011c180891f0fda225c4f089410f32173c45a888f0856246c3dc85df0ffa09244768241039e10dc4ed44fb85c60f3a078c5910f220cac078882d0a0d128e384826b0016098432c8c370b1e0b346e085231ab236046148c31189a172c44a85e90b4e11342d880bb0c2a0bdc6bc8d651a0e236224bc30b112e223222dc2e30d01106e12e883100f910664cf86ee88170b8c34043f193b61ebc3bf43e78ca6140a1dec9e70fee27841da897b0b922034417853a8773225c4a0829111e50ed64f089410c7e234c1de438f9332276a1b0c9e70d6e0f9a0f8c1f1048504de09b824286b7105c20889f0842b08544f0435393ce1abc22d41ed83da27c21a6c44b10e235d21a5ccfb0fce345442885a51aca16bc2db88628673230435642158c8a14f410a869085231eec14843258d36251218ac8991bca379c31b841b0d1d0ba6050822285af341c3c5844d01e216c441680bb18ba16fc15785c70d921e22023c04713ce276c4cc86b70fe213ec4bd89e08223229408842d180062072164c02b0a650b1e4f089391316192439742b1916a173c2974275912e1fb43ec888d079622fc4ac86ef09a1) (q (ReplayFast.packedGroup 6 0xc2c3f688850186275424b83cb038e276c351805713c61d0c4f0864913161e644a0860b0a7a1a2431286130b120914127820700c622c41dc40f18b9e085a02dc02f00b61fb43e240c5928223fa02dc05b0ba2174c07889e313c2022a02dc0c500b503c6017830507be279c3fb831480b7016c01783050fee125c18589e30796015c2e985d1112e27841da897b0f3225042e4860b0ef20eec3c286250a7208dc12282e3049a0c7416381670d3a101202dc05b018b2784045c59313b5018e08f8319058e0b7418e405b805e030c18285cf13aa1fb424b8c6916d209843458b550a12066c1d9830b065e018c391872b061627844a08305112e182c6e089d513ce0c0c184870113b6148c6ac8dd513c631a470f8b6904c21a2c5aa850903360ecc6c08c3d00b6006c4308df50189016e6148b6904c227543458b550a12066c1d98c31187a311c679826b186a31342e589e718d222542f4858d0b1e168c18589e112820c1444b87990fb2341c68985a5047223fc2b8860b1b8222cc2918d5907960c0c18487011c3e015c6c0808b06aa1b74371882f1052315402d8c5d1bea0abc67d86c91a1e16bc078801900420534430887d05ad03c64ea87c9058e164418e83d305ba350c18c83510d99022e185889713c2250447f85710f321f6430589d506060ccc126811f0116045c076839b01320a0c333853302c609140b689510c8a260c4c383390ee9018e2e78b6913aa1a2c5aa8c2917e220f403184e51879018e6e0802f060a36042e789d51ab2148c6798c2916d20984284826b186a1a2c5aa819b076630c462685cb18d222542f4858d0b1e168c3f68497061627844a088971a0e344c2d2832f17e220f442682af0d9216bc2d880bb19f6343c47f8dd51c3e03c44608d651af20bdc06780630cee19ec6fa8c0517b60c9c11582951bca379c31b844b0a1e1a743478d750a361f5a031c02f060a173c3f6849713c237042918d591baa0f2c6348e1f00ae030c6c0811104a2018c38f88911bea0c9a062cc291862311c3018c5d004633cc130850904d630d462685cb112a17a42c6858f0b46341c68985a505ae0c9c6a184e5094a024437280c50e210ce625c85468667015c163831d05c60b7437782430632045c036839b0bb207e433383ef0a8d0cbe44b89e1128223fc6798c2904c214241358c35186231342e588950bd216342c785a316aa1a0c5ed86e5109a1cfc3a589e11a0e344c2d28dc11baa387c6148d811ab2148c3738df5064e139461e43279a0e33cc1578cfb0d92343c2d780f111590c9604280ec86031f9427b42fd906e0c9c02342c7866a198a155c3190486026410e427584ea08fa10fc21f0e810a5e1af87a484eb1c04190808084a3015c4528114845f0c7c10fc0d7063504be3808321025d05261328148824f049c18c42178ebe1cea10ac5f90d79083e3fb88ee83b311342d841bb8d6e1f1a0bec1750ab9057e6e983fb1ba904e61e583c501990346009801701a1049e4f1815f0cad048e14f800881a30fb448d402f93aa00bc4f089e712f61fc41b089da818b0a0c5ed402f805e276a02dc81106aa11bc1ca402f818a13743f6805713c2250444b8799052200bc1808593133e191449182fd110a17ac4ac84b10b3e1c543e58810805f031426e87ed0562015c44b84d3148e135c4f18123018a13744f087ed02720ac45b482610a1209ac3458b5503360ecc61b8941112e1e6414885d11252387c0618dd513c6015c2918d5918d236042698a4709ae33cc61e8c4b0fc622542f4802f06361d0416f82dd008e016c068824f0c8a0c6429e8117022a24dc1038217073609944a884450baa12c438e872b080e107c0be816d00ba040a068c9e10f32250406284d709a6137444b87ed0562278c061802f0e82034402b8de51bce13e420b80b506662532068ca471b0231a46ac852316d237545aa82910ba224a470f8139187a33cc13085090d16066c1d9826b186e312c3f188950bd2015c18d82df05ba011c02d89591bea341c6e08339094a03441e7886d11fe1f6413a841f0ae20cd419783330baa0d441a7805f0742057c20686cc82470bf4442831b09620b7c16e860104ca165c190811508ba049418c819f0ce2058c1e6816702be1c043da8085080e115438841038b5a08fa068c8490649016e4f088db1bce06ea023cc5318aa07644168273065a083a017ccf3018a31a426e87ed05622da413085090d162d540cd83b304d630dc61e8c4b0fc622542f489e1027237d44a088970f320a442e889291c3e030c6ea85231ab236045238047079624ec1c9866d0c7e1acc0e9802f0c6e197402d89e10c6e1fb41588b6904c214241358c3718961f8c44a85e90016163c1668d071a2616946ea89e30a4635646c087991b820b7c15b83430e7211a46a1854f020624dc16b853d188e262c318405b83760ddc29e892b12620ee438c87610eb608540be8541055627cc2b887c30506049c128402f8272031426e85d10fda24ec0e986b313c218fc336824b05620f041e58cf318d22da413085090d162d540cd83b304d630dc61e8c4b0fc622542f48df51282225c3cc82911252387c0618dd513c6015c68385231ab236042698a4709ae3704023822f06ee14f414b80d1005e27843cc8941018a030c1e584dd0ba21fb449d866d0c7e011c44b8d590a460ac45b482610a12) (ReplayFast.packedGroup 6 0x277402b876913a90b8640084dd056107f602689d713b200bc4ee40df805e277206dc2ad02ea1e9430b80db080d01ae02689d700d6277401789d880d70004400804d13ae11b426e8a4701be256c0fe80b105c227741fc89d713c225042a680b301620e3418b872713b2015c035431793c225d44bb89d70162000418b873f0e320d7429743178e621de43bd89da85c318042e887790bf20ab430b89da83fb037c4ad80170002005402689d70906291c4ee85330cd2278c1b88a47002a005c4ee8533090619a44f182c305b20b8406f895b12aa0004400804d13ae117c24284dd09a6135c13281fd0ce217e418b88350b3e276a0fec9d501ba0ecc45089d506b20eb40fe87310ef21e944ed43b393aa02441b243718c0217443bc85f90f4a276a18bc9d9079622d445f8317096e01843b489d483fb276402b826505161d0c38c87110f7a08a444482430632051c29088bf07360cc402289f103ae09cc0fe40df8002200402689d70906117c26e8a4701be2754081897313ba005c00a85330cd20dc2081c09106ca22843c040df87f213244a089e081ab0a2c114404d809a2782037c0970ee90136037804d0906117c24280d50206037c4ea828301221c443b789dd061616b419082750dfa090c1bfc92701ba03ec06c832286ef02443b780c681bf1eec4ea89dd01221dbc06f410393aa277c026806f01aa1eec4ee848508be133c049876f01bf031c124837681ab13741bf806f10022754026848308be1214048810301aa01bc4ea80910506121422f88cf090601cc1d980fb01b21bec1c989dd063a015c4ec40d58e920e4c04885d10186174c3b789dd018e02044ed83b31252037406a80df063a015c4ec4103890a117c03784dd1002275414180910e22233c24188850f061bec039810286ff277c22485d30ba20dde49489da838b071412142c9850618a2147c9d90bb2090c0b38774843f22841b44145861610c2037c06f13b9049e4ea81e30bb20c64046855680df01bc4ec412590021d62081c319009a00ac12183210fe501be26e806f02062004092852e820726644ed406f8d5e01bc1dd89e0818f14cc081406f9002049c4ae8125090a01bc4ea83cb116a015c4978a4708da120c0c9804d09a6135c10f89e3116a20041e58193009a120c22f846d09a6135c52387c50a3a277c45080c7005605b404684070e9205141b986750ee9031e02b85330642021c0638556843f16b410f806f12ae278c0c983f90d5e11b42428a4702da0f8c4f0840701fa02b429e87ef125a24cc0d387210e8e1cf41ae421f847e0c8403f85d9018e045c08a82a30ee9049e4f0897d050e276a092c8010d5e174c2e881df13c1031e092812680df031c14780c713ba01bc10f428f912e277a037c8a10906117c44b89d506ca01bc04382c8843f277406389d511420134241845f112e0d9403780870056040a063c801077a137444489d5116a031c1de89e1009a0c84125897d09ba222444286af0f7612bc2f883bb043e26644ed421f843e1e642c083771049087e015848308be11b452380dd06fe0fbc2cf89da818f13744ee83bd0a3a278444483cb148e27744be86af13b2064c02b821f08ba099414789db118a10c44f186a50632046406382a307ad0fbe4f1881105c60acc20043d7835e1dd21e9c073048501fe04c807e879f182c12243bd8ba2174c357830713c2077e4be85c912e501362418a47009a077c3578017002a2774299866913c627841ddc97d0239077e0268001016202cc4f0897d03be1de446988010abe276a0efc9dd08fe1ea44ec416f93ba11fc3d3411d90021ca2056c66b086101c639e875b0e6901ae23f831a809b05bc4ef804d01222752026c16f0906117c236848509ba134c26b8a4710f601ac43d89df000202c405982c513ba077c03883b3048611fc026831a80d70d9403583671142051c08e8017000200544ee853305b220044ee887b0f0202b2038c9dd00e601c4032827b10020ac43a489db0f0226641dd80c30ef2087430b87508777277423f89dd0636015c4ec43b993aa0a0c01c851683fb05d42b541df90f6007c3888097014e0ecc4ed86b70bfa2764132819303be015c4ee40ad876611fc05682430e22025c05389d90516064c02b8720815b277402683b903fa0cc44f880ad076a0e021dcc74113b10ed60c989d88767030c4ea82830e221bf412143ab81861b5c4ea438d923a24b42a7416f82de0e342e985d113b624a44f0438d81622774059847f0f5227621bbc97b105220ac40a8973082617220b7c9e109ba120c5238017002a1fdc0b789dd13c614cc334405b93ba016c4ec42698f461cd20a6c14d0fba09a209ac9d5011a0eb409a80e286ab14244ec8bf117f20eca1a8cc3113b631343f1406180c2019c1b3406b80e601ac1b3434f8e1e14245fc8881109907d66f6850d03e90d2e1d388f4867b06bc0d58516867327941ef852c866727941f0857a865f2da434582f2864f277c3fc85f0862b0cc422942d787562752128c00d05fe02242a841f1980630144ec865f03e108e603d809d0ee908de4ea83210afe0a2c10b88010705085e12886f0840f015c3a2847f0229071e5aa89d516d21a2c14a41118d721802045c9db13320e3441c817505c61002017c111005e0c143f6830b112e221404589e0829b18743ef82688223016c0178305112e))))) (q (q (q (ReplayFast.packedGroup 6 0xac03288010906117c242806e80cf275403280210032067400b852f0e8a012c1e5859b115e22cc4ee8057073a099c3b48597071e276c0ba839b00ce13c44f186b700e215ac3bb874906d2095c0a689f30a3a0eb418d82530e8201ac152406f80a613c427781170e920e4a029c0fd00a617244f0406b866e0b3c1734065811a2752028c04d13ae02bc0548801009a120c22f84dd00ca00c44b189e113ae049446988d111921de44f1874513aa0144214816313ba0b7c0b7405193ba14cc0b7837f05be0142032c04d13ae2784032848508be03f4324805b1002120c26e807b000201ac21486710e62275408180b102dd01ae4f0806508be03f402689d70c9212143a280a910021374037812500d5027e04889d480f7117c07e804d13ae192424287450152200426e816300de0494035c9dd0a6601aa032c4dd13aa17442e785d301fa02a4400804d13ae120c22f846d090a134c26b8a470c7e19242e4809f0ef20194000816301aa01ea054c04d13ae02a405789df016602a446989e0816700c431f89e0815f00bc4ee40a989ba20041e5852f0ef202a446889e08153137440083cb0a5e1de42e8893b13be12bc1c1804d13ae120c22f846d090a134c26b8a47006201944f080fd06d2192429c89dd0216089c05782e30a66051c39c89f1027a1d9204fc031009a275c31f87450ef2042429c407b8ed213c405985d30ba202a43bc406f8d6e276a035c9dd00ae12dc278831680a30c8411f805108b9019604889d480b70a2c2c58224806327540488030809700bc4ee4031890a117c02689d700a6275405b89e1009a275c4ec89d500a62004241845f090a1374025866d0062047c03d807300ca1d244ed86b7024a04ec06185d11232045a018c0531002117c242815d100200c425a806a8063137422f84831002012c02689d70056027c33889d913aa00c42e887450a5e180402d86090166015c4ee403188be014c24280af005601344eb804b0cda19bc338894113b22754400848308da137426984d7148e17e425780010a720c8406a80310b9e1862018c0db0212041c07b8383072624ec32a836901d61bec11f8147021600ec01889f10a92090c0fd806e81b7036c054415d844e25f414389da827709a429741258b9e14bc3048600816714bc1e580b3061612da059c52f0796276444286ff0e921bec1b2845d07020254190879b016622fa084c0d508da121452382e313ba0c6c29986550546108a06dc3cb07060e4c29786fb070202543ab8242815314e417180010642045422e80230152278c206840881ab015c4ee409f8d6e276a025c04d13ae25042a285310096256c36086bf0d09012e4ea80531002117c24289070e6e16f4132804b023e01ec032821d13b9012e39b87310b7a241c02680531002117c236848509a6135c523802b021209942e889d71282151429889d50076151c02589d901aa029c04b826303ad012e13285d113b21de4310817513b622f406d84070156090c025809e8213089c2e2806a80f7089c4be807a81ab14e417187b90002275405489e308121034075823713b902a63c781710249027e0fc81d680f7157c4ed406b8d5e0422029c06b009a275c22f848500a601ec04f809d13b6278435b848712fa27644ee80570472075c0b1867104ca022406a873680a727744ed804d13ae275404882e103fa01ac400848308be02a41b288a1027613740fe848313aa024422f80a906ca228402689d713321adc02982e1100211b452385d101160f2c44687b9095e17e415687a50ef605d432689e3080e1bcc08c86648277147409d837f0631022e04580fb01b20c7402b89d881172754400846d148e0c644ec80c313321adc02b81170736019c1218003022a0a8c1328519040a11f4408808b0846194c3bc4119800611f2054c6b700a6275404882e100d6200402689d708da134c26b8a4707f203841ab831901522a0c09d85d30186174442e80e909c20a044ec805702ba099439b866d0bf2203409284230eca278c151811913c2042c4a0835b0a9905764ec805713aa038418c8357018603ac4cc821d0736019c41a824305c6179c01a838108520c8a054c4dd009a014c07086b713aa01ac400846d09a6291c0ae80c3064214bc28e80a882bb275402980e10632137402689d706ae1adc04882e103fa01ac40080eb01d200ec14589d9040e17440ae89d70f7212bc2fc82ad03a225044f0415d8726223408b806705a904ee35b860104ca276402b8935040d014e4ea809105c207f40358801009a120c22f84dd01ba0da445089db0276266435b84dd0906024422f83691142277406e83f9100201344eb846d09a6291c1e582d50042093408f805306160c2428e82750ba6174412580750669014e054832104ea014c254831f023209941cd8601040a21b42688624827714bc44685d1061612bc1bf824b02b902a61fc89d7049601dc03a80a9053a0a44169844106e221b425e8601087a099409d81dc86e322142e883358ef2108c40642d58796266435b89dd07f2200402689d70906117c242802b06420b5418585330c4a1954163839b0cce0cd402b89d8866b24bc18e824306320b8c001811504ca07fa16ac9dd05aa0dfc3a742d5879627741fc895309520c7c1218265066a1804436862482bb056414e82d502b909a613489dc86b301ec04e81d6862f) (q (ReplayFast.packedGroup 6 0x1ac10f445f9002003400982ff132a030c41a839b00f9116e4ed86b707762782229c2c905060554121831908a510de3ea87d307f21d8a0b0c5750c79053e0a7816107da052a20ec8b511190fa62d088b510690b566a2857505a90f9e31a89d8876f276433a81930ee90e9625282b7872a00ac1ef849a82fb214c683850e82df0244388400987920022065c0cb13ca05bc4f28485091604944ec416f93ae00bc4ec40cb93b227841d28467091a27544ef8091061612142458211046e2a0c3dd89e5024a275c1c586b9086e032c4cb84350cd60adc02b8001117a23243bc874502221cc43da80650eb61d843a5817d06160b7c0b7417d82de11fc1db82e301621da4221888901ba0184457879b083a05f40eb40cb800211e424586b90616278c16f89e1080205bc0ba80cb0ef10ade000848d0d720c2c22d83e70e5a17443bc89e3056e27842e483e887cf116c2e8818713ca1214245835f13b204944eb83e7095d116e242848b0d720c2c22d89d888bb141c0aec15d0fb621a21f4c3f907d1116e4f283cd08550e964ec89e5090a122c185812513ae00bc4ea827713bd0dae01789d886c337546b285b71af602ec17b82bd019e112c2c38d750c6e14d2142c3610a95009e019802703ad036e2558285074a036a148c057070105ae0c98023003e006c147414393ae05ac0b289410a620a42098c36506d604c40a144578e16276a1a9c9e70fe20d4a22ac41f19e617a20fac0cf03e9114e01c80ee888f0f942bd444593ba0f141f74441823e115a06bc9dd02060c141e2805701ae110a21ec351112910ce3f6880513be12941ca442d89ba22221cac495148e0e52133c19304cd0fa62fa89e0825304a4084405380a635b209fc3e9027d107e2d28d071a25106e02b831a85831c3c16043bd93c21e5449083bc88332fe444043bd877a27821d0c0870aa10d6e4f883a1124a0d6c4f1441781261c6a209c72f13c110366258c60881324ac49889f2866b1f6c19a43f589da212c1b243ef93ba0b7c3d4412f916a04ba1eec0fd02a21512102c9db0ebe168410243db93b2015c16cc9d902da099a162c2c505b10f660f5869713ad0c1e12084af060d0f5e4ee8d070f9216a21dec54314de15321d9c88715122212029c0531add07ce0f989f081ef27640f380f6872735642918d611af235d41c7c2f708960be4350438d881a103c20a85e0871704ec30f842a86e309940eb428780560a1a0facddd0b8207d21b0ca730a910d662e7860086af374c1ff8dd4818b14c406242a782ca12bc153434f86160a9a1a5c77d13b90ce62cc884910810cde4f2853308550cd631c880903e10c5e29a800302110c3e33584ba860f1db40284083810602642a84191861e0642178c66b06710b961f6834085c3225c47f42db88960b5646a8d7685a71d6c1ec42cf89ba0c1413b42a78cde17da14bc9e711ce1252148c9d70bf21512146c9e506121bda143c9e507be10ca003c271000d09de19f834a836306fc0d8856684d318bc4ed42638fe227841ef89e307ca25ec39289da84b30a9c601826b0e122f745ed8a311809095e4f189db134612fa031c06313b909460b4829680630b94018423792362792112c6b711d50886108825080a3232c028405b8e86016a068c0d113c908761828496842f0ebc14641fd87b6279a0fdc62313c1077641989de83a7279c223848e81530c2c054407f817a01fa0e6c9db103615b20b8c3090b5904260848d6c82bb007400c81f081cb00ec07241478f66114a09ec55913bd04ee4f2842b145e10d2097c99f0cc104a61278534824b064c185842a8233279c3808606821703ec1ee41099ade0c4417841058326275a081c9dd060a1a0207bc04f0701036e26a84f281ab0b1416d4007853204a4003402983ba00a413340b3829228b40eb406f9282275c4f285fb00dd02be4f3880106c22a3c29f40a985c60c6a045cd670b6e02ec2df85c70406160c2868ded1bba033c17b807b915235ea037c66b0859019e299847080cb0d6411180a7012e075a029c84f10aa27ca028c78f044100ae01589d8809b277416f831a8097148c6a24031869e0aba015c04d13ae00ac4ef802f13b900ae4ea880109ba00c429783cb009a275c025874500560054009800d0906117c2428087064201fc4ed86b70dda277402b8051079a01344eb86ed0906117c214867106fe1ed4097405193ba12dc22e86fb0a3900c601582491002120c2368485148e174c06189d504be01fc04383070736276c35b805300ce0f2c08282311076014426e804d13ae2004057848308be12140df806f0062096c105806b04ee09143a4836700062234121830b12a501462b5817500ca0144120406f8b922782035c25904b6082c08c881c80cf014c01589d5010e276c24280c304be0e6c035817505460e6438c872713aa173c061804d13ae120c22f848513ba00bc02b821700ce0d643b940678632022c033406b809a275c035806506762782035c02b0ba609242368a470482108c29c89e080cf24bc1b3406583a6073401840538056276c35b83070ba6092440081df13c101461c5883505c61002015c801009a275c241845f090a1374028802b13aa047c03385d30186173c2e8806500a61abc0ce8801090a291c1f1814b13b6278c0ba85e306be23f401886cf0ada15ac132839b043a2772032c24b095e) (ReplayFast.packedGroup 6 0x279c26e83e50276279446489e709ba0f944ec85eb048e04644f289d913ae00bc4ee411993be111408c410d9b822da43a18c2913aa2d540e3868b19fa075423384831aca35e417b80cf0456112c6ba8d611a9a341c2344087919623244f389e5021a275c1f280870276276c485890f026214643d782470d72229c32588cd0ef2137425889d9027e0ecc450889713aa277c141809105fe129446783b90df62072098c90f121623244f389e5021a275c1f280870276192c46588cd0ef213744ed89dd121a242454682650eb61d841da89d907fe0c8c02b8193092e0e0440881eb015a1eec1d9823d112622744f983010ac1021e4ee89e51192279c4a488cb119a1de44f289dd06060c24182830b021a275c4ed88c913ce054c26b8429035209943af86d10a0203dc4ec82910a66015c0f281e90766228444b89d513be021c190865505fe155c15580f5026106a646489e7021a275c0d4813f13b106a645388c913ce243c485864b119623343bc89e513ba0c24182830b021a275c4ed890d0a6606a417f84a50112204443d83b30e161d2437d82d108f906a64f289dd119623343bc83050616277c44b83b2826324bc098415393ca04344eb8153032627620a9c90f1216192c4f2810d13ae23244f3890d07ca0c3c0a9813f13b1054e4ee830306120c2c29986bb1022277c0df8799112e196c4ec87130fb20f2c02b824f13aa018c141865106420c92086c9db13ba279446489e7121a243c485864b035206c44ef810d0d72083428c875b0ec2276402b8811092e08f4123870105fe0b7c17d818307f2250429887bb0faa1f4444e8300821b06a446588cd0ef211ec4ee89e5121a243c48588c9021a0dac464847b13ce12940d4890f1216192c46588cd0ef2276c4ee89e504ca276402b8597092e091c33782ff050a1ed41fe83fb0b1608a438889d503ae0c8c13d837f02a504363258811047a279c25289db13ba14643d782470cde043402b89d8821b043416e83fb0ade0e5426984d70e661ed441a874b0e7e162c11483cb06ba09cc13e881d063e094c19689f0821b279c18d83cb106a0e5425984ad13ce12944ee831b03060f2c0868835100a0a5c26987b50b1608a413989f106520cc440e41b193ba00bc4ec41a9919623343bc89dd13ca23244f3890d121e242c1f28309129206c44f289dd128223244f3894906120c2c487890b119623343bc89db035225241da89d907fa0acc017853313be0d141d241a98a321ebc337834f0a62016417089df13ce12944ec8193027e0bfc399828500b60ff40d481da836306c413289d9005e015c4ef8597094a1aec17f8429050a0ff41bc41b192820c2c32589db0a321ebc337834f0a6220440d88235092a09140c581890faa238c11044958c8a084c2a54235846608d43ea447b93b627744f288c913ce243c48588cd119611ec13284950ef21d0c1da89d90566064c14881b30fde14cc35e82490bf11256487890b08f6099432489dd13ca1d0c4ec80570b2e12540a1849793ba2794486890b119a17ac3b68249106a0f2c026831b02c60ffc1bc449593ca14cc1248494876b0ed41bc4495828617aa249c89508a9123e4ee853309d208fa066c4dd0199123661e887687470e8c42f4485988e2412130c2610d862fc447243e787ea21e41f38bda86ef16341bb4389801610f42c782ad0711066e1af819a890734ac428446f9a562302236cd2b0b5d11a62898852883f17cc20f44678be63452232c5e9083d117e2f48d148573317c15c42af98be0aba22dcc4b18c5096612c8c3484d709ac61a443d84d630da005c26b001510ce37284e288371b9427243f58dca30ca1e1c70f09850e66387850884c3098426143958866279a033c06713c9053e0ce814e84cf099c4ec429185222762143c28713c90d564bd83f4854f26241e1416982d20a9a0b5c16b13b10a161ca89e684df1db415840518f721ffc028425198d22fc412c89db187a0944387826f06aa0a121bbc58f06ed0e2644a826e86ef10f41374285850a22521afc2610a110ab64ed8c3d0a4a1032142cc3718961f8a12dc2591852002c61a858e84a330f44ed800b0b2a163c2928c291869088614289d6820b00bc082421f8aca275a0ddc3d90ee904760098220816727641328175016501ae4ea89e113ba27940358801023a14cc1258250823b279401589e1023a200412889db117a04ec4eb411d843e27843e389df023a13b41dd88010ba227744f2806b09160fac1bb89d704a219b431f81ba84a31de43d0894e843f1afc3bc87a10a722782105c0b905f506ee12889da830f106c4ee40d381221294065c20d0edd01ae03589df13b606ec4f0406b8492004c006899501860bfc035830b030e0d7c400886d13b61adc39284ed01a6032c4ee40d384be0e6c321838904621de4409865308b60e642b5837f0e4e06fc156820b01a6096a035c2490ba60d7c400806b0ef21e843b589e081a70b44122406b80d627741e582490ba60d7c40085cf13b61c9427686b713ca003400982ff002a2654061865308b601f4380839b073215ac4ec82650e4e015c08a82ad0e3e03f412d881d116e0b2449789d7005e034a035c2490ba60d7c40089db0e4a13b435b89e5010e003400982ff002a2654061845f05c61e843bc865308b601f4380839b07120e642b589d910261c9c08182ad111a))) (q (ReplayFast.packedGroup 6 0xb46351897d090d0b1e5aa808d13aa1a2c1fa8c690f250b0e224826302490ace0be8d4c80eb2fe403a42a193b6267c30242978d5e0eea13ec305027509ee18282a084e71644237425383e6094c0294213842614d2091c4b3078e048a122c8a3039908f66b6837d1add08ae67d80d483e735b46b7812906fa0dd40f9422990f211ca109c69500a5035623380d483d310fc6fa850483ab22841d3888c83a71fc44b941cd8d8e120a0dfcc2900f105860b0844a837712cc25689f0823f275408f87968363024435341af86160f2c1c888828357079c027806c83530ab46148350832f33ec22f418b93ce1c040fe418599fa142a0b0c16105a9055e4f18403148a10120a9c16d13b60bfc057413d895a127c15b413986160c14443413381560ba2098c1a113b102ce2b480b30ad5024e26e809282331f244ee40cd819a11b2045c50b100e120c6a68dd50115043619a887681ab120c066cd071a1d03162e78618816f15a40a4864a8127279418683f6811b0f0c3618bf10581021e6e08d650b6e02ec4f08dd51ac201ec04582f71bca379c31b86a100ef1a7403b407d9ac20d8203cc473055e123203bc44b062e35d203ac8810d620982031c2ef0455016643b86b1083501361f082df080100164ee808713b601d402689df000a0c2c4f28119112e03144eb81650f320c0c04388c913ce23343f6805913be1fb446e81dd1056087202cc2e10fb206144ea86870ca20f2c41581dd027a133427680930196252414183210e2203b402c806280eb167c2f5405980ae2762002c04d13be00144f283e50276275c01789d8809b0134464800507ca074c1fd83fd010e276c4f3859f0bd6091c2cc89e51216233446584a50d76065c14b89d7100a01e446f88dd11c212bc29887d513ae14c43bc8143044205a402d818900b201dc03a81bb13b101e604389db1192279c2cf85eb000a0f940e983fd048e1aec4f2819713ae14c44a084a5052e20141fd8599119a232c3bc816900f2238c3ca81430442016c0c48077048a06ec4ec4079810e276c2cf85eb13ae232c466877902d201642988941095e166448587d5031601d4322841280eb1344122831d079619e2026c08713b623244f3859f0bd6091c2cc800513ca23341f2804d0ade1c04252894907f611d4161813b086a0fe44eb866b095e027c2098531086e19142688322809b23244f3800513ca013446489e713ca252447088dd11be13b435c808713b623244f3859f0bd6091c2cc8005121e233446583e5085604ec1c5807905fe12641fe83fb0ef205a4257853100b2152c3ea832309a2084c34b8371039901364eb89490d51001646489e7010e001402681a90bd6232c46681190ef21fb436a404d93be0d141cd89d5017a01f2002c10d0352233425780cd011a09944ed81a90bd6232c46681191192279c3bc815316d2021c70f83e50b320ecc02686b90d4602dc4ea89e5094a228413289db01a602444eb85f90e661ed402d851701fa01d403b803b0862055c335854b0312001205bc9e7094a0ecc123823f05fe0b7c16183f913aa1e0c04880d5050602da06ac9d70bf214c44a087b50faa1ef438880d4809b0ecc61e89db18d20d7c00589e51b0237d430089d917e209b44eb8bdd00ae18d4472843d1b8221e42c78cf310460b3444b889513aa2d546a284650d16113401883d119f6201c28584671a9a120c6b3807b0b6e0bdc16580cf0456112c09f804d026214ba086c9df035217ac46588cd02321de43f686d4800b1c444ec87750ece00bc1ec8245000a090c03487bd06d103561638322819b023413281a90bd6232c46681191192279c4f2877902a62da40438df5085214cc08689e701aa35144ef8cf3061630f44ed8c6906be002c6c08e1f0d721a8c36d8c2918aa09ac2ca840d059a225423284a5089a35641d988a113aa2d5434580d30122275c5ed834f0bf214c44a0826107ea10cc20d87330f6a0db428381330a2e33ec403850b01fa01d46e084671a9a120c2a58d611ace01ec0c485b705ee0b2c067822b089603346ba410d8c02276409f89d6819b1d9c094408d93ca023421483db0a6502364ed81a90bd6232c46681191192279c0a980871c3e0f94066808c81ab1fb43e240b793ca279c25288a1016e27540a881550122031c46782ff07721d2406a83d2816f279c25282c913a902360d485eb048e232c46681191192279c4f28779010e0f944ec80570b2e08fc16f84af016e276416f805713ca05ac0c980f708620a440d781ab021a0d0c06a824307662754450808c821b04344ef40b793ae25042fc8601005e14c439986b913be129404f89d5016e0d0c142843701fa16641fe854b03ae0c8c1ec84d0821b04e418d408d811a145a066cc3d13b6091c4f2877916d20d7c6c0839b1bea1b8436f8c5513b22fc402b8bf90b2e08fc16f89d516aa1a2c3b4832f07961b0c6ac8599019a201417f842d112e277a066c2c307f212bc29780cd110e209c4ef8d45114235bc06a810d02d6064c07b824308620a44046833c821b37045b4835f087a1034005859518d222541768cf308ca11342d880bb13ae2f6c4a085f90a620fd439887d5188e0db419182f5021906a604381a8809b0f2c02680c68353167c4ed4153810e16844ed4131904e35646b7864e8233279408c830513b9046604381190b3e276a08cc9e51192) (q (ReplayFast.packedGroup 6 0x104c0fd864109a2156c3e7852b0626149c2c084ae80f7279c4cc835280e3276c00589df13ba019e1828277015d018e05881868063030c1d9400b93ca341c005819313ba015c4ed8071133e0c04351807d0f6e09442d48c6919e637d414b8e1f0d1630f45f886351b022d541cc82e9087a0ab444a87871202019c29181cf005e2da45ee83d1006233f436280e710b216cc6a78d6700f60bdc1d88063089635d46ac8d6080cf002c0c989dd00ae276c038899f0d46019c2e785a10ebe02dc365873480cf002c0c989dd00ae276c038899f06021a8c03e87b71a0e33cc6348b55073218d4174843d055a22543c38d4511ae09442d489011bea0a5c70f80510d1630f45f88d8116d20bcc3c9831f1a1e16446a68d6700f616dc17b83b100c6112c16a885906f22f7445e80670ef21c542cf86d3016d01f60c989db0aa60a840f58265052101c64ed80af001627746798df50d1630f45f886351b0231a412880d504a231a44ed80af001627746798df513c605ac1ef8dd51a0e015c34586a3187a2fc431a82a71b0201f45ee826d0e1210f4156889508ca1e1c0438e1f133200ac40082d10b36049446888d316d237045aa877907a200c40388885089214bc67e86c501ce224c6a288b30dce03346a68d6700f616dc17b82cb019e16fc6ee8ded0a1a113c101843f0a0a37a46ec8dc708960b5442c8d1d0d1e02cc294814d081220ac12a408796aa341c4ed800b13ba33cc634807d17ba1c24136843d055a22543c3825108ca37d44f1816b00ae1a8c5f88635054e360416088790f2633ec0668d0f0116173c0e785a10bb635141158d59010e35342c8868f01662674102408b93b6002c6798cfb1bea37546838c3d17e218d46c083790d8a039c04585230b6635646b283931af2353c17b885907620c940b9886101e1022e0738cf31bea35146a68d6700f616dc1c782d510b20c940b988611b82022a06ac9df1a860c9c0e7802f16aa2da45ee826d07320de401883f5087a33f4362882306ba03546a684651ace11342db83931c3e00ac49485d3058503c66e081f480fb278c005819313ba276c35180af0e861924094807d1c3e25f414381b3067a0a4203ec9dd005e351412889db015e002c6798c6916aa0e6431a82e9087a0ab444a8465089a1d0c6fa89e302d6064c34586a316d20bcc3c9822b19f603c46a6807d024203dc40f82830fe501f6084807c8253173c3af860081e3341c687817103261644195813f05060bfc13a830307de1fbc0e081b3023e03fc148400989660a7c004407d8b6636046b3807b071e35d46ac8d6080cf1a8c45e872d0bf21de44454053912e0bd2005c0530016276a029c0af13b5002e4eb87430c92050c00588bd13ca014412087790d560f342cf871513ba015c4cf86d3016d002e4f28bf113ae27740178d451bea1d0c324814317b61c244a082a71b02276c61e86a30d16002c336826f16d2098421e82ad00ce00ac70f8c6904a2225403e873516aa17443bc83f5095e1e3c3c9841f089a341c12280f11a0e2d545b489e50d1630f44ed8bf113ae00bc6a28df512822f6c33b805303461f52029ccf30faa33ec11d8d0f05de35346b3807b0b6e0e3c09489db13ae14d4029899d040104a66ba8d591ac103c6602822106f214dc3628d4d1ace01ec2db838f05aa35646b08d7519e60dac094407d97b61c244eb87430c92050c005866d04de2da4130843d055a27940338c69112a09440158e1f09a6135c3b681a113ba276c02b86a3187a2fc40178d4513be37d44a082a71b020994393875b0ec205241c0852f057a094c1e588af0ed2341c22a839b089a01f429487c116aa0b1c1bc82450d8a16cc6a68d6700f60e3c47482d480fb276c4c8870480cf275c3a186490286002c336876d04de2fc46798b551a0e063468389d713c62d544f289dd19e61d0c32481430cda1db413781a113b61a8c0178d810da231a4033807d049203c20c6c9db0d46275c4f289dd005e1d0c32481431b0231a439a807d0ba203c64cc81de8017275c3a189db0d461cdc68389d713b61d0c4a08649031a087c5f882a70eb61d841098d5913ba275c4f2802f1a8a276c5ed87430c9203c45b482c70e122d54046843d0d160fd4411835d048a35946bc8525001630f42ca82ed083e11342d986a31bea050c6c08c690d7a17446798cfb1a1e0bbc6a68d611aea0e3c70f89991002077a15ec9d70a6e183a03ecd4517b61c245b48261071210f4156889508ca113461e868b1c3e37d44eb83f50f26091467d8d0f05de35346b3807b0b6e0bdc1d882bd08960b541c58e1f1bea35646e0807c87172f6c4eb81730fb621641bcc68b16d231a41e8432b82f60caa1b8c59f10690dae192885886c305cc094435d93b630f42928484867b09943a287370ba20cf21a7c68b16d20cbc02c410d821a141a10bc43b042d0c3e4f087991316203c18781fb079d0cf64f089410cda19bc342430d8c721f6c186432b864a0a3a0c0cc5508ae314a0bdc023004204620b9c17302f61eda0bfc17f03021eda192c0190036046218fccf319f50c3e215880f07ca0ef2186c7bf03e1039e67980e70a1611ba029c5350d26014a153c89d054d02ce4ed8d1d0a5205344c880b285e721e45f882f28603276c35185990e0602da17ac7ed08390bbe2c8817d10320cac19a83d085d30e644408bf117f1) (ReplayFast.packedGroup 6 0x1be03789d881070a0c0c981c9038901be4f0808300de1fb44ea89df13ce0b3c4ee406f8106279c26e89db13aa064c049806f027e0f7c09282f10182064406d834104ba1754256808707d20b8c0814087813a04fc4ea81910682036c06084dd07be049414188a1112e17344ef8091010e12940f486fb071a178421b81270872051a04ec88f13ba0f2c182805704f606d421c80f080df27540c880c10106279c26e8283032603241cb838506820d1c1a482e5067e0544037812513be027422089dd01ae176401781ca8193020c4f189db133e279c26e819301c227740818305078a015c01782e3101e110c0648155112e27543cc82830326093c0f181cb038602743e7886f06721342064c0d113ba0c144f384dd078a035c4ea8799032203240c880c113ce1374141819303ce00e437e827f039602142768219073d032612180c904e903864ea89e713be0b3c4ee409381c227540c8887f0186020c4f384dd032604fc178809313ce13740fe818b0bfe0cca049c9df013a024c1fb83870bb903862e885d313c617ac4ed899f13aa064443f88670186020c4f384dd0506064c183824b0ca60d04070840b0aba203c072899f10fe219c4398799067206542f240e593be078404883a707f203943e840e1860a2772041c9e113aa064440089db001602bc20b84dd01ce03041f2848b08c6098c17284df0abe277c04183a701c2114a073c0e713b9010e01a804301dd038e27684a50bda06f40ee40e18e1a03841aa40bf81c20352026cc29009902ae1d68135026e038a050c9db1002168415e409d80760b82016c369005a1ef437c409b985207ea026c86b021a0b0a012c00b004a2792005c00b13a900964ea80570d6e024416a84a500560094059802b00ae02f405f80c30a66137c0df813b13ad009616d81bf00d6278c0b383df001204cc14582890502009423c809d05ad00964f183df02ce12940268407014202ac20a840f071a026c260868d0d9a009438041338266094420342db816600ac25289d7050605541648193116e122c19b409d813a029c26042d78eea075c33881ec85ab02bc4f041bf8d6e1d1403280950ce206fa128c45908f21c42109c035008615fa023c2fd0652011a0fdc21304a207ea109cc29120a084c0fd42d1805e2fba13fc12100720a0c37e86cd05ae132a0e1c03b13ae0a0c0e1870683d303041d380e883c3277c1d380d4836309fc0f081b103d107be0fb81ee80f7235c435807a83eb27846e0863703e909f600589d884ef09f446b8185052201ee03d81a104ed080640b85c3029a080c0a1803f03c237946f386370c661a74100417d90ea05f2165cd07048905f6679817c84ab1b1c12a42c78c360bdc40b803f0286080c0a485bf01761b1c03d41c3945e070a03bcdc100ed09de05d82f703eb16fc40b814d03e907a613b81e9040507d601f8143040505ce30d82f7102e01dc2e18d61029a21ac101832502e6050c430803e83bf030c2ab407780ee205c6f281f503bd0b0e6798290857b189c1ea42bb91ca0a5a15cc2bb0f9d07be0f7824282ff0b7c063410d82f605fc14a810c856f21ac159c2950a0d0abe0f08dc10c6506c66e081b082bb0db40ae8296855b0bdc153c817007d0a8634589d4852f08a424682ae852b05ec192882c850f186c0d08523050d0a460c282b280ef205c2e1814d0406050c01f81e11bce18dc03b863283bf00fc0a481de850f3514435419b8c66078203dcd59033501c61cc8071087a01ec44a822b0c3606846b68d6f062221ac42b830d052a06120f5c39903d6276203ac9d906be01d20f0cdef03c105a66f68168829337b40a4403f9bda078201ec03f007909fe6e48dd884fb33f4233414d9bea05320c6cdf5031909de6fa8514833711b40cd426f889a066a12ac46d0b6101ee03d882282fb05f4237425382fa353a0dfc28b0e61039607289d481e30ea40784079837e01e202cc05913b106fe1f3807180e2276203cc1bf0c6a01e2064c13b0192061a119c2330c49094631a89d680971444025821e8477127425682b6843f15d416d41a19152068210bc9d903ce013c0ed42138dea084a046cc2917b630f420d89db13ae117414a400783ca09fc003408b9baa205a03ccc2917b6023461889d701160afc1b686f5185201e41b6821384d20c32104c32506c1044e278879d022504ae614885902f60c9408c882d0255081646b81cd02f60c94416836c825704ac15442018a221a3c43841fb891a0ae20e9c5c903a506ee0dd83a483eb033c2e184c71ba907ae0f5808c83e704240fb81b28017002c4f041ed84ca1cda0f5c6b10831077e0a18202836707cc00181b280e309843588070838300ec10441a39b8e068a0d9cd6d1ade04241be837503d906c62bc8dea819f033c2e041a3819e377a0d0cd671af5066e6b285b4831b38742e341699c3a16120a7ce1d0b05053670f85c68293387c2c241439c3e160a091c7ad13b103c650d83a28127024c4f240e784fa279206dc4d9024503560d889de819b134c10b404d809a278a059c20d029d022e03d8432810f10ec06d407d8ba605a203dc08d07e9002e00589e480e3066c4404067889a16ca005c00b13b6019c26e80ae80cf01c400589dd0f32041418289db13160f1402b806700fa002c4ed89dd00e2041418283f700f501f64f1899f0602225c1878741101e)))) (q (q (ReplayFast.packedGroup 6 0x76405d80b705ee186c46b8cf30f0d020e4eb85d90105038661482970c7605f415980e0815b203c52380ac81bf0834240828d05fd032e67982911a8a00bc4ee40c18182351416580d68183279401789dc813730a4308815d018101c60378d810c760734038820900f501be03789e480f32fc403a89d717ba026a02ccc2900b201e431d82b70585026e4ec8bf10c6a0aea037c06f13be026c4ee406f93b201bc06f89d6818f032c063410d894a05ba081c255017503e61118a35045903d601281a281e3148c45540eb894a0b22033c52300cd02de6e989e313c2370426380b681d3356404340e58c7621ac6b085110762227c2e18dc103360182025cd6100950386139828681af35146ac826e809b228402640d58d1e0c5c1a640c980121e0a03fc9df01a60bfc03f823e818b31a41b640bf93ba0c0c1f740bd8506079c44d40b987fa12cc1db407f842201fc05e8089094a009c22940b78b7e0a9c03040b5855a0182055c1a3007e0182026c0e106c9000e001804d02d101860018061031902961d380e48107020c4eb40a38156275203cc07913b10126184804881370b3c4ea400b8016026a050c35106ee124a001c003040502765f889d90016096a049cbf113b2002c61482588007053c001814280ef000c03b408d800607d2043c00302e50206001820080f7000c1634071800601ea035c00304ed0186001814c809b000c0a4403b80060a12016c0030d7500ae248800380062792012cd590a462192004c7111205000e4ea89dd13b2276c4cc802b0d6e000c4ef802f13ae01bc004800313be276c10789e08013278c1ef81250892174c04e89e0800727640058c6913b600ac35b868b1ab2277402b8c29133230f42528025059e3604400800307da067410680d313ae2f6c01781290e1235145b4826b04c206a43088377112a341c22a800900d61d145f882d9073a23946e9805b0982057435e8245123e09bc67981af0c76044c3b48b55009a04641cd808d00e202dc42c82f708ae087c2b982f9062e021a004c9db13b2002c01586b713ba000c06989d7025200bc106819d07da092c02b89e300121b440b683e30c02278407e80c30ba617443bc89410b9200b418580d0805b02044ec800b0006278c10683e301fa034c4eb819d005627744f0894113b61adc36886010ba617442e483f90a9a092c3bc80c302da0024094802f07da20040488025094a015c2b182e30846055c23b84ad0822018407c831913ae002c01680eb051600ec3b382d704421a7c0d6408193c2278c40085390f1e0b8c211854d02ae11dc256841101aa01861d783ad0706217a013c0bf06d1000e4ee802713ae27640c9802b000600541f583368007000c4ee802713ae05c417f89d90506064c16780910056276c01284a500ae0c84063827513c2018412488010616031437e82ab0df60ecc44685d3079624a40524061888e08941bf80f70485000e4ee802713ae05c417f89d9059e02444ed8025094a1adc02b8999000602040838061018e09d4124824313c208bc37d80a5061603241d9408193ba009c4eb89d9032600ac01a801507d60cda030c9d903262774015801507d60cda01ac1710642031c380825e800709944ec802713ae0a0c0c989dd0122276c01586b71332000c01c80a10ea611fc01a82a3042d00d60498321017a0fac19b402793ba20044ec809113b6009425286b700ae2664017812900c20c2c1848949060614cc17f8321023a02041cd80350616276c4ee82cf13b204744a486b7025220040488025094a015c1e583c1035e0e0c07a8107111a01ac07580e90df6278c144828105560e940dd8757004e0fcc1c08425062900d6052831904860454103800304ca0a7c03589e3027a028c109803506620a2405a40a381e2217418e82e3102207fc333823280c3276c4ec802b0d6e27740948801004a12944cc8061079611fc061806b0ba617444f183df0afa063c051800101720b1410582df04820c641fc89e10b9218fc19d84870ef615340ba897708f212b40ab892d0822035c1e48057001600640d68537020605d4083821b04ce0a2c0e8410382360a640f6868d0516122206bc7550b32189c41d876105a5028e4ec89dd005600bc030847f00d6278c1ef818f0afa030c051823701320472051c9d90056277423f806b13c60f7c11b89d913ba11fc03589e301860f2c40089db004a12944cc8211068a04741cd80f5106a20ec08180c307820244252810d075e0e0c06b82130662028a086c00301860da40ef80e90b7211f414581c082070dfc12140f19002276c4cc82bc814b24bc1b380fb01b20c72051c281037501864ec89dd13b6009402b84a501220b3c400802f045e0c6435b812901e2005405c810301861d142978769117e0fbc18d80b106ce01843cd80a3014a05e40bb81d68207081c03583ef13c503c64ec802b13ba276c0128057045e0c6435b81290642081c08a811700d609944f1857d0e6e040c1458163013203c41214103805627644ee89db0d6e04a4190802500ae08bc18c820700d611c44f140f18426110a073c3e313c225041ee409d93be133c22481a50139039645081d50eba2222070c7110059036e13e89d4810f227c3d8808681af0c2c1718322814322d405040c98ba60272060c63b009902764bd81d28127048422840878b8606c2024c1990091) (q (ReplayFast.packedGroup 6 0x11940ec80bb0b7e341c3c388d70c360bdc40b803f0005007600e89db00de200c00682b50f3e267c30189d513c21bd413488c303020c5c4168295004a35144ef89e51b8227646c08d5907d22da44ee8d0707ae31a40ec8cf301761e1c46b861b05ee00bc0c980cd09fe22ec14f8046803b278402889e113b622f400682b50f3e267c62a8779048212bc298823510221b7c36d8600802327544f2866b001a1bd44ec89e11282020a007c093187a116c6348894801b31a4037800d001e2014158400f801a275401289df0122129437d88b5001e275c4ed875f00de173c1ac84b1110d003e4ea89dd13ca036c01289df0122129400783450686031a007c9d913ba015c4ea802513be1294007830b12a6037406c810a801f2754006806f0b9e00944ef8091094a1bec1d9400d93aa008c00e8109001a01bc06d8c2901262fc45b4807506a222544f08021003a22440bd80251a8a37046c08d07014233cc3c388d701ae02ec2df8d590c360bdc40b803f0005003601289df0122008c00e810913b612944f289d913c2374c6ea89dd00ae0b74013800d001e00441848171091e0dfc493818313ae0f2c40280fb117a02941b140279b8201bc6c0802517e22da403a809301b630a4050817b1a8a0d4444a8d0713ca33cc3c388d701ae02ec4ee89df01222784010801d112212946ac861b05ee00bc06980cd05fe009c1bf83ad129200ec11d80b8805f37040678cf3187a2fc403a89db004a351403780db1b02275c5ed88e50136358428881a3007e000a012c9dd004a01bc6798d0701b630a404989d913ca00bc13683510fda148c6e08d8100ae31a444a80a10f0e276c61e804b0152018c03789d913ca00bc4eb805902aa2754012830b00ae012c11783190e82061c0a88053053e05c4141810507be15ec3f783ef02fe134c0e78439036e1c04190808501de045c096805d027a217a031c9e3025e356403380db1852024c1368351112a27644eb863517ba1fb45f8812f16d2239403c806280cf2da417b8079020602da031c877014d012e03780db13b2279401789d700b205540298c3d053e0a646798d071852024c136835113aa31a444a878701420a0c0128897061618d45ee81050fda148c6e08bf11b020f2c1e0810f1ab22da4472807910ee18ec12a80a701760bdc05b81370af61fbc08a84d3036e0efc06181c7019e046402580aa80b3276403789e5005e09b406d8c2900a630f4308829f053233cc683809306a2275463488950f0e0284012830b13ae04146e08d81017a018c6a1820500ce02ec03b83c101e20bdc05b81370af6134c02c83bf027501de6ac806f13ca2764082802f13ae00944ea805305320a7c05e80631a86341c679826d01b630a461e861118d20c2c02b822f105a0db431d8077030e02a46e08d81012602841a888950f0e081403380bb13b61fb429189e10c360bdc05b8081027e05ac0bf828f1baa04bc19083190132045a03bcdc100de36044ec89e5005e09b404980db185231a40508cf31a0e0d4444a8787187a184410280670176148c4f080bf1ba603a2031c9e502e2276402b80db05060c2c2528091019a034c45b8223018e0bfc26f8097058a0514121805f087201cc34689f106de0f04031405399e6341c03780db1852024c4ec89e5005e09b41a889d518d222543c380a113ae05c402b8283004a0c2c31a8bdd020a148c6e08bf11b0203dc1c081e500a6134c52384d7039e05145b481a711ca01e461e88771ab201dc0538255094a024406982f7017622dc11180c705fe02dc1f782c50782017c091407780de27944ec81cf1ab2341c6798c69005e036c6148b6900f218ec13689d70c6a2fc45ee88e50452024c1a888950f0e02842918dc113c236046a1820500ce02ec0438dd513b201bc4f28c6919e6341c06d8c29012600bc1368351112a1e1c4eb863517e22f740e78b6911ca08a46a1820513c201e46c08dc10142019c05d814705ee30f426380cf00c200fc02c80f480a727544f289d918d200bc4eb817101b60a0c0828025061602b43dd87b917ba1fb429189e1024a0fdc068842f07d6137c4f181a70e02092445b830701d63564276846101c6350c07982750942044c45c8b68804b37040378d8113b22794017826d0126036c6148c690142341c2918d5919e60d4444a878700a62da403c8255017618ec4eb863517ba2fc44f08b55038e05f407882f700ee01bc6c08d0700a62da44ec89e5005e036c6148c6900f233cc049826d06a222543c38bdd13ae18d45f881c702fa03c417b8b551b8202842918d5904aa02ec4f084c71b82033c6838b6913b201bc4f2802f01b630a463480790c76275c31a8bdd17e2360405b8061187a05ac01f812b0346094c012407793c637540b58c3d0256094c6b08076814f18ec3c38d5901c204d2025c8590095025e053809703b500de01b89d48187030c08f414793be350c11580f0826b356409a414393ae088427580fd00b504ee0678025015504de1ef80b680b301bc06d8b5513aa073c3458b6913ca277409b8d431a0e33cc6348058826f1a2c5b482bf065e0b445ee41338266278209ac2870412186a099c8bd060d012e129804a825321640b04127913e170c15780608237076413781090456180c1b6411593ca087421686a88227341c03780db18521c24135826106a237046c088950142) (ReplayFast.packedGroup 6 0x14cc02b8097012a08e401289df094a00844f08011098e37040678007001a00944ef806f13ca27646c0891f016e01842698167007e1dd40d181ef03661442010c9d50122130407c86b9051607b200dc0db004a277c2528701047e0224113400f801e37040378d81004a31a404980db18522fc400681f113ca27640c98bdb0e121064050800306da341c6a28351120a091406b80bb064a278400884c719e618ec09a886b05820bdc0678c3d00c221dc01f85070252068a007c9d913ba015c007801b13ba0f240018d5918d20db44ec806f1a0e00340f889e10022131c0128d4513be37040498bf101b630a46c081f70bb2244c019804117b61c2420c83510142241412280d70176008c683800318d20db406d8c2901262fc400681f113b217645ed870908320d4448288a3004a351412280a1008a00940378dc11b02035c05d8d071ab20044679863b026a0bdc0104023805230f408780ff16d2239443b850710ea04d417b89d5005e027c11e81f30d1a0a24077400f8eea0e0414c810f01fe2da46e0806f1b02009404e8093187a116c001890505da1154634836d1a0e351412280d70176228c4ee8d59002233cc31d813505ee00844f08011004a277c04f89d507820f2463484c70662008c11e802f001d008e01289df13e21a341448042804327644f289dd1a0e2784263802513be12946a28dc100e202dc1ab816d07fa0c8c4a48533068a00ea00ec00d1ab200740f8809d00de036c614809317e222d45b4807506a2000c48282ed08aa27644ee89e51a0e0f2c4f08011098e00946a28dc11b0231a41b6824501ae02ec01080bf187a008c09a8cf30c75008e17b80cf00c200fc0d1802313b22794006802513be12944f081930bb204fc147877513aa0c8402483fd02a61c0401d402397b6239443b8507058635840b085111ada35bc42b84a119e62162010cdc1004a027406d8c2901262fc445a8b6900ea0d44001890505da11546838d4518d20db445189e10022131c6e98cf300e1007604e806f01b630a40498bf1116a2da403a83510006241417684551a0e278400884c7004a35146e08d81062200744ea89d900de27741e589e5017e37046c0809d01b630a40498bf1116a2da403a8351000624141768455004a351418881d90176341c4f08011098e31a41b682450c360bdc01789e513b204fc0b88008803b374c634836d048a228c03d401180220c44126801919e6375400180251a8a370404e809300de36046ac8c69187a0db4166845b120a119408d822b0176186c17b808d0f6e341c0724011801a07c46798dd513c6001c00180251a8a01bc4f28dc1013a024c5f889d913c2036c6148d8118d20db41668011003605ac4488bdb0e1210641a8890508ca08ac06080bb0b7e02d467981351a0e18ea008c9d9001a090c61e809d19e601bc4f28c69059a000c1b681f1004a036c0038d451b82024c5f88c291b0207ac1a8890508ca08ac06080bb003a00444f289d913aa064c27f8101001d00465ed82c110ee141c065818503420bdc6ea806f004a35146c08127011a3564008401d813a33cc4ea806f13ca276463482cd0006036c614809317e22d540f58351120a11944f1800d048630f408c836d004a277c0488dd51a8a37046c0801d069e2f6c2838193019a0a0c01c84ff01460a7c14c83bf00d500765b48dc100de360400180db1852024c5f88b5503d60d4448289e513b231a41b68007013a33cc1668465018202ec0128d450456003461e82a103e237540e380cb03420bdc1548161024d004606a89dc801f00944ef82830fe9002601289df05fe09d2003c0db13ca27644eb8193001a00944ef84a513ba275400380ad01a60a0c33589490606020c10d8034800f33cc004800f13ae01bc06d89d5004a341c0018c29012609b41a8890519e61e1c04e82ed08aa27746a28dc11b020044634836d040a035c00e80071a0e18ec09a400781760bdc00389dc803b27944ec8193001a0a3a004cdc100de3604012809d01b630a4049826d06a2000c48282ed08aa3514004822b01ae02ec00e8d070006036c614809304da0d4448287870042031431d4021804a35142418134803b0bdc05b400980060312003c9d913ca064c01289df01b6034c1ef801d07ee002423580df09ae10e4066802106e60dec00389f0804300944ef8091094a27641b480dd075a0fe400389e50872036c141802513be033404884a51b82278426d83bf04f2033c111835b00c203f42a6803f000a022a004c9e509ae10e406d8283004a277c048800d094a03ac43d810d001206dc02f824304e21a341d5806906d1007601289df13ca252418484210059004603789e507be275c06d8283004a277c069809113b2064c00684a50fde020c0a289490a66002410d834507421d24018400f93ae01bc06d89d5050600944ef89e5019a034c0488d07000630a4049826d06a22414679878713b2277404e82ed08aa064c0068d451b82360400c83250072079c02780f70242020c46b806d0872035c19680bb02e20a6463482ff06da18ec43581a105ee02dc0dd8211129205fc18d80ff01d9000e006802513be27944ec882d13aa048400189d70326033401c89dd035603dc14f8046800701bc0c08025001e02740498c3d08b60bb4008801d1ab2375437a89e104d2230c3018317052a35146e08d8119e6))) (q (ReplayFast.packedGroup 5 0x14400189e513aa31a41b68cf3004a277c1a1834501b6000404783111ab2267c263800d094a35146e0809317e230a46c081650b3e20d411889dd1a0e0cd40638bdb187a1c2422d8419120a0284115819703b2186c03880bb05ee374c017891507e22da2002c241095e17e4123807d0a6219cc004870100fe2f6c0a18c3d0582062422d800b08ca08ac0ec861b01760bdc05b801b000a039c3ba867d07b20a6a000cd590002003c683800318d20db406d8c2901262fc400681f113ca27640c98bdb0e1210641a8890511460284012819f13c200442638d451b82004c38080bf1ba633cc03840139a0e31a406d8c2901262fc400681f113ca27640c98bdb0e121064050802513be06740cf82ff094a00ec010818702be000c634836d01b630a40498bf1001a07c44f289d903262f6c384841906a22414451802513c200442638d451b8233cc038400f8002000c00e8c6906da27644ee805700de279468389e1000e276c00888bd133e003406d802513be12946a28dc1013a024c6c0800f0026005c1f6820d0166090c61e845b120a0bb422a824501ae02ec67989d5013e250431d80c7026a0bdc00d8775029607e402280fd063a088417185310eda0dc4099400f800200744ec806f13ca27744f0800713b6004445e802513be12940118001003a2774008802513be12944f289d9002a09241088345011200ec00789e1000e276c00888bd01b600944ef84a513ca275402883210ef217e43da804d0271003e0c383fb001d008e29981870696099404f80510ef214bc30088050eda12c412383b3047e02c43b14021804a277c4f289d9033a067c17f84a50852109c015401b93b205b405b400f801a00944ef84a513b2061c1a582a5053e0b9c1758293098a095c0a0829d06cd00060018d5918d20db44ec89dd00ae01bc4f28d07001a07c40128d4513be37040498bf101b630a46c083c9001e090c059800100de27944ec80db001a003c12180b3049e27740018d5918d20db402b8d0703e227840038011098e00946a289df1b82024c5f88c291b02064c0cf8bdb05fe1c2420c83510142241412280d70176006c08780ff020e30f45b4811d11ca058c29988770a0e21d409a82f7016e0bec16f802f07f20c8c4a085350fd614dc15c401b93ca0034121813113c2001c4ed8011117a036c01289df094a027c02880650ef21ed2000c239012a025c132810f01fe041c61e8b69023a116c03a8533120a028412280d70176000402a803717b6239443b850710ea0b0c09a8d6105ee04dc010400193c2001c4ed8011117a00944ef84a5003600043bc81110c02016c35a8214804327944ec80db0166) (q (ReplayFast.packedGroup 3 0x45f88c2903d6184461e4001800600944ef806f01b60004047801913c2001c4ed8011117a003425289d500a21de400488030eda12bc2fc8247001601bc00389e113b6004445e876d01b600944ef84a5011e200c257824700a217e43bc89d5003e006400b83b30f6a22843c1851700e603e40dc800480171c041d987b50191002603789e1000e276c00888bd00a21de400e852e800b05640ad803c80070004188824d003a35644f0800713b6004445e800300de036c01289df094a35144f28dc1013a024c5f889d91b0220141a2834302c633cc4ea894100a21de4634836d059a00140378805003a278400389db0022) (ReplayFast.packedGroup 0 0x276c4f080af01b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008806000080040001000000000004010004010000460000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008806000080040001000000000004010004010000460000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008806000080040001000000000004010004010000460000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 58, 76, 86, 100, 110, 156, 174, 187, 205, 206, 215, 219, 234, 250] 0x400040008806000080040001000000000004010004010000460000080000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j16.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j15.mp hpred)
