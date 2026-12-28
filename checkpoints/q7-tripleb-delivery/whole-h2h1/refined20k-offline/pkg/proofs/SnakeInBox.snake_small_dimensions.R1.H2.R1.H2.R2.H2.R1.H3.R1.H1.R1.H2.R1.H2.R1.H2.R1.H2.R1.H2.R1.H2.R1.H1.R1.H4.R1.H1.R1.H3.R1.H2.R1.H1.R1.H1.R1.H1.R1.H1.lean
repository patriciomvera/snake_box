import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ba354668c5)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043f879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3346288d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1942a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12581a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb355f2bc)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd2d9e33a)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1101e9)) (.fork (leaf 0x1021e42c839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa25449815) (leaf 0x143856))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe05b924c)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe618c29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b45588b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10e1ed)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5d03a)) (.fork (leaf 0x1161a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1a433847) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11b806)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b43284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd65a5348)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf24e)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0xda19431825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644a889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1a233c668cb)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10c147) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc34867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19626c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x115195) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12789e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd159b244)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x73066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b869) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdedb624c)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce19c23827) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7e881)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb956b236)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x120890)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c124e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1de39c678c7)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10413f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62bc568ab) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043c871) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3346284d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de39c63867)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdb5af24a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19623445883) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1a432845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda19416825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122894)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x6a054)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1141d9)) (.fork (leaf 0x10716f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10415f) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4c821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb8569236)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15222414809)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc8589310)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe3dc024e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0xca18c22825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1da3ac668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35462895)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xd219c32849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb6565234)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e434859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x110619430))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdf5b736c)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba56d236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda1341680d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xca58d240)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043e879) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x20238440861)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12589a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a804)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x106605408))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3b47586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b9370)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0x129822))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61cc31853) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac2582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x10f1ed)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122814)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xdd5b324a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346584d)) (.fork (leaf 0xee1bc33863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0xea1cc32855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb7d68236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124818)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234467851)) (.fork (leaf 0xf61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0xea19431845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ba36c668cb)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c658c7)) (.fork (leaf 0xf21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x4f01e)) (.fork (leaf 0x15a29451825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb5d64234)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10317b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd1d9c244)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x79072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43b839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021c437869) (leaf 0x110619268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7c881)) (.fork (leaf 0x1101a1) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb9d6c236)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3182b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x108153) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe45c1380)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xd219431845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10813f) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x107147) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4748b1)) (.fork (leaf 0x10d18f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdbdb024a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xca13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12781e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0xea1a432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x6d05a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b875) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d89b)) (.fork (leaf 0x108a0f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e638c59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10815f) (leaf 0x12689c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19222424809)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120810)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e22c457891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1b434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61ec39833) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1be36c678cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xced96242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6384f)) (.fork (leaf 0xd219c32829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5b036)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb6d66234)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45282d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd259d338)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1021e434839) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdfdb824c)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3446684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c828))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x16629c51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbbd702de)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x133836))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd9dac248)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcad8e240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x110197) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x1cc05980c1181e30445eb81a517822ff45c980bd149106965cd8baf034a2f0c5ff8ba50c46292a0d2cbbd17562eec5e88be117ce2fd2064c0c917962f5c5ef40cf97ae033c5f08bf7001630420d0c18d18b1029e6368c6b0342316c0538c5c8343024c61580e501da03760c68c56812703740d080cd17ee024c0678be2834330340668bf117cd03360498bd717bd02ee0018bc68127000c0648bcc800703340d081a50176000c0ce8092834b02445cc41a1830e2ea20ceca4b16d217045b340079a46001c692419b9abe00146b0419594ae35b44188d6e8327295c71389031c49064674584b11d19047608e8eb70a6e3ad208ec11d14b5063e76b80a51db1034e76f80091dc1033e0648bd101a6061c0598bac8193033c0c780910191063e0c38baa81232e4c5248091172906366268a510d4a313a05cca531aa6354405c82c114b1062e121820f031302245244187974604bc5d241858cb61b720c1c37306d2022a0bac9d914b505ce11d8a4e82e3147c52d416f949618643d8862a82db296c504891f13b105ae3478a5082cb08fc120824501160d940b28a6482d3077c0f0808482cf1e6c1358a4c81af09bc06b416589320d9c18d416394a60d2c4898a4a82c303dc18a415f91c6295a0aec241047100ee11882370076055e121808a82a709bc3c1414d841a2a14108414b8e061c04533411d9d6a3adc08e89ef14a905264918921010d05066438c9c827733541238cd6826f22c456f88aa82230fb408841359d3e0284750413392020412097c5f9149504b66e38ddc813f38c404f8e3282573b0409540a381463b2a095c0a31d9104a61f38122824f280c3db8a36824b294c26383468247296c2a88110823f39ac2288e6c823b3ad42a18eb681473b140518ec682331ca43938086822b1a144c041138ff62962088ca5b03c614d4290410f8f621e12086c0a30ac5042e28e8a5a82130b94170808480ff22a403f88ac820f056c21d4105915e2c1c45641038aa6293a07fc8b701fd040647888eb14cd03fe45d808c81fb1b8457586da81f7293c11d8a9f046d03e61bb8375010903de1a78355011503d67738ef6816f02dc69e40f3816e34ea078c0b71a7103be05b8d3680eb01d462540ed80ea3122075c075188d03a603a8c4481cf01d462140ab815630f2072c0ab1875038e0558c3881c302ac61b40df815630d2056c0ad183d03760568c1c81b702b460d40d9815a306206ac0ad182d034e0608bbc819f03045dd40cd81822ee2065c0c1176d03260398b9a817702ec5c540c781762e22001c00316f902be0018b7a81272db404980af16bd03160498b5a818723cc52b40bf8cb61b7a05ccd510ff6354a05bcd31000234ca058c92b125a021a056cc1301323052055cc31186602a63348a4f02ba2962053cc21152e308a03acc3f013a3102005c00b17f22f9a005c0c500ea03045df80b3176202fc5d080bb172202ac05480ad016202dc053800b1dea3bcc590400b80162cba053c0a7167902de05b8b46816302c45aa40ad815a2d92054c0a916e902ae05c8b8280eb030405980730176000c5e98bd517862ef45d68baf174a2e745c58b7d018602bc0558b5d16be2d645a680751695030e5b68b69018503165eb8be4812703145a48093169503160558b4c8187189452540c19766026c5da40b380e602fc5cf40738182030c05980af01562dbc5b88b6916ba2d7c5ac8b4d00e62d2a061c00316fd030605d8b8c817f02fc00180b9170102fe05d8b8e80072ddc0018b7881772e1404b8b86817302a40598b72815302b40548b62815b02c40568b52816302dc0588b44816f02dc05c8ef31de22c7a05cc00b165902de0538b3a816702a40578b60815302b40548b50815b02c40568b42816302c40598ef11dde2c72059c00b165502c60538b38815f02a40558b4e815302b40548b40815b02b40578eef1dda2c6a057c00b165102b60538b36815702a459f80ab015a3bac7748b16815b002c59240ab814e2cca054c0a901563bb47758b188157002c59340a9966a029e5228b3080172904591400980122b5400540a580122b4c00540a380122b4400540a180122b3c005409f80122b0c005400780122abc0054005800a29dc003409d800a29d4003409b800a29cc0034003800a29c40034001800229bc0014099800229b40014097800229ac0014093800229a4001408d948e290c531408b948a290453040879486291c52f40859482291452e40819006001a03fc801000d01f633c800680f7176400140798ba2001a03bc5cf000d01d62d1800280e716840014071800e166c002406f800e1654002406d80061644000406b8006163400040698aea0022033c56f0011019626c800880c70b74002406185b6001202fc2d90009017616b800480b70b54002405985a6001202bc2d10009014e167800480a30b2c002404d852a0002025c16f000901260b68004808f05a4002404182ce001201dc161000900de0598004806b02bc0024033815a0012018c0a9000900be0538004805b0294002402b81460012014c0a10009009e03c8000804b01dc000402380ce0012010c02d0001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3ba14bc28b1c8506661458e4480470664011819e834f069c528429594b20a4e0ad81ee852304ec6714197949a010c1348196851f33541308cd6851b0b04458428986aa00fc18c428794aa023c2a081fe81ab02440dc80d503820502141c35106a62992109c0890486084a11bc145046d09e62a08278846f010c25781a2838f294c0db8db281cb03d47328283046e03cc0c880a3032a04ac144400b837203941468c6f038e0a1c005428d818a002a0e3c1c718b50a2e71e82631c7d06e66108147184503d60dc8a528123024402280f485133b5406942878176024a106c1c118b902060408206822b262c08a408181020832024c04901150a162a88524850739d473b811f1cb2397a13cc08f04f10a060e08c8a80072f5c001427f9b0636620e3cc81038e320a13eca5900ea2adc0fb427b9c9a397a12bc08904ae06ea13cc145041509de29a852484eb051421141219412155452c411b97fe2ff408d8121011509ce6f68e0084e334fc1598d4080f3077c03c81e084d732cc6644267931625e20bdc7930d021e320bcca4d094a05140bc817b033105e652684a5028a0a9c0cc81790109098e4978a5b0802249452c425b862a2acc18c4259810a05a409841bf87de06fa12ac7a70f2202d2129c0b3019909461ff83fd0109065e52684af028a065c5508198849f295c41781ec849b23cc1e28a548497392c73042499c963972074ce411c3a03a2123cdf91c1508f66e88de4847736ac6df42399afe3652063cd7f1b3502de06380b68343336c678418799b633da0c0ccaf198904d66578cca823b318463c40e798c231ca06ac0d501ce31d206ac0df01aa318a057ca5102ee06040d08a4c8007000c5f680af030e301206fc00301be04d45f740f381e604720c9c193023908de7348e7a846b399c73d42339cd239e2118ce671cf108be7238e56845b391c72a422b9c2a03ba114cdf11c0d089e6f98e04844b37c470242239b8e377a110cdc91bbd06f66d08db6835f368c6dc40b98172362a003ccfd000d063e67f818e833b334467340ed994e32ea005c00b192903960058c92800703940018bc881cb2f145ee40d39d9e034a06ececf1da5024e0498c7c818b024c63d400b8126002c63f40bb818a3192049c19d01ba03b407280bb012630b20cec0c518d1066e0628c6681a73b4406940a39d86028a08eceb10239065675681bc81e73a2407941939d0e03ca078ce8501e1064674180f081df388c07740eb9c4203aa04fce1f013e064c715409f813e38da05ccd4d0171038e6a580e281c3352407040b79a8a02da003cd11000d063e689800681b3343c06c418d9a1a0362065cd0b0195031e68380c681cf035462f40df980602ba06ac187031a039c06f8c25180203520c6c18d18a1061e5f58135978a2f62048cb59012103d65ab809081a703d4069818f1db9034e0698ee481eb03d409a818f1db504d60698ee281e703cc74e81911d2503ce09a8ea681e303c474d81911d2103c609a8ea481df03bc0c98e2e81df027c71d40eb81d6064c71640eb813e38e2074c0e9032638a2074c09f1c6902e607480eb01723572075c19b1ad503a60ca8d7881c7038c07480b91ab503a60cd8d6881c706546bb40e181c2038c05c8d5881c7066c6b340e1832a35d205bc0b701c202e46ab40e18336359205bc1951ae5001e05b8007035e3482003c0071a5d036607980d9035e347a06cc0071a59032e07880cb035e3472065c0071a55031e07780c7035e346a063c0071a51031606280eb017630a407140c5831a3152057c0af01d2038406c8c26815f063462940918196061c04880c7015e03140ce4045808a29220d2ce1b1c32069470c83c51c3506960618a5482ab244c525403b8076293a098c09902fa055409841858dca06120aeca510f6206920a7ca4f029e0572093ca0914b2283c0838a4e80130024093421f94ae237c57288e6816b1e14528409b813602d210ec52114b5086e21d8a5884331aec5264217874a2952000c0010f9d08364a48a58840f254452c40a5814a15ca102c78314a1080e4738a568403237c52b41ff874629520fec3a914a903460688a48800b001416f41fb887a29620fbc44314b107d62208a58832f065c526419f833e29320f9c0990c8507c611b8a4e83df08e452741ed91ba295a0f5c34314a5078635c8a4c83bf1acc52641dd8696294a0ecc34114a5075e4ec8a5a83ab1e2452841d393c2296a0e8c9db14b5073e28d8a5a839b18ac52541cb8c66292a06dc78514a103363c08a508177036c0668c0917ae292c5f38bed17b602ec5e08bc30393186c52b40cd819a2f9a0e2cd0302ce34020ccc1991499070e52b88dd1616057a0e0cc810dda320a0dfc3f1010902fe37280be833b06745b540cd819a2fc208ec11d1d7506f608e8eb8812302445cb4187830e2e9a0b2c2430482022c1568165063506e674a8e970372133c52c41bb841e2a6410941b99d2a269474b41b79b4a0d5c6d341b59bea22f46fb41b19202292a0d7cd17016634520d5cce5199233020d4c8f311de0b8c18941a78f621e020d2c6190f0106863c98782819f056c22140c9863629ec18b40c18562150420e40bd898e05dc24a40b38f6a2942056c147029902ae1db88bd14a9029e1a38a5280eb10fc52c407391ba295a005c0a7034201d40558093185e02b406780c90016) (ReplayFast.packedGroup 6 0x85a14ac02701ed09466d782508137337c04d429186ca059a147c1e703d20212145c83114ad026e6cc8cf50136360a12ac2551cd90a060a08cb4830305040c042759b5e09446ea426f99ea026a002c08b01ee0012130c141196a332212fc4b112f9097618d8a7d0631095e258823684ab1194233808a840f052410340a584da0f2405240cd83ca033211dc535051508e6477881d11d1069e3d881a715f6036a115c91f14120a6a10ec5490a560872110c239044101be03780ff0bda04ca113ca510d1a1c4c10240fb81f604bc45441378fd604da111ca510d1a08120e9c1210aa2074a0e8ccd5044e335a0cac96f03a104ae0ca812a844336ec11d41c59b76088a096cdbb0259000e0e28002828308840a0400b8442002c6538cbc814708ac051412b845604aa128cdbb1b85091e1108ca4848b0884650423f9b76371211bc1450a6a1072117c1e3149d061e0c3809a845b12c44bb4171827a05c2115c22b14b23af450b8ebe84573af408d8ebe844f098412e808a8443325c0f28c988427293c6608ccd052107960f28a4e8423109454c8420841b0a7c731420b87860a8a0f9c3c303e507e60c58161811600fc0b041f3807e0c720f0c535042107260a281c8837f0fb429a81be839309a410941c794a6131c17181d8826304f409841a5834a07165e081c91785047608e8d9c837f127c13a40878e1e1c4404341839b4a060c6d340cb8136337c67a409b8136032a05bc09b016d063604d818c800f026c00341af837e127424a41ab82b6111a0ccc143089e108a0b8c541041501f60b88489021501e603c807d03c1029629880a4832739642168e5a824b294c07b812482cf091411f8a6481cb03945258a571202294452b86190f62093c066411194ae20bc088403180622962088ca570c2e03ba083c10f08da25f2018c4cd0061026e681810d1a01024e0b3809300ea31da049c093191d01d66408c83154a31ba019c6350c6e0232018ca590aa2041a008c11114b5003e008800f14b209442a8815900e900a601880330052026a0c7c97f15e625d20c4c5c11495051e07f808d0fd622c2077ca57120207b2015c81d0055038607781468197032c07040c5818a323a0b3c0931921051e0cc822e81bf037c6c4411d81be361a087c10f1346296208dc555149d043e2678a52821b09bc52440ed949e2824090829481d709a411b40e58d32294206cc25514a1033e52c8551019d035e38786490d0e07ca06ac0e30239031e417882d010d027e70880ea81230fcc1fa8084806f01140ef402d832608b2013c027149a05141234029805200b410740359bfa0a5c706809e806700cc01b820e806300c401a820e804f295c013815f036100ae418831b0506294a013ca510d1a295c0d88a57004e29440b3810f1495009e279850b09f6062406a8ceb048e051462d818b197e02446e581c30a1607b427d8e090a1a3aac0638a5714a6091c0a2813d149220c40c4824d028e13ec279850b0ace159424e897312ce294401580d7008a009c0ef82a70f360c6c107825704be0a0a063ce7d1bea3af46dd8d7b018e32ac64b8bc3034a08346528cb7199a02ec08e8281194232cc0d58cf9031a037c6c380ed051e067400380b91992337c67a80cb01c2360c6cf81af025a071c6e28dd9044e064c52981b71b2236646d78dc31baa37bc7008e1101d606641178de11bd237f4706809f052e394c0728e491c99035e524825b0626034420c81f904ca04341414027808a00e40ef8085004e035a048ca57038607b4418824d048e0ddc1ba80911cfa04f4115808500722922048c0c717ae024206aca51006e00bc06a402b94a200d401580d5841e059c0f8407d80fa0232063c1c514a102460e18d7b1956142c64b8bc3023602441068ca5196e333405d811d0502328465981ab19f20a3c6648cdf19ea036406f8d8701da06740c780b9019603846c18d9f035e0aa46f08dbb09f63af4704850d1d562f9c06a8181034202dc0638db51b8a088411281931af6294c6c881b7047236bc11d8dc31bae376c6f78de91c0237f47088e0d01d6027c0cc8297045e394c0728e491c990aa66fa83bd1bed046e00e801b02362922123ca4f09e6142c00e801502ae053452440e9848e03a20f8c0db016607c2152c61f0c3a0522058ccc919bd0006058882d0001055e120815684372924021826901a107de10d805703ed0a8e01c83128543295c30c8a571202070a0dcc26f021e2942089c1b90225058624e8160853b127414e429f83323942080ca59098207da050c23f048a0934477810101421274532816506d60a7612d803f02c90a6e38989ed13c505861718160827304e414cc26904150a2e09e841c849f295c0f6824f051504564d18114851720b408c4115903a0452138c681021d07260e48a4a841b038c0498c91191e083408e422b85621274189404184160104107421785560c6a0bdc7b102f5030624e80c083730b0452941a580062f9a0cdc539042d043e30c810e8327069411540e985160694074409f834a027a071c1b9033502de13880b681c309c407040df84e2038a05cc271017103160dc80c4817706e405d40938372024a048c1b90122037a001c1b90122000a076c00b01d903d607a819281e703d407940f181ea03c20c8c0f5032108be145822e845b0a2c11640eb834a03aa077c1a51c2e))) (q (q (ReplayFast.packedGroup 6 0x1ae120824300d60d9c1b7808a810309a40ab8019027e0532004c00914b501f6589897680ef098c0c789a307ce296202ac2b1075d00960418024809f296c50481d680030b8c00040098aa2042a000c00914b600043c982271496186452b400194961a3452b86190012240400083e500aa2962000ca570c320024480805500ee002452b80290002292430c8a5b1202127406480ef098e0c84093804e80ef002452b80290002292430c8a5b1202127406480ef098e296403b8323024e013a03bca570052127452480c9069e0d5452781570c32296c480815f035200e42638077093a03241a7835502ae02cc12980b503ca043404081bb038e2a6404182bd04b101de0ec8113057a05a407680fa809f296c127896f02e901160508018804b051414c40099492292c0278a5700121e4c388868d0049002652b8619008a002402781e507da00042638535149e0284014849d01920a5424a4045809e01143c9871114ae1a3401240458012013c0f283ed0002131c29a8a570c3200a403e808d093a00cc08682650d1a032424a80db06aa0d3c2b38a4f0166080c14180770a92296406c810a8013292c0448001093a295c0bb816b009e186448081ed02be06a402280090e1e1c440634009893a03241a7835503ca14d4527800902ae0434056896703bd023629a81e50102293a044c0291495013e5248a4b14ae186402787930445013e52b8619149e000429a804f0052020434681528103028424e80c906aa0d3c00c407f825a089203ec49900b30d4c06440338aca00ca01bc0ff026e023200cc1570032022a000c68d1492292c000803714ae1864480805594b6093c0b640379496000452b8619120201cc03e8ab3055a29641f28a5700021864480815f049a01cc02a8a4f02b601fc52c83e502b6131c2a2887f03320584044824300b200dc080811b051901fe03f8a5914b625bc0e9407f815e09f40b084150112090c02c407d94b61c4c4f6819480b3106402c820903ca054a02cc419089e10540a6824302c1015652b82af034100ee532816704ca083a01bca5902b607d2014ca57120218640e14025920218640ea80730e1e031a000ca4b1492000452b4019811200a2000c0010166186429a82ad0d1a0aa4066806d01b604343c98a4f001309340c580a102c100061f682e30d1a2404012861902be070c1268001003e007402881248003000400a801702c100060008a4f0012240430c81c302be09340398157007600cc0f1821d098e004429a813115660a9c2a7849512ce20b4417817f00b20214056808303760154086803704b5002648086190386057c1268009002a005c00c81608013240430c81c302be01cc012800100fa007c00e800880fb1864416882f00b2259c52781570aca159c12681e30a6a02b40a681450286022c013818b00fa0434132854903be0a0c022825a80f315440d5405585f60a0c13280d1042a045c02a4077949e154414940598f26021c10240558286022a012c68d0049013e0f18a4e804b0094527404d80a201640b14041996602c41374025809e131c0f1802514b2033c2a8815b00ba07ba01dc4a5017900ce25080a4804b00cc30c806f1202078c0008535039e04c402a804d010a009404180970022040c2a78123009e01cc0af81c3049a2acc15680a502ca01040b940338aca159c0f18055009e062430c80010a6a04c4037890100e6057c0e188eb11e2093455982a7055a05940428097010600ec2a88103008205cc09780950266073403f81cb02c222e43db809d028604440a38033042a1e4c03b814b0436054c3958218808302a40d981ad023203ac063896d12ce20bc0a4808101ae02b4020810d00f10466054896d105e081a01dc10b004a00ea000c3ed000104460a1814d0096108a057ca5902a2113c13e40a184820b02000c00114950026028812480031a3400084f70a06145c2868a570c320b8c2638a4f0012000427b85030a2e0282004c0cf054224045248a5702be01742638411049e002424a40a182422922020c24d031601040b04009849a293c1298153015e0282000ca5705661a3400484ff09ea143c5278a49024200c40898001022204640ae400985c6131c00441218d1a0ab406cca4f14ae186415480ef04560444036882d0232093412981530143053c0fc400994ae18643468535156612540bf817d01b207a45278277050a153c0908a5901de08ac480806d123e29244b6824f014a020c00489e302a6279405081ba82fb0a9c0d7817d01090b060a1814c83ab081457181d4831b337c0c642bf84c625d212bcdb30389034e4ba897904c6095a051c0a301a504d630c81348573037c6ce42b78782059a11fc00301cd03766d98246817314e4047820e80db295c480861902bd01ae0b3836b04050006035806d0001001e00380b88147028c06e41c5847e071215ac23f1bb5091e11f8dd8818b031412340938126091a0c6ccfb031909166468244819b1a3406641a7834e294210ec21d14b50abe4808a4a820f12c408342919c0237846f6425584aa39aa0f7c15703dd061e66f818684070a440ab41419bc237a209ac901047101c60a0813480df01c403741a194ae23bc40e8202816f02dc0c081a0844335ec5298d91036e0882154ca5711de207410042a38962084214dccf9031907860a281e0852f322c1224217869e) (ReplayFast.packedGroup 6 0x36440738d7b1cd6046c00e813b1956000c14580731202292a001c0a5042e00e4258800301c60f0c29c808f05560aec0298a59075e03e40128122800700145f380031982002c010826b023a010c13184b10245010e52c80ff02b6028c06a804280430aac04b80590041004e03e8012809329642a8815903ed010e70483e71cb2392406f403b85560d3c047853901a2010c12e831105160b9425580af01f200841d740278092003c0718a530786025c04785391b220a2c40e80a5042e35ec07380270072010c1848065149a316c6f0868d020e098c01083af01f238240128193195602ec049811b003a04ec724825519d63304058829b00ea00ea024c1ed1202292a01dc11d04d6026c06f402584c602b2010c08f0a72078c1d883b50702036404a806900ce00ea007c0e30786025c047853903c6016c1ba8377055607fc02f80630156014c0108155022207b40e183190072021404c800f018e041403d808302e1008607183c3012e023c29c82ab03fe014c031805f00b60ddc1ba802101c6294c1e1808f0a720aac0ff806300be016c1bb8375004a0a2c40e8319042e009c01c84b1010a1a640248263015900960f68901149500860f581dd051600840428025001e29344d1868d014211dc04840ad827a03b2050c979057e0a8a013c46d090a085a004c1e30a6a02b400480a1004d02f60f18120804f009c04540718d1a09a4526406b8196038200bccab0176024c05881b51bc23824527813b1982033403580bd00e2060406d826b023a005c139406d818601b205fca4d017e0402054c34f0151037e07280de810f01d40434047808e2922038ccab00e1038e0728a5a806b039401a40e181ca038a06dc0e501c102b607280ac8013039400440d981ca073a04ac0e5021501ae05d80bd04d638246f081b5019a036202dc05b03f9006e15b806a802b005400d801d0031021e0c6826b1981016e02d8116802f036c06e8017030d01c60388086808f011c0a180ec8017293c09d8cc11956002c04980b10129020e13480830255039e6bd81b7000e06f204ac00301cd021e0c68094809701d41358261195603340438c6e801b14d40064047808e012a074c1bf00ba0402043c08714a102fe5268269008605e2051cc6f01f9025e52b8119149500d66f48035025e04e411e80e9028203cc07880a280b312a402c40378f62025c05f803681b300d40c080d881fb293462d80fc8153010c257806f055a02a207aca57022a0a9415440eb896201ba071ce09037a03ac0968273005a038a078c125025203c200bc11b002e074206cc0d91bd1038604f80e1023d038e118809f041a03d40a581250145037e071812701be00b46e68231036a04fa08fce49023d04a673881370265047e097813901ea028c092814b028e047c72c827a817f061456c80be81bf038c13a80df025204c206fcde101bd04c6016809f026104fe13980f5013e05440514131841a04c40a7814b027d0546106814b024903ce73b80f2828f39dc0a340f19cee03c20a7ce7501e5052e73a81468283393412540f59cfa03d2093c257024d037e06f8126825b04b4093412b821a081207dc0fb02c100465048010809f013c52d4129828204aa081c68d04cd03ee24e82e3055a0d3c18d40ad8252296a054c1030621013e48f80ad0152013c06340b7816e088206cc0fb1ba9033e06c80ce82930d540f941479cfa064202ac53300a9021e0cb8086827f0494051408794ae292c30c890103da20bc416808702f504e611a8131026f047c72c412f9c9a04ba099c2491ce504c614f8232825f0a7c732412b9bde380a093cded045103d675580f481e73aac07941259d5604aa08bc11714a9046608c8a5081d703ac529412393461a644be40b3856202ca08cc6990231046e00f801d0305005e00a80170305038e12880e281d70ae408d40db9b06036a038c28100e1039e65980ea81b7036c07340918122109205bca4f198204ec05b41218a6a011208dc1b701b9010609d80408233294430c81a6822f023c0cd4113803a006c00a810d0f2600645244111851605540f64103851609341004101893e08da07fca5903f62b2c0fa40cf80ea033c62e40fd838208fc0c040e781ce36446cc40fb84a203560c3827e80df0d3c037406b80d60a7203ac0d5052e091403a80cc81df00fc12d40ed88462acc20f40eb99920632001c003052e091403a823e81cf36d412340e39b6a0ad206fcdb50389036e06f8d9e811b023465b4093812632da06ac1a501a903660d280e28007000c06a400b8006038a003cceb000e002c04981a501c502c65278cc1027602c2037c2ad0191002e6608a4f001604ec0ce403780de00da06bc1e3014103460478539004b079c09c401387ea08ea006c013001a0a3c012404b80960532004ca5b0a6a0f9c0f18008819f31bc0e080bc819b069407340c593461a6412f40bd98ee0a5a05ac27114a102ce174820a8163333467140af84c611bc11640a5869e0292027ca5b0e4e013a056ca5b0e5205b2054c699134625d2052c2ab0631025e2db86e901f901f6258849d00f9004604b8011149d02761348278812f046c50b8a58812b04ec527408d818a320404980bb18ba316c5518c828047108c011819e81130d5412d4049821e25f2011c023009100c60188a5880fb01f44bc4031857600c2041c68d1499)) (q (ReplayFast.packedGroup 5 0x293c003800b04fe316c13a80cd016e00d2008c011002a292a004ca59001100563408036800b294400983ed000a292404b808f002a127406083c30562084409e8a5305c6052400b8a4914ae004c24e80b3026a292a00bc0f900aa018c05e8a4e802b29241348a4d021a292c05a8a568027038c004800314b1003e0da82908007025c52b8a5300061a645284003949e003c0098a490a6a035c0f18a4b0372005407b8a5112020014524861900da07b4001828b01dd003e0078a4a8007292400180bc802729440278a56801f001452b881d11de087a004c00514ae294c5248a5114962404014861900da07b41458a4f001200fc0444009812e29240018008801709a40f180e9028a14d402281e10392008c01e80f50346076c00d4007949e3304020400594a6038c00281e3149d00160038a4d14a21a34009800b14ae292452a83c305620a1c2a08a4b120218640f6828b149e0a24007808b02ae00bc089800503e1004e0718a4914aa025c2a080d7149d002e525802914a1001e071822f012e292404e8a54800b038c29a8005000e000c071809703c6002c071809703c6000c0408a4d1496044c05a400b808e022a003c0e30006292c03689010a92153c04b815703c613b40a680d7003209b41328409081a00ac0f640058006292c071809702ae078c52a80b900e206e2001ca530016207400180a91499000e009800b103a294c0018a551b96364400b800314aa004c529800b103a372c6c8801f00260014529800b103a01bc0628263000629540548c5b1c9207046f08d7b000e06d46e580e3012e008472c8cab0176024c00e82551b22046c09d8cc10162012c0438ceb00d5005e52c80e3038206d40738de100fe35ec08d809701520f9c62d803118de005a010c2bb099a113403c401f836a039c6f0807f1af6046c04b8c6f038202a462d80168027002c529881d069e001400980210016294c40e801d003e05540af824d01f500860ee8051093a0322009ca53103a11b4037400b8016004c00182a914a9004e529801d003e080412680fa801700140018a5500160aa40878a530d32004a005c00314aa0014529800b0042038c11c804d004a1a64069402582062932010c699002703ac4bc400b94a6002c15d89a314b1002e005815500e5002e529834f03b9001614580730361000e52980e3012e14e404783c3001e009c001805700c6017403083af06ee0aa434c803b149a001414582e3021201dc0098048800b038c1548a53014a058c053803900e6292c0c480f90132031c2f9816e8007003c00f8a530786007415480fb01c6025c529801f0786003c01382a905561a6401d8c5b1bc2) (ReplayFast.packedGroup 2 0xe3012e29240008a4d001a004c1f680be800300240018a5114ae001452a8a53000200244d180111c9238240028a55036a37846e58a5314923644004800101ea039c03f802d1af6025c6558c6f011a0704171849d00660fb40db8567092233ac06782130536047406e800f013e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000844000004080001000000000000020044020000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000844000004080001000000000000020044020000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000844000004080001000000000000020044020000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 77, 86, 90, 101, 156, 175, 182, 206, 210, 215, 228, 235, 250] 0x400081000844000004080001000000000000020044020000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
