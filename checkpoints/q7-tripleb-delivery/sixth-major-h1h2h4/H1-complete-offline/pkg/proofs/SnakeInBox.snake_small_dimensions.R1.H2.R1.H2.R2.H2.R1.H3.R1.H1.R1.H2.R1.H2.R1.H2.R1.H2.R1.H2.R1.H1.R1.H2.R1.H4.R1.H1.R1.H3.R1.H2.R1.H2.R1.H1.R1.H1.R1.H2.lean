import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a452889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12581a)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12e25449883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x138840))) (.fork (.fork (leaf 0x101147) (leaf 0xb355f2bc)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c728c9)) (.fork (leaf 0x104a07) (leaf 0x140850))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14227c4e89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239c728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x101153) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x116a2b)) (.fork (leaf 0xf21d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc05792f0)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e27c4781f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x104177) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758730c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b859)) (.fork (leaf 0x108a0f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045f8a1)) (.fork (leaf 0x10315d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11318f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635469853)) (.fork (leaf 0xd219c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1021842e851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f43685d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd4da2246)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1b432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239471865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f88e)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd159b244)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e88c)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62ac51883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e638c69873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12689c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xce19431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a432849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d81b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x1021e43b875) (leaf 0x13e84c))) (.fork (.fork (leaf 0x102151) (leaf 0x120890)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021c434851) (leaf 0x114621440))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10f18d) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1141bf)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ba36c668cb)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x121812)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10e195) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbd5732e4)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0x12a824))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a625449883) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x107147) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b235462895)) (.fork (leaf 0xd219c32849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43d85d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb215422815) (leaf 0x123896)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b924c)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc738e3)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce19c23827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce31c53867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122894)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xea19431845) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc157b2f4)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61ac2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1422744c895)) (.fork (leaf 0x1c629c51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0x102131) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa25449815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043c841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca38c52865)) (.fork (leaf 0x108177) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc8589310)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1021c436851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631461883)) (.fork (leaf 0x10815d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x12223c46889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x102145) (leaf 0x1be36c6b8d3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d439835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0xf61b43584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f44087d)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xda19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x1da1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12789e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a228448889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb255d2b8)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2844f897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10117b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1a432825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e634c59873)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdf5b724c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19231c62889)) (.fork (leaf 0xd619431843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba56d236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da39462865)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x107151) (leaf 0xca58d240)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722a452889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcbd9031e)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc778bf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434865) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12589a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16625449883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x104147) (leaf 0x11a804)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1941a825)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x123816)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219422825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4581300)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61ac3182b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdd5b324a)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea35462855)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19422825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca38c62865)) (.fork (leaf 0x106a0b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc7d8830e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144858))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a631461883)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11518f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c718a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720d419825) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x102169) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023e440879)) (.fork (leaf 0x14227448821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b124a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1151c5)) (.fork (leaf 0x1021842c851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd55a3246)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d436865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc658523e)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744888d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe0dba372)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6a054)) (.fork (leaf 0x1722644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c62cc51883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x19626c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac32863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f89d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345686d)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x104151) (leaf 0xc9d8c240)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021c428831) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045f8b1)) (.fork (leaf 0x10215d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11018f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e61d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0x130830))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e434839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023e478881)) (.fork (leaf 0x10f195) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1cc32835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1d21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1a625c49883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10c147) (leaf 0xb4d62234)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235462855)) (.fork (leaf 0xd219c32829) (leaf 0x106605262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x13e25c4781f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd45a1246)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1a432825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f80e)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x129822))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16224446889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da344668cb)) (.fork (leaf 0xca18c22825) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1942a835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1662ac51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12681c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c63847)) (.fork (leaf 0xce19431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104139) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10a177) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x120810)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1101d9)) (.fork (leaf 0x1021c436831) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x10c15d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14224447889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c698c3)) (.fork (leaf 0xee19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xced96242)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbfd782ee)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63d479873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x102159) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea39471865)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc758723e)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda19416825)) (.fork (leaf 0x17e2844f88f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23a4738e5)) (.fork (leaf 0x102a03) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7506a)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x143856))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a232463889)) (.fork (leaf 0xd619431823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4e821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1131ef)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x109151) (leaf 0xcad8e240)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a2094c12902562182155c4c314d50a9637186dc85472974508821513310a86755817b1d590a3616a81368513252c10d4287951e04c2142cdc51bb50a0671d81791c7909de766827684ff10ec297427d89e20c9213cc35f14b105fe0bf8ed684ef05fc76a425b84b6296a13ac99f133a29b2138c537156214b2134ca510fca1a4a0a2c1450292217a092ca530e52049439341a189e2068212dc3b515720eda12cce7d095239fa129cec10ab23b0a0bfced102fe3b4a127c7610ebe05a2126c21513bd046608c816c836b06d4125c83714b9091652887e5046108de1af8a58846b1d5c53040a38146196452b42338a622982118ca51126a1a42052ca570cb20292117c47708fe01b4252816a843f065c24b421b91ba2c0c46d4217942221fc46a421592ca259c0b442138d2a2942108c945129229b2107c5691442295a105c8e5041508361c5838d02cd082e474816c840f1a64528420594ae159c050828a827704ec09e816a8407295c14a8aa7052108060508a1514ad07fe1c2838102cd07f61c4838702cd07ee20c841f03ef21ec49141f59de63c0a0d7c1af1a7507ce0d78d3883e306bc69b41ef835e34d20f6c1af1a6506460c88c4e83d7064462641e98322312a0f3c191189107960c88c468337066c62041e3833630fa0f0c19b1879077e0cd8c3a83bb066c61c41a38346308a0edc1a3184107660d18c1e83af068c60e41d58346306a0e9c00b182506c60d88bbc83a306c45dd41bf83622ee20dec1b1176d03f607e8b9a835706ac5c541b983562e220d6c1ad16f9067e0d68b7a83272db40c9819f16bd06de0c98b5a836b293418f40a5949a02920d9cd4f106e35420d7cd2f000234c20ceca4d033206720d4c0890101069e5c98b95013318fc04c8a5a8347305c0b98c18833730d461b819994aa06640cd8a570dee29720cacc251542309a0c8cc4302ee31120c4cc0318022f5c54c8bd880172f0c00581a503622ff40c48bad177a2f3c00581b101fa2ff40c48bff17ca2f9c5eb8bd917962eec0d98baa83132fb45d18a911749002e0da81b703622efc0d28bb1035e2e840d58b91035206440ca81a3034e06240058f011dfe2c82005c00b165d06260c48b3c834f069c5a341a383462d520cac19516c906460c88b74835306a45c141b797a62f0a0dac1b1034a03f45f48beb17ae2f645e18bcf177a2ebc0d9cb9b17262a2c5ca419383262d240b78b4a8327064c5a641b1976605d45da41a581fa06bc5cf40fd836206cc0d2819f03262dbc5b88b6916ba2d7c5ac8b4d01fa2d2a0d9c1ad16fd06c60d58b8c835f06bc0d681a9170106be0d58b8e835b2ddc0018b7883572e140b88b86835306440d28b72832306540c88b62832b068c0ca8b528347069c0d18b44834f069c0d48eff1dfa2c7a0d4c00b1659069e0c48b3a834b06440cf8b60832306540c88b50832b068c0ca8b428347068c0d28efd1df62c720d2c00b1655068e0c48b38833f06440c98b4e832306540c88b40832b06540cf8efb1df22c6a0cfc00b165106560c48b368327064459f8193032a3bdc77a8b16832b002c592419383122cca0c8c19103263be477b8b188327002c5934191966a06265268b3080172924591400980122b3c005418180122b34005417f80122b2c005417b80122b24005417980122b04005400780122adc0054005800a29f40034177800a29ec0034175800a29e40034003800a29dc0034001800229d40014173800229cc0014171800229c4001416f800229bc001416d949e292c534416b949a292453341699496293c5324167949229345314165948a002a0b1ca25001505864e4800a82bf27140054153909e001a0a5c84b000d052641f8006828b20f4003412b9022000a094c80b0005049e404800a824b1c0400341238dfa001a090c6db0005047e36b8002823b1b4c001411b8d9e000a08cc667000d045e3318006822b197c00341138c46000a088c61f000d043e30d8006821b186400340fd8ba2000a07dc0070b9e001207cc0070b9a001207bc0070b96001207ac0070b8e0012079c0070b8a0012077c0030b860002076c0030b7e0002075c0030b7a0002073c0030b760002072c0030b720002071c0090b6e002a06fc589001103762c3800881b3160400440d78afe0022069c57b0011034627c8008818f13d400440bd884e002205dc33b000902e619c8004816f0cdc00240b5866a0012059c333000902c61988004815f0cbc00240ad865a0012055c32b000902a61948004812f0bec000407f85f2000203ec2f7000101ee17a800080f30bc4000407785ca002203ac1b9000901ce0db800480df06d4002406d83660012035c1b1000901a60d7800480cf06b4002406583560012031c1a7000901860b3800080bf02f4002405d8176001202dc0b90009016605b8004809f02d4002404781660012022c0b10009010e0578004808302b4002403f8156001201ec07f000100ee03d8000806f01e4000403580ee0002019c073000100c60378004805f01b4002402d80d60012015c069000900a60338004804f01940024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x35ba0d7cd11035d06f668781bc837334340dc43559a1206da0f6c49b03da0d5468383951a2d0d561aa8d24893733c424cccdd092f331c24accb109273284247cc8b03cb31dc0eec1c918c50756603819e83930d2c0e481e503ba30a460281d48393072462a434b97de07d65e28bda80af2d6402b41d196ae015a0d8c1f50362074477441b183623bc20fac1f506960744773434b83623bba150c2a11d520d2c75042a185423aca1a4c3491d4e0d2c74f434985423ac20f9c1f31d4a0d2c74e41f385423aba0f8c1f1069a38e20f8c2811c8d07be0f7834d1c6d07be1408e4483d307a41a68e3283d30a0472041e783ce07a40d98d5a83d30d4c6b441e7869e35da0f0c1e103ce06cc6ac41e786a6359a0f0c34f1ae9077e0ef81e10366355a0f0c3531ac9077e1a78d7283af075c0ef81b31aa9077e1a98d6283af0d3c6b841af835e075c1ca8d1e83af0d5469641bd83e606f41ca8d1c837b0d5469541b983e206e41ca8d1a83730d5469441b783de06dc1ca8d18836f0d5469341a7834e07a40d68c2d03c1069e0e48c58833f067c0f381df03ae30aa0cfc1c918ad015e0de8349034e06e40cf81b700ad107e20f8a5885bb151c2ad855705b90ca60b880a1065112360b886350c5102060b8808701010a960b880c1014202020b9c17305490cb61968a6085f3295c0c582f885d72944175448b9422297450a8a17043e295a20bc1a51005002600484170b2616ca244ca510d262b641034287850e04d205fc175017d121e29a8a60890b14dc5304483892e2972240c78f14ad11d63c88a5688d71e3452b44658e5e294a1d8c3b114b5114e000881488a3266452e4449800a2142221c99714b906060c085aa820f041c52844398d222942218c69314a110be4608a5a85ff000417f417982f225621d7c3af14b50ece1d98a5a876b0ed452d43b98772296a1dbc3b714b510b60b8808082030404528410b82162942081c10314a104160828a5082130424528442b893a2972214c49b14b9109e24c8a5c837705dc0dd442582f613f2104c20914a901c6001807085df05cc36e428f851e295a148c29114ad001e00382ee85270a4c52b435d86ba2962211c4e114bd10863958a52881b1c9452944098e5a294a203c72714a50d8e1b18a5886b70d6c52c43ef93be29821f4c9e914c10f764f28a6087ab278453043cf8a5e29820ecc1710c5106fe25584b114d500e601c85f514a506b60ec81bf1816300c60083cf037e302c0c48c011806303435f8bed17e22f740d68bc2879f050c52841bf837e0f3c1ea81bf178606b45ef8bc5037a0d240d381b9033e015c0db8b5715022d621eac1bf17b22f745e181ac879f2f5c5ee8bc303590b2e6f982cb1be90f363f282e687930cfc1a28166878b29845098757066d033e06780cd02cd0eee39e820a875729540e5426994a217bc13443a9923a2c14491405780ae2daa129c2531d8d0e9e1298ec4837f06fc5fb41a7834e2e5a1a4c349174d0e961318aa304cd0e8e66c87a119b50e7e6f988eb1be90e760d2894d0d6604ba1ccc93505c2247c42a8168872f0c141a0891e872b34540d28d128727339c6748cd919b6333455a8cc487171e2c52b437f942e284452e831909390de63ee87ca86c3065c24d435f841a14e21acca5705260a2c24d804306490d5e47388e314d90b764f2887f14b509c652b82970525074e2f38860834b0b7452a41a384e229820cdc18705e106561e288eb14b506461b08a5882df05bc2ef40fd9b420dd46d1400b832a0d5c0c8819b035630cc0d1800b178603f45e581d303122f82005c1d3031206945f28bfb001630521abc1c918b906566388c6f06ae317c0ca8c6086af06ac61781e303d6076e0e48c5a8357076c1ab81bf17f606ac0d28be686af30440df8bf517da303c6018a9b180106fe0d58be3178606b60c98bc68357064c07e8bcc832706fc1ab8359035606b402b819286b3069c5cc435786922ea202bca5914aa2da402b8b6686ab34840038d2286a735740028d5e869f35ac1828d6c869b38bc4a68e2c86973a641768e9a84a7094c76185491d81094e1298a6083a33b8c0c08ee483633bac0048eec834b03f45e881b1069206945d640fd83a20d2c0d380fc86970d245d541a79726069c5288095172907260e4871318a507265298c530392297a0d9ca591aa2353c0d9831d14b90246048808d14b624c4528428b8516295a159ccd90566336a1a4cba301462e921a3c9350bde214c430433b927a24ec53643399cfa12f473f433794c2277c58589e6852b0a5452b4335807e010c13043338a662982198c72914a50cbe35c816c847308e411d8166865b27e44ad89e886571fa415f8a52865308ec040432789d610f423b4325894a129c0b5432188a2113c0b3431f90de21e40b6431594b62094497888513f20bf2182ca5f068e296217ec8bb14b50bee2a2843b0a710be614c829285ef0a6c0b542f585861f2a179ce7d134a39fa178c261150e0992176c4ed14bd0bae318869085d31cec39b8a6c85cf1c3c3af87ca85cb1d543a982e390a605a2170c89d05c104a609482e190a6247a129cec11d86094c4ff8a5a85b31fe43ab87ce859b1f943e542cb91e623bc0b642c78aae0ec2162c35f14b10aee6468ca2856f336414f8cda856b237c56e88d8855f152c2a6812b9186296a08dc1130236)) (q (ReplayFast.packedGroup 6 0x15c2478cf883c314dc0f044d18a6e13420d6c1d10359069e0e881a68393015c0e881c8835707440d5437d83a2015c1be41b780ae14dc0e881b68367015c0e88537036636f21a9c05703a20d4a2e9c05703a2123c67941e583a2015c0f241dd83a2015c0ee41d583a2015c0ea418983a2015c0c4437b83a2015c1bd8cce897b002c25e434d9d460d32129cea304a512ce75184b286933a8c1a444ef8a8613ba2e8c54309d9173e20081ee83e3100470d81f08b9b150c72945cb8a863952184c8270612296a2e4c16b064a0c1c23c45c7856e339a2e2ca5308ca2bb419845c394be07322e0ccd90562336a2dfca5b0126155c1d745bd94c21d5c50a83ee8b771d5c52b45b98c9e23622dbcc030d7e300216cc75705b21fe457887c88b6b015c0e88c7503c90bf6049809505f916ce42a85b1925e247a082ca51020a2a1c084416f8bf617840b74267811a0a6c13345698aae15a22d7cd8d1b6216b66ca8d791b0116ae2a184011cb236346c18d951b62370c6eb8deb1c0238540f78e551cc6169472f8e53050238446fe8de71ba637042d4cdad1af2126a2d2cea31cee15fc27c84b30692168e0bf84b104ee169225cc7e501262942005c1d1097216a4639857d0b46002a2d4c1ad001515f610e8c5e8a87297c72484411c9507466128187184d015e02b857d14a217cc0e845378a6e150c52d44019c3e387420085a7928629422d2cee10361168e0d381aa8b430c7c11b459f9b1a36521ffc3fd07fe29aa0a1cc03028630022cec3f707e505260a5814911ad166e50a8a2109091666181859786320bfa2c5c14b029223622c4c53b0a7105760ae88688b0f0dac0b545858ace14e2041c09d0105160e2728a6a8b0339dc27c81db0aff3a1474382591cd639c22b4c0930ad10896643822b1911067e66c87a919b5064e63a81ec8313064c0c4819e820700e42f7810282b308940ac80068afb074401c80568af736046ca4579990e1cd46444027820e009c081421d990e0874644457784160ad410d88310c9a05b22b9ce5f1ce10c2e52d882714920c2a153c08d054e0e922b8ccaf196d15a60c2825e8ab3151c29c455399b21eac66d438b830a11f2091c47502460e2a2a8c31b11a90d0e1a1833d02cd153e04f80be8a5b17b44dd852c8a9b0124104454994ba39b412c84f31cea3a140ed45439a7a0c2469f4541942215b452e44019c3a100470f45379a7a209c69f4531894614c2177c6df05dd0576569886682af300c600815702ba05aa29ac71314a514ce6f58e008107020c216431b86360bfa0f5ce631cea3a120cac19502d5076e1a6834902fe12c40ed827703d514c62508a6a8a5f32dc666452d90c62bfc432452b8c660762294c09b02690436430810d10d1149e2a583ce8a4b17bc4da88608a3b194c0ec40cb94a224fc2f78a510c7a1fbc21c40c98192032c0b3428f851e2a94148451b8f922bc43e7451986561f3a0e2c1c502cd145e388870f02d114562f3816e82e71c3c0b9421394a218e435b82128a2325744af8168805b206c2294029805200b4084450d9342268c0b645098382294c38982cc81330264528450785a20b5c53545038fee1f643e644ff8ff2295a226c30305fd112e226844b02cd13f604983b089f7151429c449d893a2972200c4011282296a278c96112c605a225bca5b125e0bf2085ca5102162a2408241e99c9e388c0f444af9bf23832256cdcf1bd112ae6e78de2893f369c6de449b9afa36421aacd7d1b2d0d3e1aa834e8933337c679449799be33e224accb31991124e6598cce83cb079465141c9839231fa1cacc6518fd0d4e0e48c7883db319463c41d7836e12bc6fd41b7836e12b46f241b7836e12ac6e841b78366127c6df41b383660e546d441b383660d4c6c941b3836606dc0eb81ed1a8906ce0d98d7e836f124c0db849b1a15124e247849919e9123e1be849719c10df61bd849519950dee1bd849319690dee0f2848f194907960ee81e5191d07760e481dd18f506a60b8801103fa06a20e4c1d50392319a1bcc1c1039e0de4529434b938226fa16fca3f11ed0b3e16f82ce864713c41be43118ae60c42186c5a106f50a862d0832283eb167c1864193832612da0cfc19317e2067c1a58c0883ab064c0ea81f517e5094e150825289670a84259434d869a12ca27cce7b1d1513de73c8e8a89eb39ec74444f39cf23a22277ce571cd113b672b8e6689cf38640f844e39bde381a270cdf11c09137e6f78e0489bb37146ee44db9b8e376a26ccd9d1b65135e6cf8db489a3079c6c441af99fe06ba266cd01035d132e66b8cea8993335467544bf99ae33b225eccab197d002e0058c9a8973002c64c44b797e207520c9c4b703262f2225bcbc517bd06c676d81b083d73b640d841e39db63b7a0edced91dbd06ae0d58c82835b06ac640400b8356002c64241a7834e31a20d5c4b703b607ac0f181ad035630c225bc1a718d912d60d38c6a83633b740d8417f9d9e05fa129cebf04a512ce75e8252874f3aec1d344b19d720e9a150ce9705410d3674a82a086933a441a441f39d1e07ca0f8ce2b03e107be71481ee8503389c140834d1c690a061408e42895f3784256cdcd095736ec24fcda5072b363c1a9c1b31af5079e6a581e683c335240f041df9a8e077a1a7cd4303ad06ce0f6834f06a635040d98d5286a70d4c6b0434f869e) (ReplayFast.packedGroup 6 0x368418f8da28cc3296432fc05506b5197668282bf1a0506ae0d58c7518f912a673e84a91cfd01de12f807704c1196e04982bd04be1966557825c87e70fcc1fc83f514d5087e52e8567043d149e53081fd0a4d194622284228353030c0d4464b94b2015420c835a817f18c40ec404791aa2c1c46b4043808e016402180be8c930e7c6fe4645886629722eac20b02da20c446f44cb8de611421dcc891129624721dbca5b076e2a341dc44bf899612fc66c8cdb19a2331455a8cc28ba324bc4428928822b10c408a84388b97368443b8da286b30d6452e44ef8baa13ba0f8c1f109dd077e0f885d0837306e40ef41ad835a32520d5c1ab192d13be2e584ee83cf172c73241e183c214dc0f38d8a8b9f07846c345cd83c23612140c2810b9915b670b85ce858728842b68a56857f0afc52982c30fe6294230ec0130c390a461068290867b0cf41c0859889fb296c2ab84fc8a93159c2a446338e9618cc0ec436194ba159c1b041a9801a06a2314c33f0c51190e449851c8bf322742fc44a9898e12a2320c095149619021cac4b5072918fe49889228267027c099463b94220fa231bc9fd07b918d650a83dc8c5b1d341ea432186420bfa315ca1114b918a622385968c4338542e7461f9102194c10d461d8896165a30cc41907e507de49881f68a9f04cc5418134823f17542e84023823e008c0c28a528a030bcc52e43bb895e1694535426584ca0e7c52d4291912a07f452d894b1262248a09bc133150a04da021c03f0086098a147cdfd04af1734708828084a31f943124091803e005c52b82f7013e0a3a02dc92f072d0106643822d1911008e08f850b0a02147c02d825700461c4c02086270a9e295a011c04500ba047c02d825104ae2afc44a80231246107c52c891f0a16140428f829107761c44429809087772954080c28f14ad016e280851f00b2147c2808047157e22540118923083e296408f850b02020954046803f14a2016c52b828f14a904060238923083e296448f82630a9e010c0808a5680b3016402f826282032154429809080b71f94310861f0ea617d2023c04700b6098a048c32b0a36069430e402380461c4a012cc87191215e41dd4023812224dc28f850b0a020a4402080250a3e1404285809100820a4408f817d0202153c52b862704c6010c0114101957e22541d44025926a0404313854f14ad008e20f894b125e296c0fe8025004604d22a7c01f002e0bdc04f80be86571d543a981688523017c02282908083016c020829184c60cac1484335803e007400b82f70a9d09966f983cb1be9056e60181471801047e28f850102b60994314811f157e294c52b8a590c32189c1958335112a18ac316833514aa297c1c38895075224d420f894b14a204d406181ca8c5b247c491841f0c42214c28b462b912a186452d862d0c560ea2316c92f123d056e023815a8c57189c1958335083e1884429851684cb047c52985010a3e0cd400f80170a160bdc13282f114a21fcc14887128c53295402a8a588c4f0cac312c7cd15f21f2a2d2cda106e6368a257cda31b420dbc52c437386e629620f4c4af03d1146673085a4823f2afc08f88950751047e28f8501066a142c55f841f161a1894023804f04ca296415f811f0c42295c1478a54823f013c13282bf066a0a4452c808d14a20cd42fa811f14aa0154023804f073a146413246258a3e140412f82bd04c2016c14d8a57057e294420f8335157e296430f87530eaa17d2311c8591b4518863aa861e85231f343e581a515f20a422fac5f505c72154171461f8f9e069430ec7f914aa0154097415b80b609820aac53102aa056c192461b816e05aa30cc25f009e099230bca5719860e8c30acccd19c513b65288bd909d9184e1a481eb8b9607aa2a7c13b0a9d0bde14c82f68c230e0c2a585388c1f223c44981688bf7224c32a81d8837f04fc0a081bf0275160e2748582872733a41c98cc3199916c649788850b660b840b444759122252c1d4432d94220cb219cc41f11220ea218ec8850b61067e0cf855302d90aae52889350bde10c2125ce7d1cfe0ce41554123863a092a08cc12308ea046446c459f842a167a061c0c10186059a254c4a9098a29740b589ab0bf518362e58e628c170b8448f8855049d0c560498314896f024c04a84b68c1304b4549812e8c0f1d5c50a89ea8c0b296c1dc8a890765180e058836d02d50b3628b82cc8bfb03ac07285fc8c03015413c458180960a1a04cc0b30b01025604a80988bff012c0b545fd8fba145c3e545fb800605b2229c83308a517e64b0802c8bef0af412f45f5926a247a016c853005917ce1b88a6a8be30b0c12f45e580d604ea2f0c1a505aa16ec28d45df839629522eec937125e0ec22edc169042a20cc42984528bb329442f782448baf256c2cfca1113d5160605680bb08fe256c215414b82620104096410d90d204340a5816c8a9329842a0889107b90cbe35b832e80d7097c03582628a8704fc0a08a6a84ff29842a2827e849b2984509824c863b0c7452c44ed82860752273c54b07610f4649b841f07a2249a200cea30b0107be75184010a86366c26b828509be139c27685491cc639540f78e151c0237ac6eb8dc30b3e36c20edcea303b5175620084e683d3150c20081e883e73a8c0f9428188020a0225ac1d109690d3e29b834e83bf14dc0ef448f83a2))) (q (q (ReplayFast.packedGroup 6 0x15565288bd90cf50eee6d784dc82eb175c0ba86628363175c15383ba830315540c0417f82fe06c2270c4e10d01184611e86108c33031430c46db8b9e3662152cdff0ad9091e36d866282d3091c152402d8a2200b40b4470982ee0c7a217c639085d1c1e18f885e8e0b360c6bc86868e07156c4fc83ce83b710b40ed4701831207b2368cdaf0d351a9e6ef84aa8d2f152c04982628d1f157435346318c6217d219dccaf196e124c3684179867605e2343c3550d46363424d42779ce209da1a7ccaf06fa1a0434a834e840b295c16a820489c3336466d82b30d1d133612c8e590dfe13342708686899b096475b834d02fe06c425883491d0a39d430686211c02377c6f541db83fa076a0d4c011002606a20f0c4cd03c106be0d781e089a3133426841e3835e13420bfc17f03c5137634b84dc8dff1a5c6ec469b8d2e375a0d6c1ad0d3506ae0d5869a837b33f40de469999261a62370c6e114c117a62f48a508ca3296420f8055058918763288a5e886f003c30e433988320ce2164c2bf05910cf621b833c8dfb072c52a46f58ea6257c37a817287470e8c30b407580be01d2357c5430d5e29aa2c0c13d0b011bee05081668df3090c043825e8def021c15246eb810e17c232ec65d1cfd1ba6025814d02611b962a383ce8cdb0c4c17f45d3827604c2194c0a10259026e0458328810b026c042434f8ba60d3a262c4c51cf9168e4d38e7e83b7377c0ed447b828e11ea247ce011baa18846f381f11bfa13cc12b86d505e6123c7428eb70b450e8e1d1866c8dbf377c6f345198c4237f40f8825703ce1462286c20b0a1a1b7c0b6448f849e11920dcc48f03711b862a281fd090910be474842e8c9b0aec24940f781ee193213bce81069209da36fc83110461122351cdad0d450e9e0d287d087470e8c671427784a607cc0bf83a703c609dc0d846dd8a8604c236dc1770bad0e8e1d18cc4893312641a746d985aa04b236bc7f90f911b560f38e7489331b0424c46d39b2a1b22368c617056e338a367c5230a0a097a138ca5705a209c2366ccfb0379186e018861a8d97324434c46c99b561a8a363c2410486059a362c41f07ca24920edcdc903b513162628e7e8d870aec65c46c1857612522e5cda11b46172c4398a6c8d6f0e9c13b46b59b063652359cde70b5336ac3518dd286d736841b58da2833f16a43514005855a00140cf46179972185a349c60d1d6e1aca30bccc30c2e3334349442d99ee06e2042c08508591ace73a8e850b470d242d144c5898a131c0b546af85a604c2356c54305191aae2a181368c67194c31946a99af206ca0c0c3f903011a9e29f84868d4b126c24f464d81e6082c32682888c5b29844fe862c8d1304ec14345e98bd21ae424442b590620ad22dcc8e90b7102fe3aa8655017d1a1e08f84f288cb21fc23245a99b1a360c6ca85a8852b0a5c14a42ad99b20ab466d41bb82ea05b20c7c18f037516262af85888cbb269c4d48a6c896312c413b453b94c214ec2af84868c7f21ec4a5863e8c03156c4fc847683b7180434481da8a331a2428c40578c021a1c5e1805688031a2420041ef8c021a240f745ab8d1218042d545b58d0e2f0c2da449f8c02127a247cbc30d0e123a26ec60109b90a16300828483932f0c0e4437d97861a1c1be41b78c021a1c5e1865d036d0d4e5e183528ba72f0c34385d283cb2f0c34381e483bb2f0c0ee41899786062215dc68705750dee3438bc306f512f634384bc80171a1c0058cab198105fe344817e84ef1a2413b46a38c02370234dc68719511a663438ca68d2f18046e1448594c2121455983ce88f7027c09740d988ee036423d41b38d0e18045e18d8d0365168e34484b30b451a5615b8cc28d27339465784948d1f0aa45354497892e06e2338c17d0ce101d605d807502d5017602e802f0c3504ae412812a8d17298444286368d131a2452e8ec9143a3b2a344cec905863b2a300cdb7112a36e220dccd30725104e192814b0826106c29842b18c022962156c2b1055a05aa343cc9d047e327a2e3ca57198a33442e3423f8eb208fc52b468594c216541c1827e88ff11fc551847a8d07053409741d19bfa07420e3c60d1ce907160e381c48d0312641a7467f926a2154490467d995e0adc65b86148cf72f0c5f6814303b919e646c8b0d11ad19de46c80a3025913b617b829483ab2f0c0ea84ec8cdb32e4666866c8cb717346cc46138c42184a1c5c4eb071516de0c2865a8a6f1d243a581688503060c13041d583aa06242db8bec8257296c497812a841b072c0e6820c845f05ac183822e83af06e46718cf683a3095c72f40578cba0a040e8853700ae075c70941b98cba06e21a7c65d069d06f632e81bc899b197426641af8cba06ba0d9c65d0365136e49a892885cb215417244398bde294a0f5ca51127e17bc21c41db9b02366c33a84d71b86136c6eb84df1bd6047c70084f30c4207ac0ed46759b3616ba339ca6111220fba23ec183094e11f22b8cce707260e8c2b846718aae097a220c44114bd19be643873d191119b615b8ce2895339f473f89ad0951175e6d08da301fa161a232c9f90bad025e04b8a54881311945698408828b051446f466b800a05b2327c20b0baa193c10d466980da11fa19ac08d0669025e00a800f041a01fc04b8a5900aa0ce41ad4667853a0a5c535466594b20d8c54281908cc7) (ReplayFast.packedGroup 6 0x21ec02d40338cae015401981110b2a01ec49881fb01220d6c0918079028a21ec49889231292247c3f28547087617bc42980bf14ae08f40e580c305560bac2fa82cd0a2e047409087cd024e04d4119839b007a04da0a2c87b1262247c42980bf14ae0b5409680a105d104de1c7870d061504d652b820f0ace1144221815f082e26f41a5880482071f742f8407b94a204442ca887b0b1a151c21d865700aa0c244978091026e01ec1cd850b0a3e0c2c18781f506220a84186839108160e3c060808700761ca4081892f03f5040e1ad8279026a048c0da8141027a04ec2028177031a286c2dc831f06ee1394389847d136a189c081413788761c4c01985470cae04442ca887b026e0514119820f00aa0d6c03c80911b1a33bc5f68189096a06ac0058bd914a2050c0e48727197a12fc6bc81e3125e16441cf81cd0382072c0b38c5f010e1bdc2da8a571986185c65c8cd1085a0e4c6c086cd1b2a17346cc867509ae13740c8805506b601e40e581cd02ce1bdc52b80871d1a030c21d8547046609e42ca8e090b1a1644184855d09220dbc7368da30d92133423989b50a7e0b941bc862704bd06460da827d0aea15bc06b819105ca0de431383a4832324bc43d891e828b01541ad80790482090c0b381cc826f24bc0fd4111887607042a38033061221ec49781370fca17bc0c8807b073610bc30184230e26090c17681250662121c42f8111041e0c7c105816d0ca205120c8c5ef0fca24bc43d843b0382151c02a803306120f3c121842305da180c42f871300f20c0c0928543032104de43d8d790cae2fb40c4843b0382317c0c9839f0a8e01540198a5117b2050c2da81ef00f60e6c09b807b071904de048830b061e07d41508391071e00340088243007a00ec24382d31c1233bc5f68189096a06ac65e8cb919a60e4c36685cd001612fc0f1843b1d6e107420a8e8d084613a422d84e508de39f472c81370a761a3c30b8e6b03b50b4e1ad8609026a06d416d82d3028215742c1861c83df35e432b8a5119de2fb40c484b5035610ec0e08c5f032632f45ec81430b6a32e466983930d9a173400584bf03c6151c02a80331d6e068c24283cf041e295c6618617048610b46c086750e561cbc43d8d8d1b2a38241cf8ddf1b36135c26e84df125e070402a841f083a10544928e8d0c06108c389807906060bb4274846f0322372472c869b023e07bc6f58e010c4218342008e5f04ae37f46f38dd30d9213846d18623092a21e4657872d0c9d1cbe1ad80790c05150e217831e826f150c53582d3026d1cb63ee81248e57015420c860300f20d6a164c0770592097a371c6e3080d1a3e222868e8e53295c080828d027a0bda1c6c38d0c051c9e0c983738afa1b2a1b7c05506e60dbc35742e985d2072a362ce8d069102fe43d80bf05ca0b3229fc58d158e164402a86c510d208dc1b9836f0d5e14fc2ae82330482090c0e681668e4b088c10444e19af21b2434385a509c111ae235848115f2295a391c62714ad1c26121808082072944083810302761c2442f471d90f6031402380a3025a069416a8a570e391c862a3843b0fca1c842ca863e8e4312141e78a570ff21c82148c1cd03960a42292c2e30a491c86389823f0fa5010e04680428caf10ec32b471982460d6a32bc94b0e42195c38c8595068200cc10681a3041e011c091864a8e431c642ca803314ae08342a384848e3f194c46a471d8a360b94494471990f61c6238dc24104860f2238cc94b07511c5e18f8715841617b442f470d83ea0e42378ca570ace065c14546dd8fba14dc3e544ff847e08f427f851a8c2b32dc30a842c83270e540c98698806710ec01946898426174a019c0330e25018603080c28a9f084c3444267827605ac2a78003014604644728678842702a40588364806700cc13382130bc2221402d8055125e182c19c84230f96072c284837901220d6c15f8a5100f2180c0618243010e04c409d846900d506360c68a5c87e702a4058835c831b0634253842885f30a641f942ef8de20bba048c0a901621992019c2670bc202443ab86270f961f943ee803314a1024610985e1110a148c2878a5701220be42ef870d110a016c02a888507520ce4328835b016201e436e816a8067221402d85230a0a015419c82b106b6182405880790bbe0ba406180330bcb179409842e985d20d6a386ca510fca24c430587ca8dbb030c2c046038b86158a2d1ce810b4639f2133c475042710ec106826714a21f942ca83410846070438985090f9a1d5c0d28a570426106402a832900f2192a194c1cd0396059c067832884271fe452b823d14a21f942f482ed0b2a156422d854106c224fc2f7887f04d2084c09286a10ba9158e0e5816687e7060c1784267841a151c21d826714ae1d5c2ca83410846170c0e5871309d2139406286d70832186402a859d07ea192c03c80a90616059c1878243054214e40da855d0ac61aba133c20d0a8e10ec11e8595068215642c48565084613a427286dd0682108c23684e50e26072c386894b01c610442e883f310a62154064824f00f20de417a836305e2099c30146dd85aa106406280550db9180e14c860285d301e40b381cc82f31cec174810f02220d5c0bc470d88461c4c27484e508da199c178874d0fba1f2a385c3dd162a0f5235ccce3037917ae52885eb0d7210c233dc14d02d5)) (q (ReplayFast.packedGroup 6 0x1fec016ca5d143621ec412892f075216cc4a28651005a09d432a84510cf21bcc1c8412b8a8e10ec09588850402221415f87e514a227e44f5820f0a8e10ec1088539012e044437c860708ca119c1b0412b82561f2a100c9f913d6083c3e88211034a14e404b81110402181c23286f114b9084611e860714ad068e096835b007601fc088412b885204ac3ec87e7034624bc0e680550a8e10ec11e86c714ae084403f835b03f5084643d803306de0c3c2cd8a5d0a360ea43fd894504ea132c18641a38876151c1e78423125e1f9452882bf00aa151c23886f9022201fc1ad81fa82571f9452880c508321f643f380550a8e10ec01981cd041a0dbc18781a3090a18642ce8a5d14ae0fec4128a1f02561c744848651042221dc0ae4429885216541c74429885210bc43f89eb071e13fc2a3843b039a072c1af82d90a82295a217c547087613fc1e7887b041a057a214c4290b2a0e3a214c43b09fe1c0c1c7820c8317062c392441d850a137a20bc18704c1102e73584911cd9101611f87ca8803004400a860287ab1bf406143ad8d8e149a13bc6211bce18346fe8e7504ae3a1472f8276871b1fe41c6439b85ee0db433342af8cf2083c1578232872323a438b420594ae08f452e821f0632065c102811083df23a40f742b399b2336c15982ad05520db42f9430d80aa24bc4da882503f61c64158830d063e217c2f6850c871f21ec0af438d8eaa146a1bfc5170dc50dae3f286eb14a103f6364870506d603f41568680861f298418d830e825721ec50188e702550dbe5308437061d0d861b08a56869705c432985510c050cb60d386cb18ea31f20fac2bf03e9086e252845908ba086a188c1230c950c3e36386e4861b286c2dc430b8246192a17ec2d304f10ba645488d8806f07ac2f78639024a00da15ac5890b0500de10582b502d900ce019803706820c14530831c85b729843a689fd0e15010e17b804302d50b5e23d867a85a7049438342d194220cda150c16703950a560038a6a84fb1f943e54037806e1c4a138ca610eae18d2134c2f104c202540f54223844605aa109c1a503690646168829480f7297421482710a6100de03d803709a501f64a58212806f01f4528893f0fca17bc175803314c221fc150803314c201f4528803704d2015443f893f04fa0b540c88328854317d4173427d883e1064491426994a224fc3f285ef05d609a417387cd0d42084e17185d080fb00dc019807d00aa0b54109860903220284088421394c20ce205aca610e9a18da03ec07b1af200dc0198a6110fe0e7c6ef8eb502be33bc4a583d907e2140c16c85d10382331442a885318be02d46c6824f0dba069c72c87cb0f9232bc0d582bf0fca1f9c3ff8c75056e12f465d8bd918fa132466881d50e4e078c673867d0d9a10b42e68d811b3219d46ca84d709ba137c03e8a110e16084c339407d925e21fc1848a5d00fa065c13e8a5d04b201f47368e8d073e377c4f785cb0d921bfc6f58e0103be13cc1a6817f09620d247428e750c1a15b46fe8de71ba6372418183ad004e0bdc1d2823b022109f617e8549004e10a417b846308c20972133c2570d6637f210dc4a30942129c29886670a0e0974046815982b205aa0fac6590be102d60198a6112961744429824f03e902a6530887f065901f605a80a9021901ee01b803314c221fc184807b14a224fc133844100fa086c02a82d5067210cc52e8a110ce60ca43054267826e074c1a3824f0a11086e52885ef127e1f94530887f04d217ac35d86bd0866297450881c1036a1ffc350869d0aee086c09288e7137226c4536407b806e00cc530887f125e099c02a807b088201f43168433087e115422b8a5d01862844339823f05e20a642a784190c1501ee497803314c221fc184813703a6108c22d84e509d209f450882a100aa24bc10a817103f601ea150c6730ebe1d8412782e308a509f60e5805514ba04340cb80790852180c06185610ad6028435641d390aa074a133ca611296174442a8853049e09f422082670ce509f621185c306f21f2c22d846d08d209f44a58a6110fe01e41bf810d066e084c1ee427d8c0608e4375426794221912109c2150c8622a430f41f594c221fc4fc83d507ba13c4245817100f204420f7c5a10e29076e53586670572098a004c56b05ae00220bcc5ed02f21082086ca5d032e109a01bc03314c2295c3ab821300aa07d40c880370182044201bc03314c207bc01b81f5021a015452b8a150eae19cc0ed89670b6205c417441db806e00cc0f7805503ea298452b8a150eae21fc1ee89f90ce6156c2208a5d03b61f22109ca510fca1f2a086c03314c2295c50a887f00aa0d6c09185b90eae0f744fc819113de27d42ad86730882031408682ed136204440b8821314ba259c171851b0ba21fd4108421380aa084c0ed847d04ce04ec29441f58066298420f887f125e106449140378066298452b875703ea00cc5308a57142a1d5c339844103de015443f83dd0ab61a2c01b803314c20ce201bc42300f611b4060808700aa1f240d2812d006e097c31341f594a21f943e5410d80aa0c244978719018a17840968689014605dc33c8047121204320f7ca6114ae1d5c36b41db834a1a24267847c836b1f943e6419180f20d6a0afc94b07510516528863d0bb104de1768422822307342b1407b8c0601e41ad40338066) (ReplayFast.packedGroup 6 0x8fc21d85950a8e0f3a003c025017201cc02a892f047e10ec2a3887b010a001c49781fa800f00b415880070e261892003ca5705aa0be4304813b013e05ac305836d00620dc411983cf0aca157c137858d03b629ac5438006810b1064042407380e60e3a05cc92f0396009411f843b00660afc3ee85470172034c0128073071d034e02a80c51526030c336887b03f6182c48f82b104660f3c17285910b1a295c17c855f05aa010c304836d00620dc4137829481731f742a38025057e24bc11f843b01720094039838e8173015443d81fb010a247c01682e514ae02be17c85810085021602a81cb039a08fc2ca8619079e03c42dd40738a8e08fc21d8595079e1d7c3b0807c804b009452887e50f961c4a036c66908ed0096012837880cf01cc0b3402d84020ac2012c025015e24bc13a402582f210ec0198547005a0214267847708fe01b4746858d0b2202bc5f68189096a06ac6578cbb0382317c0c98cb719a60e4c0a1850917b216d419d81bd19de10b42e7800b097e07840e681cb10f60e7c6ef871301d2382402a8e591b1a0ac41ad8d990172048c26b85af0276137426f811f00ce1f243e580c305ea0ea42d981a50fce1f6421b8165073a297473580a301a635e41cf8ddf19de06240c985b5067610b425a81ab195e32ec65b8cd3072606f42e78d8d1b3216bc00584bf03c2135c26e84df023e03dc63a8679004a239c1ab834f0b96269c382849b1cfe1bfc24f84f31bd63754700827681a702e415980d1073e151c6578a57198a08f41cd8043092a0e9434b803106da1a042468dc9000e29ac2d580d309863adc0bd829280cf0ac405c805500ce06943e4417b83320a8a0bcc41f10f603a41d440f7841e285450d823314ba10dc3634085815e2fb40c484b5035632bc65d81c118be064c65b8cd30726050c2848bd90b6a0cec0de8cef085a173c019843b039621ec389854701d2382402a802d1cb236346cc85af01ee0ac41ad81230156021454980c305ea146c3e583a9073a10dc0d287e70fb23a342118165014629747358d7902f206240c985b5067610b46c0839f1bbe12d40d58caf197632dc6698393037a173c00584bf03c2366426b84dd09be047c2cd867918ea00944738357069e172c343849b093e1bfc6ea8deb1bce38046fe862104ae183472f8e750afe39c427c834904a605fc35b85a303e505e652b823d013e15642c482f902d61594137803106da001c2c14085815e00cc07b82b100aa0d6c0558713005a019c0d287c880e71b1c061808480cf151c21d81310276060c23c807300ce082207bc92f03f503a61bc80af0a8e031420c85950e26015421d8033039a072c106861907ea03c452b859b0c4a189c28d87e70fb206943fd86090262052c051813d01d203dc0518a5710f6090c36380a505fe0c6c05383130b72235433c832302d619441ab8177063e05ec1bb40f780d604ec07b8311008d03de32880ab0c9503c606282d5050e08f430480e901e2074c1af40af871e08341bc85950a8e10ec27f83cf10fe1564107871305ea070401680330f96146c36b85030fce1ffc52b858505f2159409b8a5d129603dc2e8834b10aa0b8c10a859f05de27bc2ea800302f2010c0c3819b08f210441b380af06c5084602a83a702610816162820181560d6a0f4c30b042d074e13782628337151c21d8187033611dc14b82b4805b00b4389412b94a218c42ec402d805a1f743e5402d82561654016803303a614844ad896314ba10dc08881710b61074e095817303a600b43e5843b14a2072c0e68ddf073e33bc6578bd903aa12d40d58cbb17da050c0e48727196e334c1c986cd0382317c2da833b085a173c25e84bf03c2165443d8d8d1b32135c2d784dd09be25bc4b984b7125e3adc74680551c1216342c88547057e146c49185b303f609d40d2865106b6182405582b30246028c0f7831914ba14440ec81e9047a0e94137823283d30e7c2da8ddf14ae330c50d849518ea23643408025115a1c143548dc90dfe375425584ad1bd607a4701851883df1b1c06185e483a704ac2ca838e82570154016897312de151c21d81cd02e6294443d84b70256256c52e842308e21f2c19c85f103de0d6a095c17314a200b43e580330876073443d896f12e612dc497896d0a8e0afc211845f08e2074c2f881f504ba295c095851114360c3432a86f30f5212020f7c3190d8d04ae3638a5d06de0c64289842a805b26d4016843b025505ce3f287ca825722144fc860708ca0812016c7cb025610a43f28a51125e00b40e580550a3607ec0d2821106b500b62ca8d8d19de2fb40c481c118be064c3f28bd914a2050c2da833b085a35e46c08d95104a24bc0e98caf096a06ac65d8cb719a60e4c36685cf1b3216bc25e84bf03c2135c26e839f1bbe137c10082bf1d1a38242c685910a8e10ec119817305e607bc49787d90fce015437a851b03f61fec38c835b092200b20f7ca57198a0adc17c85670abe1bdc24a8e6b0362044407e868100021bfc24d8deb093e123a0b9c2010a8e10ec119820f10f624bc41287e514a20afc0e580550066297410284370222030c0b887090df214fc051846705c605cc0cc86ef084e048c1578047083e07ba13ac1cb00aa146c0fd81a506b608460d1807f018508063ec87e7039a165421d8033047a147c3638a57063610dc52e86f50a36)))) (q (q (q (ReplayFast.packedGroup 6 0x14142ca8ac7060603b43f28a5101d227ac0788a5881db034c18188910a42141428785230b2a2b1c07680e913d6284452e862914b103b652a8a530606000452880ed13d61f3c16680f7076224dc080891e81e3005400983c901e1040618280f114b103de04a81d904aa028c3c1810081e3165c31540ed94a2294c1e687610be903a604983b1126e182a071c30308ed02460488605016e02b433240d986ce199a069c1c114a9034644885da8197296419c865e8183066424040bf830a0c9a02fca59000e2952004c00914c1011665b85c719a615c201fc03f008a0eca027c05f009e0eca05cc0070382294a05aca53038102be192816b05ee063a017c1d5096a31f43658cb906f60e8c01740a987ee1862050c65d1cf9021e05086d88103021c040408d97da050c1a9407f88660c941c5407d87f6169a03dcc87191229541128222808f2944061810b057e011c44883d0808f015410882870b7500f602a85e1067204c201dca61142219ca01bc22b066100ce5ec8a5117da050c1a7402f83aa12d463e86cb03da0aec19d8caf06fa06e434a8496800f001c43d805a805b0c5c1ae40098ace08ca003c00714c20024016844110fe18b2016c00714c20024016887f05b500b652e800714c200243a687dd019600b4003800914c221fc3ee863305ce01f2016c0550bc20ce430480a310fe02d429582c3031a00b406282e70b6100b652e814b026204f409d8025864a0c5c2154009800e2984004802d00aa1784017843314ba00dc528893114c222142d9812b0c1603b4012402f800e0024017803314c100be0038009005a015453085e1005e00de5308a11110a16cc49783390c160d6c304870b004a048c05182e903b100be0038a61001200cc0178a5d000e298401685e100aa0ce41ad860906320284088403394a21f9444282e7025500be0038a6114ae1d5c01685e100aa002444285b306720d6c091803b005a00240038a61063a0ce449782e1110a178401982710ab627e40178037017e294201dca5d078a284c126870b12ce04ac30480a303b222a446c403780aa0d6c18c808501820442017c183094e11e2016c38f00131c4c01b8a510fca001c53080090832178402a803303d617bc49f8639091200bc508830b0076189452b803d005a0ac40548a610bc211fc06884230b1e164c023814f02a20b5c2608a6a808f0fc4098403d94c221fc220843d087e0fa406788a90ced00ee17684eb024a0cc4087816d103e0bf2017c7e508322974219862514ae00bc0e580cf0632198201bc009000e29842f0841900aa00dc05480c50262050401980850076001c53080090bc2106402a8609014600dc0f4887f14220c2c46c88e9018a02141588177063e082c484852c8077060c01d8a57007a10f4194403d8306031405c847f01b2108c25d85930d5d00ee530887f078a09c42208600806f01540038a610bc210640628131027a04fc05c887f006629742198413005e295c3ab8271142a0b744fc847903060212015c2e309b50026003800914c228440038a6100561d7c3b0807c8057001c0048a61066e259c43f870b005601f4530402b8a3a194c45482888013001c530800900561d843af807c805729442844009800e298400487610ebe01f2004c00714c202bc16c8a5d0866065c0e580330a360694004854109160c64064811104760a2c01d87130a120bd401b4009815e001c53082d914ba10cc019807b015e001c53082d914ba10cc16e80470172002401987130a121f2c17a803d0c5201fc08684a5094e086c22e80e307ea07d40aa808d07da04140b5802b009a08da03dc71308460bd4284803d14ba0fac314403d839a29742198197039603240888239006e021c01d81910079011e05c800714c202bc16c8a5d0866065c004841f082203a411f807b05861584069810d02460d4418b8047014606445358583084a08a417b820303f103a60198a5d039603a41ef8629019103a628480af000e298416c871305ea2974219803307c200da069c4a1094a129c29886670a0e0ae41538158817313a42c782c1030102be0038a6105b2295a040c1850bed00be20c805505aa04b4050814b050e29740178319022100be52e810d06ca00bc192403d94ae29740cb800914a20e9401e829d07ea0f4c2c18422807b29741d2802705360bdc1928317084d00de52e8197001207345288629022208e40438081074a09ac1378359004e0fd41fc807a804b298410a82d0800f001c0a28025000e294405c89310fca17bc17580af0556151c01b8055047e10ec38986250f9a069409381f703f621ec0b285f506b6048408e8123026a08cc0d1807f007a044205cc43b0b2a070401b84190e26151c02a800714a21f94012823f006607340e5820d06be0f3c31285e114ae0ca4000866d049e178c24481370662101c0c5818705ae09a4137812e806f001c52880370c7d02be3af85b0806f001c21d859503821c4c2a38a510fca009411f81cd03960a44312835f0e42295c107856713ba29742f48a51026e00da042c131005a04ea039c3750b0d001e0398007041a072c1c78055111224bc012823f057e1f740fd891f0a8e00b41ad82e500fe295c06180ae80e7001c10681cb071e0154389807306b601fc06181a3034a1f32039c92f03f5001e4978025000e1d243a582e310f6247c01280070e9a) (ReplayFast.packedGroup 6 0x26a107c40914a5020620c808082ab08f417c408783820552040c055010d0036009800d0d8e0202106c86510c60c242ee420b895a1922103ca550456081a068ca55032e0b5402a80d0840f295416a854c84070cc40c382ed08ed05766e584ad02b9045652885ef0229080610e8a54801329842a38435047a00220fdc54b03a60044222853883f31a8c6c6849a83ef1a04002c01b0cde00120f9ca5d0632087a0f7c00714a907b652d808b058d06060c0842082b3294c07580e5136a179c0ac41eb8f520a7c52b4139838635e42e6404b827a012c09c41e986d203620f2ca59083206a2055ca5901ba0d0420c8055015609e20ecc0450d99074e1998ac7046503de07b80e880b301646f940ef94ba0c5c25280ee8387135c6c68d98837f07540f641bb98fa1b2a058ccef0d9900ee4ad803a80bb017409d80b1075d06e604a8314835b334467341778cde05da0d4ca59063219820c5c18b14a5068e449871e83370c0433641999be60f046fa416d904205b20caca591b1a175c26c419394c21d7c01d419192422c3448f405980b237d20c7c0490d05042610a8108831717bc2034185820a14d20c0caf1081905f652a81cc82f70b8c4904179870613ea06dc0e505c6036a0bbc579037601ea001c2cb000603a20b9c2150075049e6018127180105a65308545086a0022084ca1102122bdc1f7416584ae05763538dfe82a316541a0815081b71c4428a40d581aa036c1d8415994a6145c2034155800e294a0a8c383015103c62b380f0829f0af42b4414b8f96295438981c314a505063728a60827f0b0c50e8a5c826b0adc2a98a568263151c16e8a60825f004417d412d835a321c0d581a718c2317c5568c88825729444a1840281e303c453041278d7e0b5a091c11114a903b622280ec805f079401740b98172297a07ec0fd14b104863018a5e823b070452f405192ba014202fc7dd00bd04660e08a5e821b100452f410b8316295203ec38900f901c6182807081d303a46f941098c76298200dc01b002e01ea00ec021003a01ea082ca5f1556108a081c56d1bfa37fc1cf8dcb095504064ad863a81ef05dc16540f18a82152458983ee8167145c36e404394b6024c1d883b500d602cc02140bf8aae0c0c05f40ef94ba10ac553842681db00442b3861081d337d4132819481c7070452940dd94b20d043254037843200da069c7cd15ea1f22068caa90411032e2768a56813329844488271162616f2044c32102cd01f6044816880e3048c1ad406f8912081c218809500fa0ec2032c1a505aa16ec3e4406380c6097403780650411016647688f114d9014640d84528023004452a404794b20c641ad402594ba00940b5402f805e10b2008c0d314a6004452d800714b100e601986810b8201ea008c89101a6294c2ca803902e2011c44885950752107c0698a5300a2178401c801300220034290808902d2295c3ab8a5900aa0de40698a5305b2148428284d50e26024431381ee808f29441e683988073034c5298071008e00e44ed80990b2a16442c6850f0a0a14840698891008e00e44ed89d714a6032c2918058813329442844059899e1354088871306060ecc1d880bd00b2110404c4059926e29643e580590f91032e04a80930bb1011e0698a53008e148c28281870dda017c44885210b2a044426a871300d21f2c52880e900f2032a03bc09501261762023c1870a0a2b1c0234071800e296202fc2bf0972097a01cc07114a2024c01c874d14aa0de2028c00714b100e6291850501a6294c028807114a2040c01c8a550a4216342c88ac705e21b3c03b805f01a20c0c088871302d21c8a068c47708f20ec427280dd07fa29aa023c4cf01c6044201cc03901a6294c389403981a6294c4da8a5500e22944282850f0a4616542c68591158e101c01c85e70f961d343b0875f0eae093c1718a570002072c17c80c3077217e40918853000229440688a5d093a06fc084804714b1034640d80ef01a10306115820880e322440698a530b2a0f340388761073101c60698a5302e61c4a030c35100e101460c18a5901a6294c07b8a51012603c407680c1112214842828051076224dc1cb8061012204ea028c05101ee294407880c101a6294c059813b00c32954030803c80a303dc52880f101da030444885210a0a1654302810507521d5c29080930a0a0ed449b8a590c0a22440698a53083e04041cb817d0186019c0288689034a146a082ca590b2a2244290852314ae1bdc2ef83c902ce030c02883a9083e153a080c41f142a1d5c52c83091122034c52985210a0a148c2ef80c302020c141e4815d02d206a403980a30b16041402a8a54820b0fcc1ae816b0276048c0018131034a0462080ca59020202442ff4101883e296434481a50a3503de060859501a6294c1e6889101ee05c42fa40f794aa0442034c3cd02e61d841cc406380c601a410440f1912216540af40ed81a6294c52a800714b1037e0038a588183034c52980c114b2001c52a40c1860603b44ea80d314a6146c5638013002a29641e485210cda03b44ea89cd1122034c52985050a4616542c685910e2605cc5288605018224dc0b98a5107420ff402c87ca818305cc52880930761016652a8055034a0afc3ee806b00b2098c491816b0276037c1ce865101460dc40188a6b03b6082415480c081db22440698a530a42)) (q (ReplayFast.packedGroup 6 0x31e52a80c714be0702063c1b314ae294452987e50bde08f42a38a5514b2015452f80110876072c00385c314b607f4097856506721c4c28481e50ebe27742fa8341084609e41188137018e13a406c8095082e062a0d9ca550366070452f41bd815a0d720d9ca5314a21f9431287128197298472c8a5f1d1a16540658e0903a1039e0d5800a811f39ac52e8e590622023a02cc1c71cbe13dc2bf805881cb039c0728398835f0c2404a88b50765051e101820e826704cc374816a8267051c099419b995e1a94010832305d20ab40cd419f8da20a740108323055a075a0cdc15b036505ee35c82dd037905be12c850082d3296c1c281ec80b30cc402c40d3990e3224020807b044e034a040ca59002a02020acc36103a903d60dd861481b7224444a816881ab08b421240d3877a0f0c53540cf833e1b24340829902e900060008a590171032e72c82528153031413e408f9ba601b61ac8e7d1cfe131c03640018002294c52f81c080db0cec08f8de7068618840e384f706b20c8473f817f135a0b1400183508003000452f874d06f101861df8a6a80b30b2c0bf40018002252c52f80a91c12034c52d87dd1b963964030806d06260ea46778cc5112a224c4478c7502b202cc28b80db047e1d2442a867f02de1f340658d8d061a05a40bd80f517b21fdc34f821b1bbe39ac49980a118060d4c0e480cf035e0abc18881c3050a0cec08f84f303820164746835680db252c52e83a9112a224c4478169047e0562030ca57062600060698a5b14c2297c52c834900fa10ec0548545039a072c175811103fa1b841e480010606133c0cd806d011e297c17587dd0382034c52d8a61069201f40888303087615140e681cb0dc2133c23b8187041e01b452c81fd0792066c09d844d05aa0154115834b047e074c1038283051a182406a806086970bac3e5408f82d6023c2ee86dd10aa06421a4ca570e82297c3ee82eb0f95094e1a5857f06920b14129817e86c315f40dd435f867e16621acc33b1bce047c1a18358839306242be81c886b313cc31086928153296c530838314be16540548a5886af0c84299817f0c260b12129c25306ab13dc1a682591cd50d4614783491cbe15fa180ce5f06950b2e1a4832680b3294c16580590601015e0db8dff00ad079e0f384f4869b183427a434b8c1a39da1a1cded1c050cee6f584e2866f12f4264400b801612fa199c4bd097d0cc675a834c864f3ad425843219d6e0d32179ceb709650b1675b84b085770eb4530426985e6296a0f4c1e9057509561628a5c83e709a40e7c1d504a900be07d802e8393072436540c1809a030202cc2cb0e62016206dc0db016505662fe80b281a7297c06981c081ef1fe428d40d38642294c3ee86ed02b2034c028853714be0de2069ca5314be29640038a5b01a603dc52f81ce81ef294c52b87dd0c49034e0be83ab00fa297422581f302cd032e3ff80d2813b027406540f381e603da18fcbed18ea1c0218ecbd901190b1e0a18bed011a0b1a189c741062505de0bb868086271fe428d40cf849a31f418f83530626033a07dc5790cde0c7207ac94712562482010c021003e0ba2079c0f301ea198a07cc0f901f6198a191c01700320ba2190ca5f14c21d341bc431f86e6075218ec66b00f502a61a080a88533294c62f857905310c6e52f80e2862f07e46e942d798fa0b5a189c2550afa1b0a157c21b055e0c4c10e8c5f04aa0a8a18ac1d500fa2f5a189c6c30545033e66682f48103033c0408166831b372c3684025831a009202cc05905950c4636d829c85cf3604173430f8d86193202cc73300b10a7e65b829e861b1ac45f6430b8682297a173c28b05cd0c06373820e838b294c0e242ff94ae331415b849885fb073452a429d8b5a0a7217dc2b70c290bd615b81d684af32bc170415d82ba095a117c47d045d0bce04984e683eb1f740fa42f1860a107c1f1891c85df0c1449b83d7123d09de6c0827685b70b6c52d420b9b060d520aec20b02b90bae0e78a5485d3175c52c42998e021b02140c299050105de0bb86c085cf0a746c68d9484fb10642c041e58ec209f200aca59002a004c1a181e485cb08fc0d287c883ab075434c8c75037d0b8632681d704ea0b7615b82a685b70fdc27e42d78d9615f40c442d1928e24ac49442c78d8215f413142c5888e0c6424142c385c608420fdc1fd03f50aee06c837105ed0ad6366813881b303641cd42af84d6171a0fdc567047a07ea154c51704a10a9e66186c08547295c66282b7053f333435c418983121a6463a870084030954361820118bd076625e81d8835f002c13584bf0b8e06ba0e4c21b03910a766d8869a852b36c437f42919b6213720e1c5cf03850a2e2e78d9a851317340e142778b9a366a0decce5037909d6672842c825b04b465d41ab835632ea135c1ab1979002e0d5800a84d316d424942638b6a125212ac5b5197107560ea8394849b075425a418983120e52084c10914c105ce0b98a60844b070452f41018202298201dc03b14c1036e07380da84471f741b5409b819a026a0e9c1d314c1068e4a581a2843f183c0af405190a6223c02841d9897e07620d7c6cd035d07660ec81ae8437062425a421994ae331415b81ac842f04b4657800b197612fa0c0c18114a503be52e843301dd085628b811914a5038e00380e2842324d40c8409b870a) (ReplayFast.packedGroup 6 0x1de4da881b068d01b653080e50211008e036802300ee295408e4077828a294a036c02300da2954528821110aa214c5288935023a294c3f785ef00ed01fe29e855f03a501b60118a5114aa01fc3a6806c80ff297c3428a5a80ef02cc037ca510c5e1a42032c4ad02c9016636f8342806f09cc66140238046295452f81c08047297c0118595006e296c2a58a5314a217bc2c6824500b20e1c1c4806480b3007c52989b514a217bc49a81290fca0164528801f14a626d43f2803714b6025418481af076202f4095840f059e0b240c3818b0e25016602c81130f961c4a032ca550221016652987e5126a26d42f7837f0a49014e2e080768047296452f802314a629540038a5514b6016201bca5303de296201aca5514a626d415887130b8a0494169810f02d9007662f8a531af21aa4352801d0af205d2018ccaf18be330c1318a5714a607dc1a7402394be296401a8a510a8e295401884750022294c3f2843b003e26d42f78341000e1c4c52d812503160e0c0bc80ed130625e409f8a5d003e26d452885ef084606d4237806f065e1a74350883102921124477802310bd00d652b803114a6031c528403194a2294c52a854700621f942ec82ab0bc2025401a828114b202ac20c808f026500d65288a570eae01b2018ca5314a2224403487128047250c1db401f94aa007c1128a5914a6001c52f401f94aa00c4029801f14b6295452880228063294c07340238e26298452f81cb039a07ec1288a56803f295401a801f14a2295402980230fca17bc52c804d14be10cc1a082eb00ca0b640da8a57034a065c1048031006e08dc1f2813680cb008c52a806501b900d61128a528047007c23a805314be29540118a5914a20ce402687e50bc20aac37e814d031e00f401a83c9008e0442011c1c114a5007e0678a5b14aa007c03f80e714a2295452c805314c2294c52f80cd013a008c0048a5701ee022c3a980eb043d01fe52a8a5900a6296c067801f14c210d42ab822f05da036403f8a5e81cf070452f40d9813a294452985ef126a04a40458a57001222540af409d94c2297c2ca80cc81170e34154401f94aa089452880cf14a61f94045801f00a6296c52c80d9067a295452f82d914ae065c04e8a530e2502763e58213047e0274091408b94aa089452880cf14a61f940298a5b14b2036419e8a550aae297c2198341045e0b6452b84cf0aae297c219822f05da170c0c281210472062c04581870502172206cc475019f033c52a8a51044a03640d282d501ce295a06cc0d901b9039e5308a530fca1d5c3e740dd94a22954029822514a61f9452c8a5f0832005402a82eb0652189452b40d994a2033c5308a5514be036452982eb112201a206cca5f0381033e52f8a550382294c52a8a5900a6296c06780cd14a21f9406c823f029503662ca8a5904220c1449a85910b1a036452b856701b6065c16a8293124607a432840d984a21c4a066c1cb0b860332067ca510396170c0fd8a570eae1422066c435057607f41af407b995e317c0ea8cb714a607cc0ee807a818f297c17587f9036901ee0eb85c1195e0b840eb8077826a03ea02bc32301e5014e0298a61019a35e402b8a5517ae093465780e70356294452f859519de078c6ef821102be07044a58853112631d452982a902b217bc1228219196e01ea029ca55023a297c0298a5903de294a029c05314aa0472029c0cd14a2015c52e8a5914aa294c52f8a1108ea0f3452d855707b201dc063894b11220fac1f283b102e2068c26d83030542014c03840cd819a08fc52a8a5100d9033652c8a55019a016452d831a819b294402b8a5500da1d7c3b080c792962244015406d94be142202cca6114be09fc1c483870241015e02b8a6100da01642ca8a5e80b3295402c8a530382297a02cc06d14b20c2c52c805714aa016418d8a5a80b329443f28a6114be10ec02c408f819a296452f85d907da0f6c06e8007012a048403c83b080db01b46ef841f00ae2fb452a8bd7049a32bc07381ab14a235e452f81c114a6317c2ec8189196e0114268807b94b2297c0e08a53000e372c3f28e8d126a38246c68cef0d9a04e414282110cfe248c429860f11261c3c16682a90236295c662818b056e333442b81d71b463604369808e80db2944704805714c2295452c805517da36345eb824d195e039c0d58d7914be3a3421d81c114a6317c3f2800703120aac52d8dcb008a134467786cd02720a1410883050562081402c858d0b220acc036815b03e6075c6c08d951bbe023c07e826319860b5423d406d94b2294452f805714aa070452987e5000e372c6bc8bd7049a32bc07381ab17da317c0c4804509a2297467786cd02720a146c6865b196e24d408a8e8d1c1239ac72c824701f61b446ef806d1ba61b246ca8d8105c231d40df40598b86061408684050a4d015e52a80570382297a02bca530e2636346bc81b317ae093465781ab04322fb462f8189196e0a8c32d80e709a20a246628ccd14a21f942f780c714aa295c16a82b714b201547358e5914be3a340e580e3039a296c6e58cef0aae0a140cf80d908320ca40ff843d0606377c0a3833b0156296420c8d8d17da317c0c48cb7199a33bc0eb8d811b2a294452985ef05aa01545eb806f08f631d4085807b05d2033c09386a91ba606dc256834300ae077c152805881b329440f283cd0585))) (q (q (ReplayFast.packedGroup 6 0x78c529808b0d9a0a246c6865b1cb22fb40c4852f033e064c02c811f0c4203920d0c15f071a189c4478516833b04846e58a5b1b1a007c52f80dd0b2204a4160854702aa050406f81291c1201946bc801f19de0af45298c5f01161b3432d81a7195e06ac00581e31cb21364368818d00b2047c31080e482830ba409383c70669022e06f8129195e069c0d58045043206240ea8bed17b2057c447808a8243007c15e8a5f14a6001c52a41099af232bc35281090039037652f843b0282067452d8389070e2954090409581be38242bd829d012a015c06e419d803e297c15e8a53000e295206fc0df14bd05460a8800114a90546657811281bf037c52d815114b1037e52a814501be294a069c0d314a9039672c830106aa0394008418d9bbe0272093c4af0b4a06c454381da821b0b541378608817f296c05f8a5e817b15ec2d48de7051e13bc36a812709ee043405e8010818f1884277810e813b0274063839f0319043e72c8a5d1cda096408741939b96377c059417594ae331417d40b78a5e02da089cc5f14a607540df8112827705d40018266816f33bc0eb4091816e06f202ec3ab14b601f41e4854b0122081444a841f075100b652c813b00ba00b20c7c2d10a0629b20c5ca59067e06a20c2c32b01ed05fe6e58094821f13cc08740cf89e6033a087c10f0021044e2978004819f044c00840cd81b2004600880cf0199041e15f868d020d05f61a08305123d007600e8a588047008c52a415182a2007a03cc079032505ee02281d905690046008817e82f331d452a8001042d04b663a8a55000232bc0964011864e00441624077802201da09bc13714c105de50a8a6081bb004406e41278022049a04ac011012901fe008807e819f004406740cb8022032a0b7c1e514c10026008800882db00440e94165837229820a0c011028101a60348a60807b00f4530415b80221b820acc60b14c1053623a8a60826b0044293410586722982079c5e114c102b61e68a60814f1d8453040a592b6298204bc9f314c1021e008823280f3259c530407781e62982008c01114bd016e0d287f90832031402a85d2807f107c20c89228023007c52a801114b62964043401194aa072c0088a5314aa0702008ca5914aa024c0088a57026a152c3ab8055000e03dc01f8345067e07f4061805b11220bc202dc05b027600f201fca59007e0ce202dc3f3076602dc056835c807f295452c801114ae04d402a854b0126054444880070eae03dc02d8013012e17841d486090ca206a41ad8079076600fc30d80a5014e06840ce820880b7295452c801114ae04d402a820502761d5c07b80c3007900460088a59028a294c0038a548023004452c801f02a2296a008ca59003e11d402d8a5b00fa295402a82d51122041409480930a9608f4008833906b618241758111089e025c03c85390bba09bc30580770d2d041602d8a5b075601f41e4405b94aa004443f805b000e294c21d8104825304a400f40f1847a2984448823f0076297407881970476296412a81228293093c53041478af603e20a2c1c114a904060808a60806b2fb40a180348273224453041019122040207cccaf0b5203e407d413394ae0adc6628caf043606ac10c8132826f295409ac001026a297a000c001003d04d600f8055012604dc2a5813514a6070209bc0930eae285409b855b11220f7209bc0550eae02d42f08062826b1d5c2f0806380c61c4c03b413383120a7a097ca5b06060b6a029ccaf0d72014c0bd40bf94a602fc0e2400d8a8e003208ac229022903ce21d8140812b1b442d4809481cb036407980e48253000452a4095812a0164094408f8d6a023a095cd8d0621023e6bc808e81bb14cc31081c701b20b140bf80dd09e6047c2d68094824f0b9c2bd85330b5218846f3828f03e21b540f381268253047c31084f3038e049e06780d9058a05fa07dcd7901f901fe03f8a6081eb317c0d38a530a6603b46f98df504ca15ec47980fb01e9046e3688d8d0cb50456110816a81f3008407c810902ed042e06c80e5021a15ca002c1d7000a042a089c621021f071c06c410d82de3962085c30f05ea0a9c13a410980420c8c15641039bbe0202076c53300b20e7c0764081810201646f3810281fb082c18b40f384b239ac2b940ed9b9616a205ec57301c902566ef80bc805f093401a826b0016025426886cd051210740598df31bea099417388f3005d03ae126815914a9039e52a821b05ad039674386c481bb3a1417940d99d0a1b12068cd830515033e7468320819b3a3419840c787760cea05ec291067502ce142833a813b0eec26f4095839e106a047c1f9052902063648dd480ef0afc3e54023804600d4100406f806a31d41a9820114aa19342be81f280db29844f68a0b07d100d60e48a548047095c10e807a803f2954528801f047e297c284401f94be008c5308a51126a295403b8035003e294449a8023006a020403b401f803e1f7c448806d038210e4037408194c22244305803a806b296452a8a510046298401a874d0a1100d652a81c1003e0d04528802314c224d452987e50556045419c8a530fca17bc49a803480ef2954528802314c201dc3a6850880ef007c011809914b2295c52e80d1003e2944529807714ba295452b802314c205f444883ab05d6023c0408068811f294452a88911296136c42a824f0a11) (ReplayFast.packedGroup 6 0xc12882ea8007010c52985ef0fca05e46bc8cef03c6015c62f81a7007e297c21d8dcb14b6037c0948547025a31d452a8caf1c12295c6628219056e08f40e5815b03f60be436681fd1bbe16342c88e6b051201fc0938d8d0cb6063436880f50c4207c4005800302ea06ec18a8c87191201040b382270606022a001c0df007e297c6ef804314a6000c4da8d791b9638242bd813b024a0baa002c1791af233bc0f1803f14b6037c094809300ae010c62f8a5314be10ec6e58547025a31d452a8caf1c122f6407581bf008a1b34144806700ca015c01f8a5b14be29540e581fd05d62f6402f8cef01be04a4657812d18ea03ac02286cd1af2024c0218c5f14a610ec6e585471c12001411f823d0d8e0b9407b8cc3060610dc336806317da0b1c0a88ddf1cd6055c01c802f05ce00c402c8d8d0c4207c4084800e800b019402b803f14b6297c52a81cb03fa037c09482eb0c4e18940bc8d7919de078c657812d18ea2f6407580450d9a0a240218c5f037e024c529843b1b96151c0018e09026a17c434b806b010e16342c88473000a01842ee8605009e0074173819101a6214c42a8d8d030a051c5f6803300b2066c31081f102ba002c736840b00ba0222033ca57198a05d415b823d0396056c0fd82f9003a0b9c0fe8ddf0b1a1644735807f024e01f40b3830304d20ff40ed80411b1a0bfc2bd80fb0d4a03d4040815d006d019601f8a5f14aa072c02b843b14b61c6c26a813480bf015452a405d81be090c0b8804314a6151c52a80030dea01441718215032218942ee84730445015e52f8a550399010e52a811c807f295452f803f14a6070201fca5f14aa001c52c403783e2002a01accaf14ae331415b80b680430c74528401394a606042e2818700bd003e0ae800a801b03b402b853280171b5427b810b002100260cf80b2800704a40018a53003e003405f8a5501722962001ca5f0006296c52c800714a9000e52c800314be001c52a4005806e3312001cdcb003e037c0948e59195e382402187e515e22f6412681ab001633bc6bc81e3000608fc11e8a5719861b5c5f6803514aa31d40a18045016214bc163808d051209d4173801d023e363408e814700b2188406f81291c123634072805d02b9000e06f81290a8e297c01f8cef00861f945ec824d195e06ac005801f1af2078c0a78c5f03aa011436682891b96001404983a502da0184173819304ee01ac3388e591c120024009800f06061774027819105d2377c182808914b2363420583190af6025452e80ed1cfa39fc31089ad000602f2004c0df0252151c52f803f19de010c3f28bd9049a32bc0d5800b003e35e40f1814f18be075402286cd051205b409f8077000a024c03583a51b96396470482e70326047c01080590c42043c6ef8de7019637cc6fa8265000623cc0f584a9069a004406c81c71cd6002452b86f308d6231c46683a880c3317c0ea8cef025232bc0ba8273198631d4089402194be04a401f801f000a024c2a3806b0ce235e46e5802100c2372c6bc83230b5236342bd406182d60bf40334021804216a46c6857a807f04a452f801f0126001401f851f0ce207f417e403f80c200fc52a406194be10ec00f812901260014338813505f9010e52a8061003e04a404980050a8e0e9452f804314be0192021c16d00861c44387860f01be297c00f815f0752107c52c8055021a295c31282ea808704a4002801f01260e9452f854702da035c03b858d0b22097c0c3814f0f9a083c31281a514ae0a5c14d826d14b207a40218129000a007c04983a514be151c0b680d700ee164412f846304d20ecc1ff80bb011e01d2021c043003e0ff41ff858301a9010e0608042811f0454026820881170ffc134406587120e1c088406194be1014175403f8482170c0fe40319af203f46e5800714b1007600e8dcb0256064a00eca5f000e2962002c01f19de037c0948caf057a317c0d381ab007e092466c823d198606b43668a5714a608fc07b831f17da0624297800518ea050c0308bd90062034400581e10386295452f8e591c1229646c680070d6a023c6e580f90326007402c8065023e18840724061807e08fc52a8a5f0a1100fe52c803e80bb330c0188108807f297c01f862705d500fe02e819d003e33bc06f8129057a317c0d38caf0356002c6bc81e314a6037404586cd0512363432d812114b6297c2c882b90582151c72c8e0914ae331415b815502821a94340803f01be382402e812114b6372c6c68d79003e33bc09482bd14a6317c06e808b0d9a196c52b81410da201643108e5914be069c65781ab0016078c144818d023e377c6f3859105720b040af80db18ea39ac030801b037605d42bd817f0196066412540618252007c2a3815501d2032a01fcbed028601f40c4826314aa05d45ec81cb00aa0b542bd80e1126a0f240428415007e092c06d8e6b02fd01760908dcb14b6363406f801f14be03742c88d7902520af462f81a719de2a1c15c82c10a8e32bc02e862714be0baa02eca5702aa05042d4857b02ea062452a81d518ea2fb402a8bd90376057c07f801b0082017444a825b02d601fc03041418252007c2a381550242296c52f80dd0b220b040a04147995e14bc0028146833b007c06f82bd14a6067452b81a1033a330c09080df1c12372c032801f19de04a415e8c5f034e32bc0d5800b1af2)) (q (ReplayFast.packedGroup 5 0x1b4028806300d2003c019855b000a0b8c2f38013125208340b08073031e09e43ff83e7020e1f32008ca5d032e004400e83e7008e032200ec02700520afc03a8208802300e4008401b802a29640268d8d0646006c00c8017000633140008caf14ae0adc19b8d7914be38240218bed0436377c0d58031043213440ca8cef0d9a196c04e801d0042294c62f8007065a372c0ba811b05d6072c02e80090aaa39ac17f80368043297c0e0401d94b2010200ac13d003d0046033802a801b297c00080b514b2001c6e58d8d0382317c19180031af20074704804317da04cc6ef865b0da200340218bed031200040018caf19de05d2006c57b001a188472c801d1c120c8c6bc8d8d0006000452f81c118be010c5f681330cb600646628caf14ae0adc19b81a7035608642688017032a29646ef809d023e062400a8a5d016a001c6e58e6b01ca071c27b801101b239f473f89ad027600d42bd401d803e297c05a8a59000e296c0018a57039607340ff812f0136059a00ac01d0006295c52f81cb0086073400f80c505aa296400a80410df6012a00ec01f14be072c09e8049001229640204009803e000c52b8a5f050e062c0614003803a01dc28d801f00f601dc01f803100b60ea420f8a5900aa18240518a5f000e296c0018dcb1b1a2514704806b003a017c00080571bbe32bc5f6821b0356050c72c8d7918ea039c0228023003e0004657807b17da086c0d583331af231d4073804509a21fd4018805b0752296403b8a5f000e296c001841f1b9636344a489451c1201ac00e805f0262377c0a18e59126e24d44998bd9004201bc02982890cb600f452e8e6b014233bc0044023923e05f442a80710232021433c8c5f19de058c38086cd02f6196c2848bd900de01e4017819f0af6003406380610bf6008c735818b07a9008e08b8caf043606ac63a80e7008a1b3432d8dcb14b62f64320806f0c8e002416f8e7f0952054c1e588f48013008c0cf80090af6047c00680ce807b007c52d809314b20154016818b0dfa030c01e405b80ee297c03e801f14b202ac003805b0006296a03ec077003a146a03dc077003a03da03cccef00f501de529811c80eb06943e640598082182201bc6a51b9603ec35a805902ba040c01b4003800604da036c003020101ae001817680d3000c0364067800605ba032c00302c900ee001803a80c7000c03c4061800605ca02fc003013101760018068807b000c01e4057800609c2027c00302b1010e001814c8083000c082403f800603ca01cc003015900ce00181488063000c09c401d800608d2007c003014d002e00180a4800b025c001c01f14b2010c5298a5f000a) (ReplayFast.packedGroup 4 0x14aa007c52f800314ae00140048043028a294c52c80070682296c0498557001a0c0c183800b003e000417b81cb01920a04130816b08da115c211811107d6020a006c01f14b60fdc27e816907020442005c23b0245002600f800314ae0b54002800114be072c52c800b14b6024c2ab800d0026007c52c800d0016296c0018a570002155c2db8a530126015452f81cb00620014008816b001e39ac0208009040a0bbc016401394ba03bc0cb8433064a0bdc0b58025084e060c17c85610ad60c6412e80af04f6030c16081150d55004600f800314ae00040c182f903ea08fc0a5400f803e2964006800b14b6015452f8031000a05ac18380ab001e396401d804f126e010404885be801f001452c800d02d6297c6c680ab003e00140748ddf1af2000c5f680010016296c52b85570b6e317c099865b1b96296400682e90da214cc6628caf056e0cdc10d81ab04321344144841d098a382408f84f30c42071c066400d803e01540018a5705aa027c02c400b94b2297c07140058062007c52f81cb05d6006c52c814514a6001c52d83f70682000c52b80a9009a0034032894b0022007c52c800314ae006c054894b001a297c078814514a6001c52d81cd039607fc17583f7136a0d0400a804d00ca006400b800b0076)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008806000080040000400000000004020004010000420080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008806000080040000400000000004020004010000420080080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008806000080040000400000000004020004010000420080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 53, 58, 76, 86, 101, 110, 154, 174, 187, 205, 206, 215, 219, 234, 250] 0x400040008806000080040000400000000004020004010000420080080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
