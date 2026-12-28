import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11b806)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e638c69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c632c61883)) (.fork (leaf 0xea19431825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x109151) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10f1d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xcf597242)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2944682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x11718d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12581a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1111c5)) (.fork (leaf 0x1ca1a432845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2744680d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xde1a433827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb956b236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb155b2b4)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c6584f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x134838))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12689c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631c61883)) (.fork (leaf 0xda1a432863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3182b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xcd593242)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220430841) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45288d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x6604c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd4da2246)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f88e)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234467851)) (.fork (leaf 0x1d21c434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xca18c22825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x122894)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1121cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x121812)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e434859) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61d439833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b924c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x202304588a1)) (.fork (leaf 0xe619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ae354698c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b452825) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de39c678af)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xba56d236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c69897)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda14426845) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca35462845)) (.fork (leaf 0xda1a432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb255d2b8)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0xd219431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xce595242)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6565234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x132834))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x13625449883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x112a23)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10e1ed)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c31827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10613d) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239452865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f63d479873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x122814)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10413f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0x128820))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3384f) (leaf 0x133836))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b45588d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1181c5)) (.fork (leaf 0xea19422825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5a034)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e43a839) (leaf 0x138840))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4581300)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0xe619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4e89b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x10c145) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762bc558a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1a432845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x87)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xda19426845)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdedb624c)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0xd219431845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x109159) (leaf 0xcdd94242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1822844f891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11d88a)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x6704e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb5d64234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd55a3246)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc658523e)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d9)) (.fork (leaf 0xe618c29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2bc558a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e2744d893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1e234467891)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433847) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x85)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1181cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x10416f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12681c)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x103163) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x121892)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xde19c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e42c839) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11f80e)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe05b9370)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d432855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10a169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d452825) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x10e18d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43a83d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc357f2fc)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c434851) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10d197) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023fc78881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xf61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xced96242)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x14227c48821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45288d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0xf61cc3585b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3945686d)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc758723e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12789e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xae63158af30c510ade1d58a3e856b1f9451942b394621b9458286e2856333a41048cea855f08ac51b4299853228f2156c227146d0aae51a874f13f21dfa154c2fb14750a9e1fe81c4854b05043a3867f0ced0a8e34e870e85430e141c08138853f1af4149429d921a243c09b429791ae0a5a14dc343068a04d214cc11f117a0a5e46d813a85271a744878676851f1c645808712851720ac4ac892a851322344488136850f0d0419f8134850b0ff44858a4084ff21dc51d411f947a22e408f88bc84fb28fc13c827b865e0cac09a4279947e070213bc301060e04e2139cef51e0906760ce8d4c84e306746a5426f833a3522136c19d1a8d09ae0ce8d4482b30564630426982b2317a133c15918b909960ac8c5a84c7056462c416d82da314a130c16d18a1097e0b68c4e84bb05b4626425982da312a0b7c16f186909360b78c32847f05bc618423d82de30ba11dc16f185908c60058c24844b05dc5e6421f82ee2f2a10dc177179108660bb8bc68427023c5d5417182e22e6a105c171173105ce0b98b8c82f305cc5c5416196fa05e40b08b6e840f05e45b541f9945621220fbca2b0bd907c6513858a82cb28a40b24151944a05420efc3c3147d076e142882d148107364ee85d50ee107164fb8845128d070e44c8a3f07ae0e9a0e0c3b9075106fe38c8ae50e2d06ee19d81348357137c0d4c6970e2d069e32d865d14a106966af8d610347211c14c8a3a833b35040008d42831b30dc3468c3882ff28e416b803105bd05f65d18ba502eb175c51940a18bd6028451a416f98520504615416d988e31243524163986e2a3461c415f98c631940aec18d0d8628c20accc55028a315a069c61301a628da081cc1518262f9c543409397fa040a005c00b181e2ff40ab800b02d605dc6078093177a2f345ef800b02ee023c607809318222fd45fb8be717b62f2c0be8bba82af2f445418bd281272ff45d98a751769002e0bf809302ee2f3c0b58bc102ea2ec40b88ba102ba05640af816302da055c0058f031e022cc2005c00b167d055e0ab8b4c82db05b45ab416382c62d920afc15f16e905660ac8b8482bb05bc5c9409382ee05ac047817102e62f8c5f28bd3179a2ef45df8bb5175a2e6c5c6819d02c205745b68b6f16d22d740498b5a833b2df45bc863882ff05dc0b5808f17f22fec5f3817b17be2f345df817d97562e8c5378ba482f72f9c5e88a7f17a505e60bc8b59027a2d6a0bcc15d16b905de5e18143178905ae0478175175d023e0bb817902d605840ae8b7f17022de45b68b6f16d22d740478b5a82f305cc5c7417782e22e720bac17502e605bc5c8417582e22e7a0b9cb8700062e220b8cb95027e2e5a0b7c15902d62e0a0acc15f02b22dca0afc16302be2d8a0b1c16d02c62d520b6c16d02de3c0477f8b2e82df002c59e416d82ae2d2a0b5c15902c22dc20acc15f02b22d820afc16302be2d4a0b1c16302d63bfc77e8b2c82d7002c59d416382ae2d220b0c15902ba2d7a0acc15f02b22d420afc15f02c23bf477d8b2a82c3002c59c415f82ae2d1a0aec159169e05740af8ef91dee2c9a0afc00b166905760ab8b4282b305640ae8efb1df22ca20aec00b166d05665a2815794522d02005ca25166500260048add001505560048adb0015052e0048ad9001505260048ad70015051e0048acd0015001e0048aa7001500160028a61000d05160028a5f000d050e0028a5d000d000e0028a5b000d00060008a59000505060008a57000504fe0008a55000504f60008a53000504ee5158a27149904e65148a25149504de5138a2b149104d65128a29148d04ce50c800a8263284c005412f9422002a096c999001504ae4cb800a825323ec005412790be001a092c85d000d048e42d800682432164003411f90ae001a08ec855000d046e4298006823321440034117909e001a08ac84d000d044e40f80028223206c001410f9032000a086c8130005042e408800282131ae400341078d6e001a082c6b5000d0406359800681ff1ac400340fd8d5e001a07dc6ad000d03e6355800681ef1aa400340f58d4e001a074c603000d039e2ff800681cb17ec00340df8bf2001a06ec5f7000d036e2fa8006819717cc00340c58be2001a059c5bf000502c62db8006815f16d400340ad8b66001a055c5b1000d02a62d78006814f16b400340a58b52001a051c5a7000d027e2d28006813315f400140978aee000a049c5750005023e2b98002811b001c2b880048113001c2b78004810b001c2b680048107001c2b580048103001c2b4800480ff001c2b3800480f7000c2b1800080f3000c2af800080ef000c2ad800080eb155400440738aa60022038c4ed001101be275800880db0fac004406b854a0012034c2a30009019e150800480cb09c4000406384de0002030c26d0001017e0bc800480bb05d4002405b82e6001202cc16f0009015e0b6800480ab05ac0024053828e0002025c1430001012609e8000808f02c40024045814e001201fc07b000100e60388000806f01bc002403180d20012015c067000900a60318004804f0184002402580ba0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11de45f8a3c88eb22ec51e41658d4a05920fbc0a103ed11ce45e8a3c88e3000c2dc446f90f628ea236c873147511ae43a8a3a869f0d3c51e4469828a1aea16bc2d71471119e09e802c836b06d451841af835e28c20d8c1b1146106ce0d98a3088cb12945224463828219da0ffc1ff146908061008a3483fb07f451a4203840628d216fc2df14710b7616e8a3885b30b6451c4461925a290222fc92f148111763758a3088b724c4520415582aa285222cc2f71475115e3b38a32887b249c520422d845a28da117c22f146d08ae1158a36847f04fc2e0421b8f9628da0b9c7c5146d055e3e08a36817308fc05c8c1d1826305432940b9887a086c5fe815704362ff421e80b902e62fbc5ea8219081a05f41058179085e081c5b38a6716d1055e5f38bed02ae05ca05ccbd101722f4a22aca370f862c243e341ad835a28c2228c9f90e9e0e8a225c0cf019204d2224c7d70baa18ba223cc970e4a3262221c3fb026906a638e81a888830a3c07b8721027510be2178b7a8437086c60342d385a63b2221fc2d31d8d10f610d8c0882fb05f45d3440d881a2eda21dc187031e06ea21cca39007600dc16c425b946a027412d81fa886f36d41848db6886b33a43c98cea8867381c46e8e0880cf28e416b806705b110c639781dd02760d6600281388623349c0bb8d2485b733dc67c8ce919d633745528cd484ab1dfc51a4231947e0e9c53e83b084530b6c51c42138ff61f020fac4df1476263a0f9ca3905be299416d4191947a0c8c1dc835882f7282c2c741778ffe28dc12a8a35100905be51b8237045205b60fa81f3026905ae350870e82c728cc3b78afd0ed5056651989db01271a0c3b3408f9b6a0c446db400b82c610c40ac816d02e231140b782130322002c047816b02ee30946098c2717a205ec0498bd3182a2e9430d409397562efc0498bd3182a2ed431b4093979a2eec5e58be117ea024c605419183222f6c118810317e1084e118810304262fd4606800b184d10c60af8c6e82c7320c640843118e2058c639443182e231041308269049b057c6364171849a10c410d8c0d02e2084c5fb44319846086c6038bfd184230545448c12843705c45f98bf102f605ce0b08bd682e305840c88bdc82c3086c218843302e205cc2178160886705f45d44431881a2ee2217cb790b422dda216cd33000e34d2215cd6d000a35ba212ce37061e38e2210ca39084a10845208e9b12fe3a72212ca311d36132474e44219d360d9474e42d385a63b141ca8ec285a70b4c52042259dca0554773421f9dda0024777421383222f84112840d02d62ef20c8c21f032205f41094191881a2eea0afcc630322318c0af8a370d9231920c8ca3118ca064452241fb83f628d220fca3313b6104e3458766881b2ecc0508bb48817304c60a866b0cca04ea204cdaf1b8637146da8db71b522b046cf4401946a1a843fb82aa87ff04ec1fac14302710fce2c386ec87e31a5c38a43ed8b9e1dc21e1c76d14650d6e1e183b906b618ba1f5ce7f090a3a021f4c88302750f9630485850b010f8e44b85cb0b810f7e35280a10efa07ea1eec38f07b3181c3048136879b174409f88970bb60bea1e3ca3313ba1da21ddc119022a0eea1e2ca3301f203d43b440b1946602c409d80fd020a1da21ddca3d075e2c7445f43b7948224b458a892e875f22dc51e43ab8eca28ca07bc70f01ee1c4a1d4c31d062a04e21d2c7e902620ae21d1c9c5163a27320ddc337037508161028a3487431fec31e439f9462062c26081ae873b1b9c518439b82ba1b2451b4399868e28fa1cbc0f501fa1c421cac9e714650e3e32080cb0713193409d438793b223fc4e74383947e03441d543818782077c3184227946e079c0cf8251044d02ee05d80bf02690dfe208840f0269032e32080cb0c790df613b82d886ef22e451e436f925229021b6c6670cd229421b5c95b12ae25544ac813b0cc2198c52843699cfe2574740436791ca23a409d436589762912108cce9042233aa1b1cecb0a5a3b321afca370fba0d7a169cec31d8a0b4c4ef8a3c86c31f743e1435f946e1afc30587fb05910d764af896514a100be0178a38864f17441938a3c86b7174451e4357993a32ca1aac64f0ca20c2a1a9ca370d7e1f2a1a6c8c114790d2e4c88334869329142014345845228da1a0c487149d0cfe4a58b19129d0cd65228ad1094906ae26e81aa81bf031406f864282933abc0a48eb086672a8411442c1946e093c16043319c0e0e1c704432f9cfe3a044b5896d02750cae4e48b13139d0c9e51f83ab158a0e9a192cdd91bdd051e72181471c890c5e7678316863728fc19c83a686331e1c51a414b82963b6218bc14b1dad0b8e1718a3c8627255c4aa8a50861f23e41f18a3a854b1af434e82a4861727c44f58a50860b200c3fd8809058228d2181c64315c21912180ca0713e2200450d42ff92922c944a642fd91f2167c16342cb859628d217dc6070b810be61d48a3e85e70fdc52042e58e7e19da171c355155a0d5a170c6bf0fe21c7c38b42d59cfe11cc74042d39d86144c762414b9da6052c76a42d18d42251a162c59f05890b3e3ab8755026d0b3614e89c4859727e4350877e85931f1458987ca858f18f4579863e858b1fec305863c85872b1c1d440b3816604da160ca3703d60ab215fc0e701fe04ea15ec70f160a1c4215dc3a7147d)) (q (ReplayFast.packedGroup 6 0x2a54116458d821203ec24b458b8c8e2bbc32045838c96178432145818c9a0afa2bfc5d50fca18aa2beca350d4217a44fe8254872b27a41ca8a3c8af7115c07283c28af322244428a508aef29042608a310d1625fc22f4319863228d21adc3c10c960d6a2bac7d506a515ce2908a348ae302f406081348adf07d4232428383b60a0c51e43e987d21e6c3cf856e87d31e643cf87a10f360fa4528456f910e04ea2b6ca39098200f416b456b83fe2a3c10045698d32125a2b3c7d50d7e1f322b2c1f508c9158e51881af151606d22b0c19f034206ea0abc6cf0316055a2afc98d02d5157636686cb026d156e0c381348ab3028404e863c8aaf1fcc40083128aab032c32080af0a81154e36386c5026d154616c8aab05b9153e06d80e70c8515362e8864b0c5d152e344813a8a93117c090836e8a8f1a242494545947a174c24a80e908e5123e0cc818514621f541cd821a8633177c3c783191606123a2a1c5210a5a27122a0c95912b604ea102ca35040629dc102444387f2110a29fca39006a144a29ec1cf03a60a8229dc1cf03a604e229cc0d107ae0eca289ca390502131c16b4395872a144c5204537946200ec0e981b08a6b241c484813683b7076c51c45339c2638541988dfb1bba379a298ca4507dd14be72f8e748a57397c738426d9ca638bc13645259c16387a291cde31bf9139e6f18df6898b36ec6e844bf834a369225ecd8f1b4910ae6c78daa86230c4421544bb99de341225accef1a1512be6618cd8895b330c66f425984b232ca027c04f191d12ae63b8c8e8953013c64444a798ee3222216c26b098a3832135c26b097e37e2135c26b097a3792135c25d0976374a12ec20b096a36f2105c1a5085a369a0d2c1a5041609741358d56834b06946c8420b894a082c2578d1c894b0ffc2568d0687ff0c742558cf0863b098c2548cda84c7098c2538cc484c709642528cb484b3057c1318c9e82bf013c12c8c8a809f08ec0af8c78805b04f4027802c862b0c74440888b062a0ffa218c72b03b210c2270ca370d9a1fec30b87c085cb1b2c48181410d3a1a0c17242fb913a172409f87490bca0bea210c80b0b210f9e506884a8643282c4c142d387ce0c820b4c52f02d1022e297808a84e7153427341e38a9a078a0b3c54d02cd05860b084e082fb0584601817d0842306a11dc161047609cc602414982920b4a26bc14909ad132e26584d68a3f39f4746451d9cf63a3228cce7d1d15145e73d8e8a8a2b396473545119cb239a2287ce2704e114367028e188a17380c70c45099c0a385a283ce031c2d14166ec8df08a07376c6f745019b62371a27dcdb31b8d13e66d98dc889eb099c6cd419d9a220672279cd13033913c66738cfa89df339467d44ed99ce33f2275ccbb199d002e0058caa89c7002c65444e1980608ea0b0c4e102c22f62270cbd517dd087e76e821e84d33b6c10f42619dba3b82126cedb1dc102e605c8c92840f02e4648400b8172002c64a4171840e31ea05cc4e1049a09a413080b902e2310a270c20718fd137e1038c7c843f3b7c10f414b9da2052a169cec105a5135e75f82d2887f3af421f44d19d7610fa0a4ce990291132e74b8148885f3a5421744259d2610ba206ce91081909c671a827084df38cc13741479c62051c2128e3c828f051c72444c59bea12fe6f084bd9b9e12ee6dc84b59b4610b60d28d8c84cf357413342659ab6099212fcd5904bd10ae6aa825c834b09ac216842b1aa606946b1442b885635c2216cd7b1afd0676691819c847b348411e42199a3e0862188cd1b041509ae257826b085a34641888d28885b10b469b44af9a0612b667684ab99ae12a666084a79962129664d8263990e09660af8c74847730640be415f8842057c13182591876305c11d415f82be319a210cc0104e72f545f5417996d205e2112cb6702f1087e139821f044a3baa10fc21f1de509ce1398421044a3ba2210c21f1de105260a48ead08423a8a0a4c1491d6d10be2178eab08423a82217c1491d6910362068ea908423a7a206c1491d6509c613884251c8109c60a38e4c84df09bc2128e3e84df051c725426d84da109471d426d828e391a133c26704da06946b5426d885635e2133cd7b1b0d09961328267034a35a2133c42b1aed09966bd8d8484bf097c13281a51acd09962158d7484bf35ec6c1425d84ba097c0d28d6484bf10ac6b9425d9af636020cec19d04ba0c44698425d885a34fa11ec271047a0c44697423d885a34f210cc26f04320c446964219885a34ea105c26d04160c44695420b885a34e2103c20704ce02e461f825e840f057c635417d82fa099412e823d187905f60af8c6882f30864206817d041605e4103842e89471a3c51943fd87fa241452044a19d4a07d4753449f9c5a077c7154327864e0ae21f8c71d07e10fce51f833d07ae0e9a1f2ca310e420fca1f1c13f0c0e0f8a1b6c13d07c901f609f809b00f90dae4aa895706da0daa24ec30f06350c0609f82fa854f0fbc153400980120c02149c14105250a7e0a0829e893718b45748632854b243c15242c9859228da24bc785146912563b58a3289271da4519448f8f0628d2246c7811469001e003880e890f1bb4518435186a228f2242c0011045120e4958a4089030014430447f90e228ea1d8c3b1147d0eb61d68a3e88fb1f1c51b447b8f8628da23cc1430c09) (q (ReplayFast.packedGroup 6 0x2c2c1d5406b80d604e2384ca3519a610d431bccdd19e516b634d85ac8813102431b42b19482276c22d421184220ac452747078d2e26343888b090e2900ce01982d685b733e416d8cd319b91bee51989dd0ba60eaa37cc22f14f60ab237bc8ff0deb15044a7438793ee0e1a1f5c1350176119a1b6c6c106d90d0673f8e8107d60d02379cce90cee33aa377ca31046e06ba346ca3904522aa416c414f829e1a3451846c3891204e44b586c28ddb384c7438e231cee09bc375c69b1cc91ba62e8813a8dcf07d426989f712a10a0e1418a3886c328dc2a983608d931b2452046e592a22c044a546e39482276447f86c88da71f5c2ea862a8d93120c57d845a8d8f000c1c6813886fb28e41be46c593ba115a200c0a1013a1002361c00302751af607c871483ff28d41018a7103fd1aee31a857a8d7328e41e4856c8d6f26340e244a3894628ca35ac8ff13ee2742359ca31029e06c231ac7d50fb606ba251c743083d053e0a784a3148102ce04c8113016517de6cf8dc11b1612f20f6c63503da28d20eeca37018617da0eccc97193207640ee81388d6302741b843898c960e22357c28114811ab651c8281096e0b5a02dc1ad00b606ba355c64115da191232ac59f0c81159e3fd8566859b27e41664351947e09ec2d8434f947a0d3c56183508bd7051409d40d381a2034c10d45af947a27740ed45a9947a0d3423a42258b5208942f545a99482089473c851f0caa16a2250c60b0435127e112849f094237146eb8dbf0b5d1aa611285a88a1f127c287426d8942127c136440d844a10320a3c49f028d137e0c684de862316d418841a5831a16d40bc81a51b55097e2da825e87ff06340bc83ff1a1509962da826489eb16d427a4207831a081a0b8c18d02e1013e0bc818d009d02e60c680b8841706342da8179041512fe0bc818d0b6a12fa18ec18d02f20c72135c1790b6a0634135425d82f206342da825d1ba112a60bc818d095112960c6817909491a9e0bc818d07fe341212cc18d02f209620afc18d02f2057a11dc18d02f208ea081c18d02f2040a131c18d02f2098c66f44eb801613aa265c22509950526112814889af089426b442f844a10ba212c2250849145625085148a231284288426f893e09ba138c49f1c5209c2351c4a11ca91a6e2508e56832f183c3088136805706b401581b28327064c0cb81348d2b28f414083b906460d42109c213146d1a4651b8a45068a035406b84428d1f0e6c518818b14891a160cf81a1026919ee3a18a370e7628d4127822e8cf30b6c65e8cc687cb020c2c9838e873b28c41f285870e420e7233bc79f0f3604ea33ac3d3057519ce3c781628ce304ec2a0883b129919be5188237031606b2336c895112e04da335c9f90be727642f946659462121c1cecafb07390b8e51e832305420b8a18acdb5062a36da23fca3b0b3e263423f465f946a27e435084968cbb0e9c51f4653982a194c609465b97a22f4c306417d947a377c198817c8cb3150447f833e8caf23fc2a0845e8cab3a1c1b44643905604ea31fc179031a057c22383568c7713040c5863995a6119231bcda11476370c6e284371b5236246c946258296134418b8624891b123458582548c6b1cf4519462d947e0f04161c2c3056d188e1e9832306e1138e52089d910520dba005c18d09c618b464286270c46002a316c2070015189e0eb8c70894329141fe8e50831b30dc2508c371872189c0c68a328c4f053c51844a19482128c61c4225894229120bcc62702f216241124627946228e4112804102f116d62da8a38893f127c51c46259dc6087a311c1710171170651b80b504ae1702310c44718e5187e51f80c30b6117e62fc894e8b6316c451f461d95ce18b230dc64f0ca229420edca3d03b617541bb434d95d20d322a3c123023a11d21e1c3c315ce151a30ac13b0b2a0e3a309c64b0bbe190a180c5e30601151e519878d0a8d0f0e519878d0d120f0a1b2c3651481181e0c48a308c0b28dc3f587e5055e060451840ff88ae03fc24a459b94661f942cd43cb8c0a0f2c51c460591de28f2301c03508cd180605780ab0c5117fe2f482c68bfb1c7434b87108bf703e438845f98236251a2fbca37046e062c15745f587a608c22d7cdd51bda37fc2d745f18be228d22f9c8ff139117c64fc8568861b0c3409c45b3946e093c2d945ed8e3a04ea2f5ce790a3e16a47438e8905aa39b473945e794661e3c2e9816082fb379c6fd8e0e82c328cc2498af90929040e0b0810302f917966c98da88bbb325c3998c98839b1a143f281cc83af325c0eb8c988727381c1c98e088bb3277451945d78d2e253c08387168b9b398473945c7907a04ea052c16b0d4202922e2cc970e5e32621b3ccbf198d037670383671c11031606e80c508e503a607480e508e5079e0f381e90269092612482ae8b8719fc09b45c1946e08dc0c082ae8b7f325c3958c98814b029438b45af8a1a14cc2878e230a2209bc2d745b98f1616e2235ca3b061e11ac2cf4569946a1e342b445bd88c604da2ddc101078516e63c88a508b6f37fc70945b59a9e0a0c6a845b383320ab22d8c3bd05f116be28b8e570b5216b673285ab9cee3a1a2d4c4cb084a052c268824d062e09a22d3c78f027511e63c784788b4b1af436081368b47331c66e459b8d0a115a2c8c8f30bd2167c31e423f8b9208fa2c7ca37055a) (ReplayFast.packedGroup 6 0x1c546d0436386c63b2c4ff8ecc86c70d8c51a42db99c60b6a429c55d0ff61f322ddc1090b751e4e3c9820f14690afe3b084490c56029c15f45c38b0a170a428c457057e1252425ccad03aa32ba33cca3519aa338433c4815947e030c1e082f883db28e451e83b103be2052093c84b147a28fc09381ed10a21e4451c882f0762077c1d785d5146521460f68127109616a2427c2e905bd213601d83070d190df601d837c9097212c51c482f87a620bc2cf8a3a909728fc1dc83230f4a28ec2cf882f076121263758e7680670f2401945899482256422d455b831e156a25dc4bb062101062c480411461211e020862a90870a0416f483f89ce14921bdca4112b21b22092c37914ee0dea08bc117024a1b9241acce9041a33aa31bc20f197a33ac6638636906728dc12880d10b1d20c6128818b046e02d411941278232049c372482f861e0f4c51d898d10761b94092846c905b1504520414d829a06c205bca3f07b602dc15b482589861192411ca4507ed20861cc82ba903f28ec26e8458903b28dc06885b29037196c5fe865302bd08ee32d823a9033332466e87c683db045409086e483ab07b40ea8a368f8702743e148178efa36b240ac5d5075d0eb605b83ac8f7334043dc8cfe813704d404d837090271cfc3a0813690232914407423b8476194a407c18b101b13042324723929a2c6c4a7457d831e061c14d4029946a200c2be40258052009411446b18c6218bc39180410ef606b22f5c38d11ca17aa294c5290d61115651b87d708a9202e0a7870c901328dc3a18454875336d41d48db6900f08646798d088fff36d437cc6f91b6d1ff602581fa8f531ff44e2423d947a17543ff42198d3608620cec69b09da338c0ce8cf709ea3434280823d064a1df42838dad0e4e370c28b8dd70f521aa2188c69b0621201634d823c89e71a6c27948018d360672105c69b041512fe34d84be84bb1a6c12e47ff947a27741bb47fd961e273a3fac9d30c3517ae2f581388fe71fcc33b878d04091fce09d86770f1e08123f8c05700aa06ca28fc0d905f1089673682671cee089428f8e610d5239741b48e868cff28cc2ea867e8fdf28dc12782ac809b033c02684668b23034430685908fd71524084813a808b0dec02283708fd30ee419183b28fcf277444789c88b5b137419a45039b2636bc20484f91bae140c6f585071bfe1c9c70985170eb216b435444099b5e1022337ca31007a19ba3efc60b0fae1f323edc4331be50d9e67b82db086a0d9a3ecc9db14651f461fe8a448f9f19dc5194735992e1cd464c47cb8b3e1fec07b47c99b6a222c6db47c799ea32f4257443d898612dc21e45918b22200a261c4c314711b0e4a38b211291165e2cb888b08d90c3673f8e8112da1b0a047cdb51b6e023c18646b593b21ad238cca4508051ba638c87170b4207d422c414f829e28ca14cca3d0dd20a623e2c77b08ad1e2e51e88d70f151f0e12881fa8f831d1c3a481368ccf1e444e245d18ba22b7c2a646618cc2199c197469b9a2e1dec68a40b98d3602e43db8c8c817302e465247b7992e326454f8c848f6737343c88dca8d8739fc3618e808f5f28cc4ed84568f5714d42de474594661d0c4ee85d5029e1f5c22b436f96420dba013c027004a06d20eac745146507460ea81d1149d05fe51c83b9050205fa33fca3313ba1f943a3867e8f5337ac7438dff1cee384c3ac86ea8f4b28fc19183d30f0d1e8e63984ab1462328465181d7190a129a3d0c1770b3e1c4a199ca3706660aba239c4730f3b077c51c4787947e1e1a3cdca3513f21cec2b485a7092d1e162cf87848f33383c70884331be6139a3caca310e3a1a1c22e4791867a28fa3c5c82b0b511e1e1dc83b08f0b200c0b54783818618b22e8c5d10c9618c2321ca4113b2150432b86e30d0e190a3c0c405080e1d322ffc8f30bfd13c62c2863289db13c42768ce919d6338466a8aa519a5155e52089db06dd155651989db0af50a46008801503760a441e983708a2b2ff432d81028a23155c2aa450f8a1e1452138c2710a29097e13885108433086412f4207840e329234dc0b9194d145634d851484cf1a6c733426584ca16d41338d9c8eff09946cc477d84ca365a137ce2504dd1d3606a874c8ef728cc3f542f7867e28ec4a7894b1322068c17b473d81021cf232bc657148115162a28a32894328dc3fd84a087cb02041f2463b8c7629121e1c3c3146518163eb86048c0f1f5c51b87eb0fca181c157446b87a611aa3bcc60b0fe6193c3204577896e15da2bac575146d1dde4ec88ff138d0a2e1458a4086db16641b646f991020ea444585ea8d87122c36145478df228da03ec1e901aa0cec03e434d823a28f4091834d0a8d15462a88a3882bb07b40ae87b50559021e0ba8a25010d12ae26f84aa891b123451a477584a228d23b9c9f7139d1dbe202840702691db63a189c68ed7035c17c467f8cfe115a3b4c88f13ee17ca3b2ca330baa1f9420f475b8b0e04ea3acce2304dd1cf639e8a4080a30144233474d81ae04d23a5c58905ad1cf62a0868909051a0e34184628e6717e409d472d82ee163a386ca330e1a115a063c0c7019a04d2393c50f0a211c960af825906ae075c64246a39c1e051e3518e21028d15ae2b58a348e4718bc56f86308bdb1c842f6471f93c6055238acdb5158236da292c52504d90e561ca8a328e1b)))) (q (q (ReplayFast.packedGroup 6 0x151e1ab80050c6e07621e3c0dd0a4900b6066802c84af095c11943c58ad21cca080ca3313ba0f144a7810102120f1a1fac43519a908ae73f8e81065e122c24483f4817f28dc2a3822b017e05b2473c8cb07b10fa641d88e6841b33a41f48cea81c70834071496f97ce31cc5188bfd0ca606324b4c959107625422a5c54b076d19c60468083011219c24afccd519e61f1c4af86f2841f33a467586f3041e08341ac43ad87ae0eb2457c2671ced22164578a3e8e7336d44428db689271ce424949659b1628e451d8da1086e23aa4b1c5bf06291c966da8db70f921c924b0c84108fd257e2e28356919f165435547e392c2186a38ac8cf0c55193e2ea864f0fc6216a2fbc8830e2a17da1c8cda912610e2e7038e0907160e445274949839232124a3c2fd147510b651f844b08592516686880488fb28fc1eb80d103761972035c7370fae11f201bc03700d524fe650887a813706ec04d493d81ae0baa49cc431193124c66df88828e9327743a489c6925f255c4aa87fb0b3e190406581a7834e15022fac4a706ad096e2fa8a3e82b7056c12d469f8d3e3a02496c3d70896197237ccdad09f20c946c58df31b2609b46d48e071c12127c4748db51b5a13e41928d8b147237cc6c9826d1b520e4c37c849e8d5337cc18a86c71b86141c43c87271bd6145c6ff86a892570d5c664456b812a15aa494c357095d249e1e98a3b0f0917ae7038e09072617aa457c3d701a2197221fc5df115d0c5e21f8316923712f43ff84c4923336546d445eb91d217aa48bc3230761245625784ba922737ec488cdbf1106379a485c02b02712426148874c818b192c062864691e302944784905992e32640ec81430e5d23f66f98ce106ce3434402877d19ba33cc27d8dad1a12370c10c88791b2614146d4849e8d531bb435448fb9bf61a8a47ccd09043123d651c803b060e08a216eca3905be29a416e44a5894a0c42478c5d70e651e6628b86eb0b5716ac354469f8912122c09c42c3858628fa34dce7f12ba3a02341cde91bf61e6434d8e0e89271a7c341446f892a124c3bd846e800f001c52842138ff6084c586817291df10dc6c448eb897a1312473c88104fd174e51985d301d205823b6c9dd0ed9104e51989e50825238e674879319d51dd651b81d50e761dd415640ad815a18a22cdca330fca166c2a2813a91c317544ee811e918320ec236426b918e2b1c460417982f209ac6f984330a49237e12880d1055923762c2866c8f871f0c51a45799b6a15e46db48d98b0e193424d48d18b962342220c1a90276164c22048d79076220423643af81a210b208ec11d075d13a651b881308a90c7e1c4849a85a713a4169831e91ab1a2c38648bb960622ea45ecc851179234645d88b8919f029c31748cd8e7628ca465ca330baa0562464c5d50127279404948c787960be2462c0350c0606e40d848c3861e0f5c45c48bd895222f2460c3cb056d1896217862481c71e4c09c40e181c6038245fc39302720e36703838d1c111ad644786b4917b0d5c310818c9177020c04488a29173184c30a48b781061852070c0e103591b1e7038e0907261b1c06e45cb8102021445143018b960c0245aca410102021434486568b1329044158588890b20a442084848e571cac38348b390520dda397c72b0e5e04ea35ec1050d7922c63fd856c90b7216c51c48af811202141c4864715c6184a456c38907ca164c455caef0c8d228e2a08951067e20ec34c813a913b33a46794899871218ba449c0a3015a1c4a448c699067d22360a1813a910f0c8c13c4397872e0eac2fdc1050bf521fe0dd82ba90b7126c020884f90b618ba33ac7910ce9212e08f80e902751ece42783b080871ecc51b402f805e010a3d9c235048a08ba3c7c96312d22942237c14f036509fe51d827f15c611ba392c8810275091e51b8235048e0aba124ca37046a0922175ca39006a119c17582288d370cc46ee45b98f1e1e342dc887f0275196e05487108b6b1f942bf85838dc2115a268c4d1062d140e15c8041045110b62c18a3e86c728fc1eb838284db1ecc1b18502844b0d8c112418d9096196c39241798f66196c425869b04da16d40bc818d085a387a0cec7b306c6067224fc7b306c6127a31fc84b0cb618fa354c3630d5113163d984c4834b212c32d869b03490ffe32d884b07fd14163d98504864b1ecc192404f8cb6013a25fc65b109612fa18ec65b10960c72135c7b31096196c34d826a8953196c25444a58cb6212c25246a78cb6212c35342598cb6212c12c415f8cb6057a081c65b02050d5e425835684c7212c32d826289d7212c275400b9096002c65d8cd082970d8c0a5431786c60c5a441c7b31ba921f64258cb890f7212c65b48798f66375a048c09103f9211e51c884705bd21de2ea87d710ba029c315485d94721f5c224885d093511de30082970276047423b4875908a2542021c04308cd21ce08f885090e30be454083b0908f0f2c4234865823e0afa430c3db01a20aea391c69712b61c8a104c20903f9169e3c685a6805b00d4016485f8baa1f5c51c860b071218cc224885d8082216e1e582d690b300d4067802c809b00d4026446b869a047c23583cb0761215e22582ba8b070f5c18d456d8c1623cc2c1861484bb28e41e0856c8417212c3d9865b0416131442a825c8c4b0d8c26b8624896b12d410c48559b3e) (q (ReplayFast.packedGroup 6 0x28ca058c0b1146a1cec51940b182fa28d405887f708c6264405287d082fb02c417486cd0d9619b2058c2e9016205f45228a3f073228dc4c88a3502a2249c32e417d82fa291218cc151147d087e4b7821e82fb28d440182e9016226bc2318991146a1a844e085f9112a28fc5198a3707321a3c2b4879b110a05441fb84ff10420d142c98a41061e1dec46583dc814b28d44fc86a10596197c05280db06ad02c651b82e9147e29140fa8e8f111e37cc70e8a3508c627e43c88b1d1d7234043508c7302e232146468cd30172002c5198cbd086a332c2778ce119ee25141328a39110a13cc5fe896f050a2f9c40183190ca6087c2fc83c50baa206c3c1859310f61c4440c80b111f236dc3bf8d9509f610240d28505126224b46ff850d0a661d6413882250f32051c1fc83fb02fa1d3426286751b3e12fa269c3c10d05126603f80dc88d705043a6446395a62912210c83b12a50ffe3a68674872328ec6d0843707210fd613d895e87d31d3c4e443af8e761f9a1abc94f0bf2163409d42e9948a28d413989f90fa223344e489dd14650b9e51f862d017a0304221421f99a6231451a414b8296087a139c04514820fda0c4c189146503c66d48357122a365204bca3301e2025a137ca3b108a23cc23f4269896a0fd410c41638fae058a12bc3af147d020e0408082849b383c13740b5816a095a0f7ca370e9a0b020efc77f1b59073e708826e833b331c0ce41898baa1f5c07f416b8fee1b342cc816a82c315742de4045948a28c4022825d147d056e51a852103de056a07bc4ad0b81025e07985d50fae202c0d6405b8aba04dc2ce87f702d5011604b8a31148a016c5198045147612143eb85d513ca28e426081f505ca065c42e88470ff6167c326864b07d204ec34480f7038e072422b83ab03aa1fca07bc0f70bf61b34409877081f31cdc2d38770808b1f5c2ea89e5147228fc26081f509a61ecc3e8860b07fe2174423864d0c960b9c174833908d604ec2a081450d2e09dc4a7852d0089024e33e846280b7291402d8a3313ca28c45228a370316025c51c84c103ea17540b08a3f02a218ec48187d1082212140ef811f09fe0d1407c8a310baa28dc0c583450ef60f643a3809281f31dec317854d0c9a0e2442885410d120eac07c89b1129d016e5188a370316103c569841107ee016a0b0ca330baa28c45228a37031628e42608a3b081e104451f818902a20a6c0b681df05760d143bd816082df1a842fc415181aa035c1bf4097948a28c451c84c103ea28cc3e8840f15a6104424c84ff09fa28fc12e80970c1621740a888ed0796077c16b83b10e9a00d4187837f001204fc1b5810e82a321dc0a8410f8fae1d0c40484a1135a1574087895082b327e405d87f90b9622e204cc9f710e9025e51f825d0baa279451c84c1146e1d3448181df068a08f408f877b10520264317862b012e029c3e088508133175404c87c102b20f620b0ca3905d2140a0a9c24d04d105462ea8a3f13ca28e43698041012e07c416b84210772219c1bb882910c502fe3598456817722ec3384075862a073c0b0405b946e28c451c84c103ea00f40f98237017619bc0b786ef00de02fc02d815112ea06f403a815304e6139244ec49d0e9a28fa2dfc5bf0711151e2a3889c9127224c09d473f94661cfc3eb88c8932f1f5c2504257846e060412b49958206129a4c9cdc310f9260e196895f87721a0a49ec93111061f2425e86f3097524e62cf88030bfd23165198cbd086a245243cc9fd108a1b0a3c9ce011c2502463c9809114691f1e07e84828a8f335451a895f0a8e1f1a33bc67707550a66042807f0531219649c8c968f07325c3978c98863728fc1e9831a8ebf28f43af8864830728c40c188c489e728fc3c1426589e60992400c80104c913d627984f484c3200427a414b82960982126c14b0499141643c8504925b21e46f6487d90f237aa103c20710f902e605c887c900b343c402487b994621ea296c9ff0a5a28d22cdc11f0b3511de23b8a3c8f671ecc51f42bf8ebe0afa374c443148906fe0df86e88ba724b451f446f8ba628f20b0c16108dd240e4c18a3e875b0eb451f43e987d228ea109c213146d1dd63a18774910f221c51f448592021212426c84d147100ce0198a38906307ac418480f901e29122cbc597147521c62d68a448e7b021439e47a1849e1e8233dc1d50cf509063bd8240882b1f4420a406b80d628da399c733147d124e48184928d0721c451f4151829e05420fcc1a303f105f6341817c8313062449e402d831200b24bac18905d50c464ba831084630ba4118478f8f1e3a02049c0931465263e19c892c8e3f23b438f46a78d4e0c42026c1830099261e3f087d306251a7e34f8e7e8ecf1a243b34847908e08a2456ccf3096917062e0881883bf28e40ef82d7006a0a6c46347b394721eca240c2970a82120409d43ff8e460ffc42f4083810622b24c1c32d03810ffe4f2878a84330ffc10c497b83aa27221aec35d12a11ece19683b90f6525e602082b891570e24455838e8f3339b45208e5b06d21e622d5c5170b5525de1ab84ac92eb32f43534787865a1e1a4b9ca3703d620ca240c83d105612022f4ca3513fa17a440186a1091925c60d98a6303611e8e3d1887a91073704441406b8c161fe403547338672221231bcd93072117061fa8cf28a2b145411d85c117cd) (ReplayFast.packedGroup 6 0x13121abc3570f451c2651c83b90a7d1c1651f89828037006c00b81d88e03008400e81d88a4f05dc3fc81fa8a3728dc0f385b283a3149c28d81d08df329141fc468f8fba1a3a0aac97d13ae0552378c0530ff91bbe519868b0f821f943d745f593ae1fd2116c8bd0be905563f68154836b1dec3ee822c806300c40da46259d063ae431246c58112185a353ca3b107211b444082de8c2f0e2409d85e10c890e862cc861707411a9612881e705591a36260868c8d1f28c435f87948d13290434589db0a9119f63a1867193b62722337ca330e8628cc34587d50aa90fd61fa8a3e87d327e41f44157947212dc4214123948a13040ab863882330464091846c853f1a0414f4287802a0044143852106e10d964bf836486130c244458a3a8cbf218451f4455946e182c22a462b927e111c3d1460983161b3c51b45f5990a28c463884470be90a4e3aa82928bf7098c47c45f99c22051a2f8c6c51465172e2e58a3283e707cc423437d9472130400b801906f9155e34585568b971d0c3ea841e8af715ec2dd813a832704d40c9805086cf331c33c8ce306cd170635286a103f516f651987e511a914a615d860c84c708ec26f8c8d127e332413185c114650a5614a85288b2b3a1c29ec4250a7903d6520808112b603d432c41a78a82069c2ca8640896712cc23244cf899e119207ac0f5090509a618e82688b733354353459d8f1e39fa2c6c8f30bc2234a2b4c9711461158e3e883f7139114f626b84d102a507660ec8447146114d651c83b90d5912fe25f8a3e83fb015c02f81fc894728dc3a681e70fdd053651882a10a7a05321b0c9f90bbe1e22165c61901860b220cac19509460b2c51987430fa20fe41fd876d147e225c30583608a2b276428a43ff833211921b0c89507fe0d8228ac535138d14361e586828597128c1fb429b947e0a6c16544a3946629043ea84a30ba9140e520882b06f513be1928506898b25f438f44bf8ae20be20cac195147d07d6520868712b60eda0cdc5ed0e3506560fa84bf10e2066c0ca81ba897f2c4c3b28a4083eb2c4c12d860b0fba236451c83d30f4a0ec41e584bf07a607d225fca3313ba17542cd449386b60c3c1d8431f8fba0c7a0faca330f2207d433a83b10c320f2c33f848d91ba15fa23dc74313ba0772231c7dd032e11ea21ec1471226383a1c3c88f070d0dbe1b7843c88a31d0c35a43db8c4e24fa1e2ce8f08490ece1658a3e83b727940ed43ad8a821b220d3c95512ae069a1aec18510190d5e2558447127d0b2e1ed8856843f0f4c1d941f58f22096a07bccbd198e03dc51941dd93962c944e341c999e620120bec9511606253203ac0751489023e6d684f9064a364c1368da90726023c24f40b1913a234204bc0810d1203e203aca3100ea130451c4075812e09cc51f8b1d138205b403a8a3514661cdc05884dd14761354518825d104629040c480bb10bd025e51c8a45146a28cc21a8cd318e605c405c8cbd1996338467b800b09de27740b680750e9e3ae451880b103ae135426e8a99098239b451d8d9f13f23a3c70e828508a21f9c4e48a07140a1e4404b8a3305ce182c0c487d70baa193c42d8651071220ec1ae40979482396c1b485cb0176025c255893f198e1c24402826502fa13cc42f417d99fe17541ab8d8b11f9025e081823b17fa2f9c04b83ac82db07d45224075816201d426a8a4480eb01d451c80b102da28c203aca3514661cec1e2888f163a1e4475c80b100ea28d451983c5147e27e40be8a31016228dc0c08a4510e228ec10f88ff092602ec2e5866d039207742ea8a3f148a12e41fc83fb0e9a0e24304860510b5087e51a8a330e762c743c88e5d043e28dc2798a38843f28e451985d5147e28c451b8181148a12e41fc84db10e20b2c1fd89490e9a06f430288c712f20c6203aca411cb623fc1b48a3103ae31cc28a84ab127e28d45198e6d146e06045228e8f09ba28ec51c80bb098213cc10f85d500e910266e18504878b28d44fc8a330e7627744e487d080eb1f242d38074873312ec21a8a3286af28cc6db87c90e7216e403ac3c300e90b2e6808a3103ae31cc0b88c8d127e28d466980b9199a33841b38945146632f4663870911f21dfc5228a37030228fc1fc8e1d001613b41328d9f147639b474788231d720fec44787910e9a09e432e824705f237741e783bf06821be20bec0b1148a137426a81c9037a1bc438086ff0e0a0d5c51a817d0e7628ca0beca45146a02c426a81c902fa1bfc26e8701037a28c4165816d14710d5e5208e5d07320d5c1fb4399948a09cc51a8a330e7627e44ee89c90fa10d5e5228a37146a28c40c084b9146631cc51d8e6d1d1e075c75c888f163a1e444fc873b0be228fc246865f03ba0fe406d8be70e4a175411d8319095624fc10f8e7f1d020cbc4b58a3900820fec1c4874d08e2181446386008633158c35987c482db072c0e48a45146e060418c858f0c06103c0b642cb946a28ec43c83691cda3ae43c889f90596197c47f894f0b96036c51881d718e6291451f81dd17ce08ec255893f14761c947478a370302087c72d8a330baa291451884b912461ebc3bd842903650ba61fd874c843f367c51a8cd318e605c405c8ccd19c20d9c00584ed1a0225141328501146632f4663870911f21dfc6d68dc30a0a38746f98a37093e36a4442821f1b2905f6139866b0e76))) (q (ReplayFast.packedGroup 6 0x88410e8373040207ec023805904ee28e206fca3f13f228d429686190ff615641484027946a068c08a837b090601740a78026814b1fec1f28755059e049c2cc83dd019600c201bca4502b2210441b86190ee2018c51f80d701aa034401b810b02222904483807900f6068c3c08a3b07a600243fd8a41014a1ef4502812501be153c0b1412594760f94520854102761a5c09283850b420eb41aa85f513920dfa092c6410b42116417b81ab13361f1a052ca3b07a61fec1f280a5024a0e240a282a1059a0dfa150ca350a860dc404a85590b420aa413b8a38824b0c0c32080a10e061bf41b8852d0a86095437b40a594760f4c00487fb0f9a1f843e981250b42116440f816d014a150c15086510712191439481aa85430c0c05082a0824b19041c786510d2e049432243ad8d2e04921c2c6971476116417b81ab0e520d521b8c3d30543188c1b88a3d06721dda092c9850e521c6a01bc743146500c634b86f6804f04941c282a1004e0aa401b803085570dfc522428d8e6a20320aaca4113b628ca098ca410d0e150432887af11fe196429682010f9e11a4398830b0bea28140aa813108bd08fe3ff893082fb01fc146403b946213041cf805d00760a820acc6190ee229042b987fb07ca1f4415583df0b8215cc30c877114821f443fd83e505560f7c0be8a350bae08741108a4502b228ec11182170a5a28fc14880a1012a156418183a10c960e242a08005129a1a7437e8a330e86276c42187df135208fc09b8001104e1d341d6804908b917064a8854101be153c0b1ca330e86058a22ec05d12150f7e30c821d04421dc4520857302b205b44c283df1266117451f43df960205b4155877114821f44111894b12b211941ef8a3888bb27e429680091476186452287d10ee2290411184650522028418185f5108628ca148c063043a0a421efca45101e1172155ca450f0228fa0acc7fb07ca1f444c682c501420aac22784530b8205640fd42ab8b3e032c2a0898d07be2532146c081116d08163098a4480bb01743f882048273051409c82a1051a04941558699146919161858a5113a62742309c4dd06b915ce0688a3e889b1f440b6844d12a1149e29386ab0ae505f6309854102f9149e32086450142149a31ec9f90f850a4614887c887bf1a8451a80cb0c7a15041ef852d0dc91a3e2ed83028baf256c34b82fe8b8f28c42618a330d121172290c52d0a4227320acc9f90ff2254c4ac895b1171017e47f815880bb017402f81b28adb23fc4b440938d26024a189c68f146104be4c383130a9a04bc38f406380c628ca230c35b1471116e22d8afd08c1018e3a1806281071fec041436b997a09a2031c7d10ee229041118619147e035c06a80d1148a1e041bf89db13ee1db43f789c90f62281450380630c960dac421846502da204c4a88a3b107a13742eb838880c7035406b837f11361f443b88a4113b61fbc06882fb0f02030c1118619108e29044ed87d70fa2018403185c70922130c45a86e712b215b44558a3b0b420f4c22c46e78aee28e22e3c9f708ca1ac40b685cf102628ec26e80830a821b9c2eb85c6908f1d340a081370b32162a421c5771471204e47981a701311f26378874c8f3f22a43694359906a0d643794771948a0fe41fd874d147d1b7e0ba82e28a2728e41e4803d0a251ac63b1884e896b010436f81ac86af0f4c4618a3a84331ac451c40f7831a32f4257823b06ae03dc51984b50432238c379800503b11abe1e983b0820b1f2c44940fd81fa04143b846579932325c6748ceb11c61e7c21845d194721304426439581961904057813a869f28f41ca89db0d5e0d3a2cac283050229042a088ff0905125e6d489310f9236da235c8e310250dbe73b85190b290a2e0c7860284ab125c06d825481b30364522421b81a2070a06cca3f112a03641e58a3907821f942ea82b90b0a1bba06cca39112a1e4444b82f901b228dc3a187d50aa618643fd821a81b31e4451f82f911fe1a2c4ed84f301b21f9446c828b06ca12dc1b785d10cad0a2e279879105f21f9451f80d701aa0364221828b108616143a5866d00c211aa421c5d5057218cc453873d0711174645385d090730f4c4a34821948a0fda1b7c36506dd0eb633788ff13b60eb2409c4350de628d40018835027100264c58008805307540f58028901b177444681d8901728cc4ee85d50929145644a85148ffb28e4260803d00cd1fd63c883230cd628f23f7c7bd0f6a1db222eca310d7e28cc3ea84b709862904337868b0bda11723f6c701062917fe15687ef02ee17fc51a45578aae29023e4c931127a22046da47c5828e0cc470747b38cc21672203ca4506ba06545184379948a101a151c59f131a0a8a155c12506f228d405087f905551ebe4c488f700111d8e319863f808228e2116c23b0459063631f818d146111ce51f81bb0ba50b5e239828305ad1d7e3bd87d70689043e305810e840f081c64b80b902e231cc6388a9d19310ca651e8329113d13265188a39099226020f8ca39008207c2352c7630ebd09a61348a3285cf0b9c522421984b20862131c6a5146d096612c82628bf709642fd446388c628da04bc08d012d1e6e4c78a3e87ff0ffc5224799932e28da1aec35d14891e561fc8a448f1f235c51d47878f0e28fa14cc089053113960b684e48edb273458f89c685271b2c14944c58fda) (q (ReplayFast.packedGroup 6 0xb3e51987e50baa15fc2e18456859b27741f4403395a200cc2214129898204a2162c69d0d6d0ac61cc85b8806728e41408032855313f417c405b931a016a150c9d905e50a7e52283f6852717b42434291946e15743cc428787960ec213dca4509aa0d7213bca330d661aea136c5990ff6162a12ac3910bee24c20e0c013001a09ec0e0422f9262220c42a84bc845b16bc51940a788921b4c08f87d7014e2142111c753060108064fb867c83f70c3c1d841f987ca167c0658541067e15b40dfc6970c2906ce30e8630835f007400b8a3d07720b8a0d6c66d027a1ba20d5c08d0f9d068e1e9835b056d066e6d08a3b025a1404477877c82d71bac1b74161899a12ca09cca3d027209ca0acc59308e104562cf811482730a0c1bb41339462061401e84c106ba06f40d740b7878202da097c3d7066e0aea033ca39007a13041e080668253156c2324111990a111c06d40c786ce251204ac7eb076d023e46d858c808f08b425740418b26196a015c6190ee21f440ac816d005628fc0618a390f4a28f40208a31040a32145228d8b147e030c5f3823b09be02e4068865317fa013c3158ccd008e19e466a86190ee204e43e8815902da00ac51c80630f4a28f4020896f103220143be800b09da13d46ee80d701aa387452083691cda396c6f982230442085c004821d09220dfc747805d1d72023c6398cd506d6171407b408f84da023c3638da110de175a020ca4113b229140ca85030d7e1fec0d48441063e1614167829f079a04da015ca3902b2291426e802b0d7e05b43e887711482002430c8a3f0f4a13cc06a80d7147a0dfc4ec8503105222542d4832b0ff61b240948133126e06a4220871705c20c7c36d812e805704443b88a4113b2225407287a51bba362c0238159148a12441118063043a085c110805d18e61374642820700163a3c0008cd5146a1dc4520813906d239b472d8df30c32031c5fe81030f46333433c84ed09ea05843d38a3f1c3a13cc3a6829102a22f9c4b78049012a3ae43298819005606b422e8805117e0104002877d04da126c2df836a82c31dc45208a4500f201ec0b087b50a2a054451f416194661fec3a187de82231e9451e40e58fa214b427b832a818f087420086f1018d011e5228a3f01a21fe406180d701aa04e44fc821704460874023815902da1f443b88a4100120c3c30c84dd09220dfc3fa86a102de0ec4361894f0796256c1c480e50fa21dc452081110fb20fa2072c0e50bc61e2432385930b4e28ca072c9f902de1a844a7895b071205ac3fc855d0f5604dc478814f0d020d8451880e5043105665228a390fa21dc41118465101e171a0aac52d0c7905064128a44827329143c08a3e826328c42c28664825b13e427d88551b5904964c68784823708ec253411591e6192204bc7d70baa279404b410b8a8e23e2073c4d3147d037e4b08a3a81b7323449f40a588b62902050ce7f06d2106c52040938276222c0ab407781b6039c1814059831603443ba8a32808f07543a7822e807705b44074037946e1fec1a9403199c233da013c6bf0335002651f8a450f02291401b8a3f01a21fec06a80d702b2068c03187711482088c30c80090076011c2618031022a20ec51d846506fe05b426e809300b21dc4520803b008e088c52284c3147e11940b6809301ae03541bf80770eae02840ac861904461dc45208063034628fc0688037148a00ec0238031107623fc261846502da05bc10e8221023620bc10b8323004e276c51940a1947a19b42f940598aba04dc2cc8713025a01642fa864080b3290447f816f0112024c09b83a103ee17bc19080a506f6273450284c88063130c3fd83e50062192c1c486970dee05b423240318ff60f9418186410b42167c2cc8a3b07a611640b68093026e01642ed8030812723fc149869d123a253a023c03b0ee2290447f8a45006e28fc06180d10c321fec1f280d702b2068c0318223008e167c2cc8a3b059e0f4c049811b1276256c2a081f90712016412a83e70606058409b88a10142247c0a0874d03762424143852113921e9c1d8832907961532049ca3f01a2056430c82230ee200dc522803b008e167c2d08a3b07a6166452088ff0ff60f9417b869d0d2e04dc02c8115056228ca02cc13b07121a3a023c00914821fec1f286410196011c0b689850bea29042a088ff08ca210c519404787ca2904065854111fe1bdc34b838f022a0ac4519403b8ee229045228a3f01a218643fd83e501aa035c0ac82230442087429689f9128625040238a3b058a167c41d80a1019604ec0fd8059147e03444fc821d04421dc40238a3b058a02840ac883b0c321fec2cf80cb0ef20f943208943027604c429681fb148a068c0318223042e0c8c1ba81550126130c23281c70e5600ec51c4093916a28ca02cca3d13b2024c261846506fe071c38787b50f7a1b343658058812722d451940598cda1dda023c9f9146a056449a89430a5a28fc0688771148223fc52280370c321fec1f281a300c6088c110821d042e0f4c06f85a10b3e1664154881f008e028404a83030c96016432582cf148223fc3fd89d907c6157409b8161037e0a7c049814f14620e242188589098606ca02cca3d0646016449a89f9148223fc261810b028a09dc51c410b8712009c4ed8a3280b3016408a813b027217441894059856228ca023c06307a6) (ReplayFast.packedGroup 6 0x290444382f9147a0f2c0588829047a28ca087ca3f00021d3451c8a3b147e290442081b1146e1fec305859f108229044c685d7121a01ec0898959021e28ca089c10d022628fc1c7830f07620f2c1dc823d146506c623f830f07620ee451e80b10909015e20880010f35015602b8055036109061808652846728fc2b8862c83d30e6c3048a30816b167c05a8654836b182c1c741a386ea28da0cac725147210dc51d4193875228e2045c40901160d6a088c0bd06a1042611d811118e503ce642810881df0a3449440e993260dbc045c8551b5101460288a3e810f22b42f2405180a228c40c583b707a6021c519808b010e0f4c3f48a3881170aec33a826b0b5e0cec22182eb0669021e06b80d504c101f624685ae80a30fe41fd874d010e01f422183cd147a1a14045805101d20d2c33a83f7146628f44ee847b0f7e1f541e58a3d0baa047c23083ac81d30fe4043807d0d0a0f3451e83fb0e9a110c045805106960f2c33a83d3066603bc0bb80f301d2238451940f381e61dec51e85fd0b42119c31f82b90baa28ca074c33301e61dec51e80e9066603b42ea8a3281d304ec193863f08ce168451989dd01d21bec36c86d1051d05d617785af045103be1e68a3d146617541fc83fb0e9a021c03e8685055a07541e68a3d0cea28cc4ee808b07960ccc3bd8545023e03fc09d80ed8ef603cc075c587057101461e58051032a0ccc519877b01de0e82045c3f907f61d34161408787f20fec3a682c302ea0f3451e83f907f61d3433a83b70796021c0ea8aa103d228cc34289dd023e11bc04581750ef603ac15c80ff0eb5022e157819501160eb2043c3f907f61d341e980870575022e0b68464810f064c12780ed048a05dc1e58175079a0fe41fd874d0cea0edc19d856103760ad41a582b90c7e28e423383bf0b4217f40ba82b50572161c51e8a33010e27742d7808b023e212c121813b10be1bec19986e10481064e1fc83fb0e9a0f4c0c980eb046615841d3419387a60fe41fd874d079a0aec1e581750e9a06d415c8a390c7e28f433a833b0ac2064c15687fb0d7e182c1a581a30882176408f43cd94720f4c3f480d701aa1ba21dbc4b714710eb63fd86bf08810e862ea863f057108ee11d893f10f61edc08d439f997a28cc403831f086a335449443998c6a02fa18cca31098e0c621c8cbfd0ca612a21c2c93f0c4e040a1bdc9290c4e0c021bac7dd06a5092e1898678842728dc3668212841328d4125820886e328cc2ea89e50b79040e081893f10f61edc4ca41098546323443d811118e62652083c2f71256111c639403f89d600fa032c00b062613b433c8064800f1a5c4a78967020e042430d8006821f043c51b404f8546013a1b7cdc510f90dae6e2892c86b73714282412d8efe04b21acc77f1b5d0d563be812c869f1df46d7432999ea201218fccf511f1081e1038ccc817302e4665431381723332005c0b9001506360c684ac8603063425742f7831a332211dc23b09550bce11d84de8207040c255425984b20daa07ac08501e90b163b086a484d30a14522412982522912130c443148908de12c82688447243c162416182c22912097c12f147d07060e08a3e829f053c25a41ad93ba0d3a0d5c339147d05c62d68a4482a30ce43fa413387ae20e2066c151148900be06681a1005d031e44b8222816f02040d540b581960412018cd8b006100fe276803e80cb2514400403f818e2002018c03f146231cc0b880b9026628cc032826119fe340427a803f18e605c405c80b7197a332c1b380310f4629140818bfd0e6e28c411b803d073e02d2099ccd5035a098427a8cff146604cc6398171017232f466541338cf2338467b8657127e32346428a45146208dc09940b59062167c3fb87d1101e06f42af89f90f7a199c40a4065807e31cc0b880b9001613b465e8cca807f0d7c17980b909be081c642817118e206040818bfd007a02d41ae881500a6072c032803f07d50bce0058cbd199613b41308cff09e50b8e3b28a3c8547040c26f40b7854602dc51d8a3f078200ac16142a399fe09840d680b902e231cc1af4031946a334c21a803083f3238c00d873506b102de05b81710172002c680826109da32f466540b798e602dc26f80b9001607e451d8a4509ba31c426083fe83f3044466684ed09ea32f41b341ad801613b465e8cca824702e40058ccd09d902de51d810317fa28fc05b40b1937602c44e189c1135e06b4151866d05c628ec522860b147e13843fd898d0e6628e414f812302a2290424e81f885c70c6c01584e0854702c415142578d96095a151c73f14820a7a12bc7fb054502c60588a3f035a270c5228257146e035406b837e84af28cc51b818b07ee13fc520875f119502c652281ad0162095c51b40b1835a28dc0c582e3146a28fc4d789c1112a02c451b866d027a28fc18d80d506fd02c651d80b1098228e2058c3f7081e13fc2088a410e9a0f642c781770161095e31d8a388163095c2b780b085c719b409e8a3f146e06b44d789c1112a291417182f3146e18ec51c42f3947e0f644c68a37031625cc1fb840f0822290444e874d060a07e2171ca3b063603541bf42e1946617542f841ad835a28c433f41ad9462270c51f8b1d112e22543c88a3905c213cc1ec82cf0eca231c52080d503590b8651889c31376225c44a8a370aa6118a158c31d0561))))) (q (q (q (ReplayFast.packedGroup 6 0x19744438357012e28f201cc02b0635001e3a18007147200e43ea862d0c3200da01cca45147228c42608185000e28fc1ae8061009206f42b440238b4e0d8200bc0ef0975001e1af8a451462001c26a8a3906b9001e1af8be705e6002c51f8a45147211740038a3d079a2ff41a783db062613b4329832307720ec418787a51476182c1988ddf1d1e28145038e6d1c3a33fc6f98a3118e6075c0c284c1050a206c17b856f05b62514132801717ce0bcc51f8a45147211740038a3d079a2ff41a783db0626194c63982f705b6002c2768cff128a099440d8a31098206140eb832304f2182c1988ddf1d1e28145038e6d1c3a1f5c6f9882300720a0475c8e5d04aa017c51f8a45147211740038a3d0c160f3451884c10fae0a0412a832310462f9c5fe834f07b60ee41d8830f0f4a367c51d8a05140e0b9c6f987f90d560cbc011405f835a05ac73f8e81065e122c0bf40179482396c1b4805f035a05ac75c89ad0ff624bc18783d31476167c065833f105e06fa003c35f01f233fc51c845d0c160fac6cf8a3b1d1e281451f8a4505ce39b43a18e1d17ce0bcc3eb8df3146231cc0eb82850476092c0328945000e290472d83691b160d5440b808b19fe2f9c17980f918e608ec125894514720fac6cf80071b16205c032835514820da472d8a4519aa28d451d8e8f1cda38741e68ddd064a051c75c8431002e201c66e8cbd198d022e40d81ad1b26022c6d4814d148228fc52283eb147628c40c284c10ade0a141ae860b13ba175417387430fae0ce405889ad09fe09cc2b682830e7a090c1c483b107ce0c3c0db8526829b3ae400b849f1bba36d46db873906460ee444483b1061e1de4288830b067e1bfc2504147947e0ce40ad840f0ba5001e67f8be705e603e4639823b049625140328a3f148a28e422e83eb147628c40c284c10ade0a140eb860b1b3e27742ea8e8f140a281c17387431c3a1f5c6f988230df21d1475c814d1b1614dc40d8355102e06b46c9808b1b5211040038a3f07d60614260856f0c160c8c1dc85350762055c3b1830f0f1e193442840079bba03a46ff82011cba109c42e81f30c9e095432686510bd6384c3ac8271044a051c7078dfb1bce24c46db87250af222244f587fb000d03e630589dd148a1d0c3eb89f9018e1fe4164842b01f2154c44a8562885728e45228a3f0c161d0c3fc848f050a0fac51d8a31098215bc2158a450e86031c4fc89dd0ac62254148442b9482025c0a880bb06ae0e241f283b0840339b46f98727085624c4100822b0bd605aa22ec74308a9009e34b8026841b083425d445b947e124c0654459948227942c485410a9503e6520868b0c161f5c2ea88d913ca03e428183fc888337cc28585071bfe0cc46ee80e882d704b4211832502d510c601088350d51005e6cf8d931b5237cc1aa881708460c946ff8e5b1be6142c3938017093d0cd666a8d9f147637cc0d689291b26125c6d4836b1bfe14ca00bce5b1482005c100869b066910ae7368df31bce14cc6fd87590dd608942d581471cfe3a04707896d09161b1a19ac5eb066909de19c833d08f5095632585cf0d6105b66ca8da904a902de0b68258804333ac05b8ce8803f008400f8192840301fc0408194811b02240468194802f005c00c819282db1cd407b414391fe080207ac8ff06ba05b44b48a45098200f4033825d050603d409d81430a7619bc13b4061948a28e412e80610465108e6c580e887b70f6c11d440d947a377c198883e832327dc3f3414d948a0fec0d74039948a12e451e8281084610a434a81910a6e00e40a680350885087e1de8571043d0ede4bb839e870b08bc6f34327991a0e12173ca39081a28f41f58a3b0b3d06be0268472835b3354193419d85ee189c495413597fa040c329881b0546092c1d481d7146231c417b83b6804728e452283b90646182c1e68bfd05460c4c13c83b1061e002467f800b087e1cdc2478285066227e475c8e8f086a38746c58e6d0df21ab425b82e707f618fc011856f026a234401c8e5d035a0fa43cf8ddf035e32f43ff819c87db169c1f6440d947210342cf441b889a1192206ca3b0f490fae1f58a4487eb0ea421a81c8875324ac1d44015802a0fd21f6c3ed0275101e498836a8753335466e83a90651100640381f9073d0e9e66a83a7146903a66c980e8864f24ac19340a3925625da04fc0a3013d0fae26e840687cf28c405f803d0ec50f961e5844881d30d6407443e3948a12fc1fd43a7997a168c1d3417f947212dc51e83b90a260a040bf86df0d610f7e336847a810f24a404343cd947e0c8c4af43358a2e0cd21dbccd519ba28d40e4832903f20ea665e8928874f0e7c0fc880687470ee429c43a1948a0fda04fc09f0c650c5e18b8e8f08190e6e680802b19fd0e3e3468a3886eb28e4260825d0d610dbe18084bb1b1628e447587ed04150d4e3fd8654818b047c062813a86a30e8c05889d0869f2f9c329804e869723ac41a88e303250cbe330832f0cd2167219ac6ed0a790c9e66e839e82d737fc2848e130e4e1d640b5400f8026003c13042ef9b260d3a175c7710c320d4a170ca411202120a168c61905f10ad6519874305c10a3651b87430f31091625d81f90621090e1e583b906ed08f66ca842a836328fc1e084be80af015c201411393f20b42087ca370e8615d202bca3900ae13f420883f7021e) (q (ReplayFast.packedGroup 6 0x28dc0688227034209f207cca3114821a2c3f28a39098615dc2a480f88697367c188834b04cd03e607c82b2883328cc51c8a3708c229044ed868b148a066426a88ff0fca18ec1ff8419028215dc0ea86890af6161c15940098012099a15bca3f076a0ada14cc2990f05070651f80d503810b5e39d867084070b5c23a415d94621a2c3f28a3702ba080c1ce867688ff1e4413c4469871211a223cc5b702aa381c70483931bf623a43ff88651bce17ec31b44718b0a15fa237c8970e91013e027810887af23940ec8458852b0cdc0f3418787ae130409a818f030e10ec14a847288d3161c2384463898204d2202c70112c50d4651f832314720ee41a8851f06ad0de65228a3f06f2221c202874c88c329141f7409589c602541ec88d888bf0754209445d8b9e19ca21fc835100d06c674781b085fb200c2ef843f05fa14a21f3c5df07cd1166235820a889337cc19885b686032f9c5fe8653060110366f9840c84e739b41b4827285ff21144c686970d6e0bfc4d085ba84e73a3c70e887104e510862a0842081ef03dc2e28258888327dc47f89d9111e0caa218ca3f07a621fa212cbe7084910ae4c980e9003e023448281ac86170bcc11d831301760b6c4a280e913260c2c2fd442583a2194a1edccd517ce08ec5fe881b01760f6a20ec0bb19b9106651b87810b65008e044873b00450f9e2e7864b08f10f9632b84ba8557035c06a82aa876f12ec32b8310843339fc0038419083a08620e8c3b7088e195c63981d087c701fc04482c680471a84401802287b7337408543d186d229021dec60d0c1616ca1ddc5230f890e9e19887928747256c448436f8712259c1b7439997ce2ff4196837a8723182c3ee88d886df1f8c1c443618c9a233a1a8c3b9122d0d3e46c813a867f223c3b941598c9a1c840ac400b8172002a181c5e106050ade1e882b6828f15840a3432f90b211ca17bcbe705ed09066428be718e6046c120420b97ce2ff4105432d97ce0e4215ec39305790906494862104810c2e00f808d12090bde5fe8653008d0b9e6cf8a3b128a205c2118993100e008418a422b8226095c02d416d82da379a110ce6d1cba212452085eb04561a8c7438e611cba2904736822b04410b1e09d86170bc2183439682c6835f3a3c51b8691019a06ba168c60d04d50b264c685fc857b0e340ec4293825e11ca0d7ce5b035d045630587fb022909065f38240843f3a1c10f427b86460e8a030ca3f0646018208ac5e10c960452105c653041509ce72d81b08313398c0c440af815e18ca10bce87042d099e6c5820a842f053c74182168227210414e898d022509563a5829284971a8c2fc83931236139a11fc6a1131a167c40182bc82130bcc08442259d0e3984110ce73043f05fc312421d93ba1cec4fc8350842f10bc10ac11102a508062bc87970329005e235801682db05b451c41d3948a12c426741d181ea201a02ec05d0475040e743842e81b73a3c0d7405d8c4e036a027c1030c4e013a019c005148a00cc02e8a410e8627dc44789dd0ac500ce02e8a45147e290451e83230b6202f401941bf8222054a0dec51d02fe0b54736416b9cc205aa0dbcd8b06a906c63938759035f145c42481511d0e054c2128110833b14ac742418d84ce14620c4c2671cf105fe375851882d71bac73c415b9c0238520abcdff0a1505566ff8e148017002c27641519d72132a0a7ceb909ad044675c84d08027004c088414d874e28ca0a3c8df146d03b61e580ec826b18e4522411d87de291207ac0bb031903be0f48564817708ec17b405d80ba2912027c04f127d025e192850880bf08fc6f3405d80ba017c00287430ed1017e51f840f082215c43168a3880bb001402f805d012e103c51f8411147a0cb402f821f00b9025e0a1879104b5017e51f8a3d077a00141fb83f902861e441f1405d80ba06140028a3b108a23cc51e8a3f147200f4260827b071e15bc173846d11161d0c4ed89f701e9017651f800500ba28f41de81430f2228c43ea82d10e86187c01b405d947228fc51e840f08220cb40d8402b85f60a42004c5dd06dd001e3d98663065d0016522800507de29040048743000e28e451f8781110e1d9451e40099462001c002863b14710016003800509e628e2002c0ef147a175408e8a410b96047452083691cb62f9c179800b01de28f42ea87d7148a001c51f8e1d13ba37743a18e6d0fa206645188c730c1608ec18984ed1472362c260814717fa206c329819d05b613d4002802b042e0884004821d01aa035c51d8d9f061e0dfc2b78eb900ba28fc04b815101760ec41c483e480bb017409a8355102e0c9474787670d51001652280070e8603bc51e89dd146204743058a39098228fc2ea87d70fa2066413582c30da6112438a854d076a0efc31f84590732074c002811d14822914003874301de28f43058a390fae28fc135854d0baa1c542a084c1033227e43fc815108360eec02f4005946a074415a880b10a2053c00282150a76038c2b54147947e1f44068812f035e0fcc399804b00a605544e4411d828e182c5228ad1000e1dc40778a3d0baa0b9c3eb8a3f13ba1d0c0cc826b0ade112438a885110e60eec3c8865d061e046623681190239051e0038a45033221c2030c061147d03e62c3857a81df001c51f83231472018613c8060811727740c44061877207ec004405f947e) (ReplayFast.packedGroup 6 0x1e9451f80ab0f3a0c6c19c83d30a52029c01c40c5947e28e43d2831b06720f4c29480ab0f3a029e51e8a330baa29144d189bd1376103c0538a450e9a1042053c0a7146d01160628045000a28ca07ec64d0b0e2364314879d0a3d011651b8039137a01145228a3f067228e4207841107ee1d34520827905c503e61b48e5c80bb017410340df8546081a062c0450072029651987e5136e0a944de89a3018a268c4dd8a4500ae28ec4c68a33147e28e40528a370e66033427f89030b3e0f6418240c586be291402b8a330fca28ec4c68a3f067228e439983970b3e290407c868b083e01dc2aa85c9077216940fd81a9073a04ec2ca878f05bd011601c80451466001451b8a33146228e45228a3f1376268c1ae80cd12060b0c51e83cb0baa04e2022ca3100720114052ca330fae28fc19c8a450c1628ec4c68743136e26b402b89bb1346029406287fb0b3e0a4413e85c90742115c24a80ff148225a40da8581061e0a1c31740c59472182c1e68462814b268c4dd8a3f14722914305898d0e6601840c587bd0f6203343e584ff0b3e0312022ca3b147228dc399859f146229140c5898d146600e451f8057137a26ec4d1829f019a13fc52089030ebe28f447383048073011401c8005146501ae2488e8302920c5c0a94039808a182c03587dd0d7e029401c81730ff50296022806b0d7e1f7451f8339147229143058a3b146626343e8840f08220fdc3fd85d3148205cc030889d13b628f428180b480d7011403580a5146502c63ac85b702aa0e4c1c68dfb03b2044a052c0390c161f5c404406b947e0ce451c8a45008a182c51d8a33131a1f5c3e8840f08220fdc3fd842d1482167c22d80b100c20ee4035845504260ec43a084e9061e04cc4ed884102fa037c23681f70a8204342f780a505c20c840bd812b0eba07c41d284c88163011451987d71472291451f83390ff6182c2078411085a28ec2cf845b07ee290451e89e5101228cc51e85d51476167c3eb898d0c161d3444e826b02fa195408c810502761ed407e4045947e28dc02282ab0635011651b8a45147e28e402281c1110e035c1bf4045808a0aa451e8a3b148a28dc0cc8733147e015c14280b1081e104420183f709fe1d3444e81ef14820a841568a350a0605dc4fc89d107461d441ec88b8808b28e451f8a37008a03344434045948a11a451e80b114620aa451b8a39147e0d74066804504d608b2234ca4107ed0aa61548a41072f29141fb42a9946e28fc52282a90636035406b837e855328e451b8a3f148a0aa444381c101ae0dfa154ca370e660aa45198a45147e0ce44ed805700ed017e2db81551c0e38241c98dfb11d2017a03bca3d14661f9415283d911b203642ea868b1476167c4c686ef075611c436086bd094e01da182ca3d0baa28dc522818b019a0c141cb80c4855328cc5188a37147228fc066881112060aa451e83cb016216bc02243998c9a18ca117cdf3066208bc21b83988497377412543918722045424040878b6e05547038e09072637ec4748865010e24421f1cddd147a2f9c5fe865302f10dae435886d10d220cc1f182c70bda11a2057c07f0d8902ae51f83390615027e04f846d015602ba07ec0fd0e0d08be6cf836b1b1617920fccd9f123208ba004c34b03f20022106ca3b122205b46db808d041904de3f282fb07b213c409b43038c960c0a1edcddf18e628c425483db02d912a63298bfd18e628c46428cd517ce0edc65e8300870b28fc3b5423d847a0e1216dc2db0fb60d6a24cca3f07a628f419c80b1061614a41e5847884c737cc35185f91c0e38241c684e711ca11ac1334181946e060451f80d1110a013419b826284971264042824a82db367c0b644999bba28f435184990497367c1258a3a823328ec41d811888f3047c44c430b8d5e28fa0d4c3f115c206a205dcc7317ce0bcc11d8313017625146cf8817146237741858a3b147a11e451c44a78f3a07ea03bca3b00ee04ec1a688c0880b367c51d8a3917ce0d2c20288ea893f102474142598a4a099c273415f82be013c0d682591a02001464240eb81d6166a24ec1770ff6163a1f1c08507c51076179804f062619e466a815f083a0ea432b81c889371f9446c449787961542117cd8b045d07466c581d0869f0cc416d408b811628f2193c7e5039a0d3a062ca3d0baa09ac3af87150189069630683d904d61232089c07b1221022e41588e50b5101ee11b82b11b2a0692011c07f004501e651987430115004e03c807b0225003651f800d00250176179805d02110a8e07982a3064d053e744814e878b3a241e2442f9d1210ba249ce87029d0526743814889233a1c1e2445d9cc639ca204ce610a5d0d666ca835882a33a3c0a841578812055a1adc35b02ad0c96192815687331024283436b86b6141a16dc35b0a1102ee05d82da868b24ac16d422f845e0daa0e8c22f1bd106be0d78344820f041c0e840f981f228ca13ec27d146d0dee22e8a32808f0e6417b401586f6011a008c0110029041e0278106836f09940db448f928a00fc0db448d947a27944594425997a2f9c639823b198e28c42128a32815b02a4056448790960eaa098ca310baa104c41481310f81118e3eb8a3d0baa125422b850d058900266cf80091475118652284c10ab604d213eca450c1628e43fd81a309421b3c2318a30839b1cec3c681cc844f))) (q (ReplayFast.packedGroup 6 0x10941a8878302760e240ca812d1bba0ac405483591326055c6c5818507a60c2c2948380839728cc2ea85b4836328e45f382f3197a02e45fe8653009e0d9c4a2803f06aa28cc196810705de08bc1988d9f0bca00e46f983b703f2101422481d10eb237ec0c9c50f0d46145c45781a8830b37740b68dfb02b61d6428781bf01f322bc28e815102a6044424883c501f217320baca39148a062c407863b02ea1e9417a81390f2a0fec3a68603086105d651c8a450c7639b42cf898d02ea1e5405883fb0e9a09ac0bd8d8b1cda05d470e8cbd19aa0bdc642832d131a29140c58be717fa194c0278025146627742ea8c7301ee02ec68087b90f7e01e43eb87af056a281424a821908f20afc0b989a90ada397209ccddd1cda387465e8cd505ee3214196865317fa00e451985d51be62f9c5208e5b06d205946c582f3197a02e402783670016168c1948265025a321451980e9064a1c9c28b815102a6044424888490eb216dc0aa8e071c120e4c1c68dfb11d22394432823d08d612ec09c84a482f728cc4ee85d50fca19fc15c85870b0a1b54370866d07e2121a05dcdf31b3e32f45f38bfd0ca6013c66a85a305e602e41b382f70652205c51a8c8518e603dc2f2800b036e3774211835b146600e451c80bb076e10143ac8271037e139c457851d0266054429281531c0e38241c9811111d20c34248417597ce32f45fe8653009e335417b8c85065a28cc2ea8a411cb60da40b28d8b02e72f9c1798cbd001602e41b38cd50b460ca40db8d9f1c3a00e45198df31472205c02f8ddd00c20cc406d8d010b6e0cd41f281f882cb32f40278cd50b4628cc08580f7027334042e58c7280bf367c40b85e508460d6c393851702a2054c08884911092017c3ac40b19472070444380d7021900965198139004a28cc01c89dd016228fa09cca370fae2024305411382260442058ca4500b2086c0ee4025946627745228a39098228fc0128005030a28dc142821d146a04e41ff81c7027a1e541fd84a3148a061451c81cb0162180a09cca33004a001451b8a4514720a1410e81d717ce2ff4329804f18e6206c1028d8b027104f651987e5049e17545228a410a061a2c22f83ab077a23643f9410d948a110a058c0d701aa110a012ca39148a00e45198a3f1c3a2f9c1798cbd01722ff4329804f06ce2774260800b1be6321419681b503160094152823f088e1f4466a8d8b12520ea4051846f09ea0d5431d84651cda06746808139073e1e9417682ef1bba10ac192807d06760cf40b982611482396c28183690e4e145c0a881530222124442487590b6e05541c68dfb08d605d2012cc73007228cc5fe8cbd0fa208742378cd5048200940ce8d00804b28cc0da8a39147e1f4410e8a3519aa2f9c5fe8653083a00943d28ddd0c7639b41798cbd0172013c1b3800b04ca321407b812d1c3a37cc1db8423064a02c419d833d02ca05cc130402597ce2ff4642865301ee367c0ef82f3197a02e40278367001609940968a39148a28fc70e8a33007218ec736802500c20704443822f1a02035c1db844303f2290472d844906d206c2012c0391466291451f8a3909821f4431d8e6d17ce2ff4642865301ee0bcc65e80b9009e0d9c0058265025a38744c689dd0baa37cc6ee8423064a05ec19d833d066e09dc4e38d01076e05b40b28dfb07f6110c0ad874d027a00d4145875904e20b0c13587c1048616bc420848d021a08a4012827f061208820bdc03914661f442378be717fa321432980f71c3a37cc0ce8d01076e05b46fd815b0eb209c451f8a390c7639b4522818b1c3a194c5fe803917ce3404053817a82eb12ec11e407d947e0f4c3f28a39148a1754260830b0a521e7403e81f282732f9c1798cbd01720d9c1d48d9f102e28fc51c863b1cda002c27a8355014633544948a351c3a28cc01c89dd1be634041cf83350bca1d6406d8ddd03b2108c19e8337064a077413881d50326291451f818b008628e431d8e6d007222bc09c851d07f61a440a8874d0472054c161858f02220ed4129817483b338743ac8d9f0bca34046f98a391bba108c1928271032628fc51c863b1cda29140c5803902f5036e70e8759148a28fc51c80390382221c11780d704e2110c5208e5b06d2036a0c9c1bf0976008441a88e303261b1c21e41bf9bba05b46fd824a816328e43d28ddd148a28fc0c584c108ca13640b083d3086e18ec7368e1d0ca62ff401c8df317ce0c2c32e83b5077e035c06a821104c2290472d83690e4e145c0a88153022212440588848836b28dc3a184548353054424881be833b00e4305847b0fae1d0c44a885282f722bc09c851d0f2a0fec0a8874d02a60be415d833302220ed41df83d5046a05d61a0849082e729140c58a39098200d406b846704d605d20b2cddd007237cc72d87271b1608f46fd815b02921d6409c4149997a28cc6f986a30bf2381c7048393071a0f5c2734139915e290472d83690449029e65e80a7146504ce22e814f02a604ae088842f1d0603e40ce4119948a28e426081850add044e4248490820b108c21f82e68157161c1cc406b9bbe37cc51e833117ce0bcc65e80b902120d9c24784ef128a108c224825f0eb205fc6398a31190a28cc5fe8301076e05b4202840d07760624204806a814f1a8c15e826280ab01540b2404594721e9451e85d50fca126201cca39008a) (q (ReplayFast.packedGroup 6 0x1e02c8a41000e009451e8a33148a016c02c8a41004a28f45228a39147e221c38480d50885016e51b828d000a28fc366870907de110c09f822a80b3001c350898d007228cc39d89f9004a28f451c88ff13b60f0c16b8a3f0f220ee413c83cd0762183440182fd061e0d5c0be842080ab117428e814f0256052a029c945020900de0c4802f8a3a04ca003ccd5004a28f41988ddf148a28e42608be705e632f405c8a33007237cc51f8e1d079a1e94443832307722ff430683b10ca60c3c02783670b46001c51c8025147a291451f802f110e035c06a8442800f28dc67f80050fae1d0c3d7848f128a0bdc2508809006e13bc1a9831f0d9e281409a83db0846001c7368dfb074e09340c9404b831a06a2017ccbd19aa2f9c51c8025147a0f345fe8653009e168c443860d0f4a387451a8a331482396c1b4802f14820da472d8cbd19aa2f9c51c8025147a0f345fe8653009e168c17980b906ce1e9470e8a350662377c01c8df300c23404247894509de1c9c31d8e6d0a2e05440a98111092221243ac85b70846201c41a8d8b05cd00be51b8cff000a1f5c3a182f7006e0c7c6c5806a804b00e40128075005e012c5208a330e7627e44ee85d5147228fc1e68053146e01e400287d7056a1254038405384361f444e4404b807228cc39d866b0f22225c44a8885146e001439f805a805f0094017804b001e28e41028075146627742ea8a3f079a014c016847c80a728dc03c87d70e860ad424a8070809b063c23983f8809729040128a39005e263403a83e1148a28d404e8a3313ba17542608a3f079a061c01a8a370fae0ad41728163009a0f2c135868306fa183406780c9067a0cdc0dd812900a6012c07282f105da07fc1b981f300d2038a026c5d5009a26a4305856d057d01362468197058900d651c8a3f146a29140c383cd1482081451989dd0baa0164068821b101e1d94135809a805f28fc51a80751466291451c80a9005e001440e804d0df2079c51b402f815228e403a8025146627742ea8091131a02a403a80250b3e00e45228a3903161f4402c8a3313ba086c4e4852d04f61754068826b06ee0fec6ee880f0c7628d41288cbd19aa2f9c08485a305e602e41b38e1d08fa00bc01a860701fe115c24a8545124a212c72e8715015a1efc6808249091e251402a817a812328dc03c83cd0fae1d0c15a849500e31f5c52285d50f2a0fec22583f304d6167c162884b0f5a1eec056828e80ab39b45f38109190a28d404e803913ba17545228a39098237cc6398319023601c40fe81e102161b1c0f2842309de16dc0b487270eb201544248091037a0c340d440a9946a01d45198a39015200140c040a994820da472d8cd5146a01d401c8a330baa2f9c1798cbd017237cc5228a39190a04241b385a30152290403a8a39148a28cc4ee85d500b209ec068863b0436203c3b2826b013502a651b8cff079a172c24789451c3a061c6ee8c731cda046c0858d8b00bd026e51a8251013a00e452088ff139214b4378811f148a062c51c84c1146604bc23e8415005e00d43038417017e12542a2816703c601c439781fd00aa08240f04075807228cc4ee85d5148a28e42608075146e182c03c8a3f000a1f5c3a1825709421b3c1fe86cd08ca19b407283e9146a02a43ca83fb01760f4c3d282f105da026c23c8035092d02ee0548cbd146601d451b8005148a28e401c84c1004a1d0c3eb84a107fa277412b86cd0cda0fa466a82f7146a0d7c639827d1cda321470e8a050f5e182c67f85d501760a0435886510f66362c0d840bb9b1602ea054ca4500ea28dc51c8039146600143a187d709420ff44ee82570d9a19b41f4827d148202a43d2813881530da45f382f3197a02e45fe8653009e0d9c03a8cff128a00e45198a37000a0d7c642832d084a291451c80250e861f5c25083fd13ba095c366866d07d228d46398cd505ee0edc1ac80790f5e175424a8a05065627ac100803f025a09f47368e1d1be607e46c581570362061203aca3f007228cc092873b13f202a451c820503ae0014522818b13ba13041ff863b02321f440e984db1cda272470e8791112a05cc37c83fb01621d346ee824704d60be41da83bf06820e2c03a867f07b2072a03acdf317ce0bcc65e800b01722ff4329804f06ce28cc0028d01128a06dc2778039148a28e4639881b01ea0e7c21185b70eb2143c28b815102a6044424888491cba10a421381830a3601d20b9c03913f228cc39d89dd14721f444e487911c3a39b45f382f3197a002c05c8bfd0ca6013c1b380051a0225140db8a410eca31cc40d80f5073e05d41dc88a50a3e07ec1f3817282eb29041b48e5b007228e46f98ddd1b16017a0b9c3611145049651f80a9146a093c5198005148a062c4ee85d5147213041ff81250df20fec3a684a304d618142d980350c060ae40ea81b90b060c6209ecd9f102e00e46f98a391482396c1b4805f10923774248822f02221c9c0a9851702a1049651c8a4514820da472d863b1cda13043e880a907fe335451a820503ae2f9c5fe8653009e28cc4ee8cbd038e04f4639881b02be0c046c58172815328fc642832d0b3e26345f382f3197a02e45fe8653009e0d9c01c8025146627742ea8a391be61f440ba89f9086a1cec4018023047e049435089c91c3a1c4463987bd0f2203d431d8d01039239b40b78101007e) (ReplayFast.packedGroup 6 0x9c4010803b0152000c01c88ff1466001c51d8a390f4a28f42ea8ddd148a130470e8a3f1be60df447a89650796076c27389b9135219d406b80d50ede39b408088af078e00ba054c0071b422f9c6428bfd19aa194c63980f7009e32f42d182f306260d9c1968015065228ec51c87a51bba108c6f988bf0b6e048c132819b064a38743ac8271147a28c45198437076e24644888dfb014e22fc01c8007147628e43d28ddd1c3a37cc4b284e70a4a06240254055948239741f7816b1cda06f401785cd029e054c088842f1d0639fc740896b091225b4482846b0d8e0962010c039146e1f5c3a1827d1cda03e200fca33147a17544ee8007147634041cd80790c161f5c33a826b08f1006e5f38c8517fa33543298c7301ee28c4179804f062632f41b381230b460cb400a832904ca001c0cd8e1d146628e451d84371b4200e46f98a450f4a28f46ee87d1003e108c6808325076e24644888dfb02aa029c3ac82710162000c00d80550162006c6f980071b422f9c6428bfd19aa194c63980f7009e32f42d182f306260d9c1968015065228ec51c803914661e946ee8423086e28c452287d1147a007c68083b7123224446fd8155024609940cd83251c3a1d6413880a706d202b405486c70042362c1f14055948239741f7816b1cda01542e6821f1cfe3a044b5896d0de6037412c40b19be6001c6d08be7190a2ff466a865318e603dc0278cbd0b460bcc1898367065a00541948a3b147200e451987a51bba108c21b8a31148a1f4451e801f1a020edc48c89111bf60554091826503360c9470e875904e2029c45f80ad148239741f7816b1cda088402a85cd0b8a149410f84e70d3e238c13340ad9be6001c6d08be7190a2ff466a865318e603dc0278cbd0b460bcc1898367065a00541948a3b147200e451987a51bba108c21b8a31148a1f4451e801f1a020edc48c89111bf60554091826503360c9470e875904e2029c1b480a90a4a259427340a9831a0624249805502a639b408883ef013b040c72d849e809b2914007804d147228fc045832e813728fc32f8146812303641b684850f81023651e85d50349009628b8024811729141fc401f807211bc0ce40139092173410b4007800e28c41af801314721e9451e8013000e007c03aca3f146628f42ea8ddd14621f940388363043601ac3ce85870c020562038ca31088e2f9c1798cbd017231c411d8367001628cc6c584f50ca628d45228a3f0072277451c84370fca37cc5fe881b02be0ea409682ef01d2055c0388c85000a066426e88710832050452088b50d1609cc15985b70b0e0372038cdf31466362c5f382f3197a02e411d836710360ea43298bfd02be0bbc00584f5025a28e421b80e902ae335451a8a451c3a01445fe8a331b16194c2ea8cbd007237cc5f38a411cb6172c3938d01056208f46fd815b02921d640b5804a80d7291451f8a33147a27742ea865f01a2158413587750b35004e0038a3100260d7a02cca39079900960a887590226054a009ca4500b2001c518823f0332004c51c8a3f06460ee413d81c1110e0e140fd860d06c2009452086e8804b291451c828514661cec4fc87e513b60f0c345837b07da150441d85770835007e51f8024802f05b4488801f011a005a034c18d00c312442498214809703e40258e6d05aa0f42004cd8b001101660038c71002628c451c806100d6001c51884471472004c51f8007146228cc6c58d9f17ce0bcc65e80b918e208ec1b380611a02251451a827b103633542d1840103be0cd4247822f1c3a1d6413885e50ca60c045fe83311be601643518dfb00b6321420c80b100d101ae6ef8a33146a2f9c51c8a3f04f6206c65e823b19aa168c680840105e602e41b38945084611242478d9f03be08bc70e875904e2194c1808bfd066237cc02c86a31bf605b41228c85083239b406d40699cda04f202dccd5146a09141a581d080b300e451c80f91cda0de2012c00714620dc45208a33007227742ea87e50e1a1cec4fc8a45050a272444b88950b860ae437c82e904d5004e5198a3d13ba17540038a310fca291451f8013110a0d8c10d80d10ac21e743ba80ea802729144c68007146228f433f8a3313ba00944fc873b06e2179c52083ef0fa2004a012c269000e28c42238a3f1c3a01646f98be718e208ec519881b05e632f405c836701460fd40058a3d1b1613d41aa8ddd0ca62ff40af8423064a367c2f280391472016c72e872700d239b402f8e7f004a3a02009c01302de0f641934025891625b418a86c7122216dc0124069948a0fba02dc0071462111c51f8e1d148a01646f98be718e208ec519881b05e632f405c836701460fd40058a3d1b1613d41aa8ddd0ca62ff40af8423064a33541808a351b3e205c4c680390baa1f9451c85cb083e117c68083350eb209c403489ab00b629141f7405b9cda15b40c284bb06221bcc02d8c8480d300e451e80d91b3e179470e89dd1bba37cc51c89cf098a27c41068dfb00d229141f740699cda03e40c286a30976381c1c6808b08d5016e1de88d880b337cc5f3800718e208ec519881b05e632f405c836701460fd40058a31147a362c27a83551bba194c5fe815f08460c9466a8a351b3e205c2ea80391472290472d83690b961c9c68083350eb205fc09e81511cda054c20c8111190a124418881bf02d500963ac88fb01f1)))) (q (q (ReplayFast.packedGroup 6 0x37746cf8a330bd203dc21180970bca111c2cf88f3131a211423689f713ba223c047834d1c3a0eb43938d010012016c2918793049a1a8c0b580a50095001e0018a3b131a28e431d87d10e4639b451e8a3313ca0da46c58d9f197a2f9c3298bfd009e24e466a85a305e602e41b38c85008e0ca400584f506aa2114479832d0bd210cc2ea8ddd13ee223c0b280990ada023c21185e50276065404b8a3f1c3a165c48887930eb209c40038003147218ec51d82230b3e23cc52281eb00ae033424e83dc800f004c72d84271242090c16e4005800e290472e8003147a10cc6c58be705e632f405c865317fa013c1b3800b09ea28ec49c8cd50b463214023832906aa37746cf8a330bd200146388a31016e108c04b85e50b3e23cc4c6884508da0cb44fb89dd111e023c1a683ad1c3a340439380170012148c3c9824d0d4605ac1cb804a800f00145188a3d00060e1c0d58a3d14662794522805700ed001651e8a33000e001451940079482000c52289f7111e0a141d087a8800b000c2f48a3d070e07ac4f28a45031628fc51d859f131a114444786b500ae1d1c1ec8305019a1d7a001c00500060162002c015000e00145194007946e001c00f8a32800f28d400d8a35000628dc5228007147628e40168018803700745184015947a000c01c8015003627e4011874f0fee00840178003000e28ec026402f94621f7417581a303861844307829d146627741954023803628dc00f8a328043006c519801f947a27e44ee873b0006291401c8a3f04360a144e4401b800e28ec51a8015148a006c028835e803b28fc51e80071476000c1f08a45146e0064128838301a2086c0d082af00d628cc2ea80ec803728c400a8003000e28ec0264019947e197c14a809a802b28f401c8a4113b223fc0018a3f002a006400a803913f228fc51e8a4111fe000c10d82d71465006651b874f0fee0fa444b88950386157406987d7146500560038da1147228ec21b8be702120bcc00a8cff00ca1404642805d0cf2251451b8cd5146a387451f8a4106d2396c6ee8a3d000600e46f98a45146632f403c85d50b46172c5188c73030e046c736810b08460c94393851702a2054c088849110921d642db81551c0e38241c986c71bf623a4432883501e2244200aca3d002a001c51d80030069005600380751475004e424817f00c1000e5198a39148a001c51d8039147e0f4c00184dd0f4a28f414289dd002627e439d80c713921e4444a83b10a520f2c167835d1461004e51980071476000c0028a37148a13740038a3b14721e9440780748007387451f8be705e62ff4329804f062632f41b38a331472001c51d84371b4200e46f98a45190a000c39d80690f4a004c40186a1146600e4011873b13f2001c51d8a3f07a628e452287a500761f4451e89dd0baa27243c88675076214a406b80d507961dbc0b78101071204ec02081b2802728f46ee801f146231c42ea81cd0eca00fc4a287e5088e362c5208e5d0a0200842fd82b105de03a411e88eb07de03740ab8dfb09ce39b42db85250e4e09343518036800732141968e1d147e2f9c1798bfd0ca6013c1898cbd06ce28cc0918a39000e28ec21b8da1007237cc51a8cd50b46005419482650336000c0a28835115a004c6388c730fca1e9451e8ddd003e17540108423064a12ec6c5896501ba021c11e84e70a4a1d646fd85f9031209c4017801b1cda39fc2224013800e36845f38bfd0ca6013c65e8cd50b460bcc1898367190a0cb400a8329146a000c41a88ad03be1c0400e8019024609940cd8e1d147228ec21b8df3094a24642038157002633546428a35000620d438080548027290472e869f0e4e387451f865317fa28e40038a3b086e00e46f98a4517ce1e941f78a3d1bba007c73689110a2e37ec0aa80a70eb2004a034ca39148a001c51d8039146e0a343d286cb0d9a28f4142866d059901561b48df3000e36845f38bfd0ca6013c65e85a305e60c4c1b3832d002a0ca445681df024609940cd8a39147610dc2528919080e055c70e8a3f0f4a28f46ee801f1222099c6fd84e702aa029c0e782710036362c0bc401b831a291401c8189092600bc0a98e6d02220fbc04e400397ce0bcc5fe8653009e0c4c65e8367024633542d18c85065a00541948265000e066c51a8e1d147e28cc51c8a3b086e368401c8df3148a000c3f282a506be1e9451e8ddd003e17540a68d8b0846179419289111bf605543ac8271004201545198007147628e41af87a5147a28fc00f8ddd054a28d4034801b00e101a61b48a3f0fca00e40038a3b14721e9451e85d50042377470e8df3117e083c35184bb12ca139c292818900d101565208e5d07de39b44248055003601c202ac8bf041e1a8c25d802f12ca20fa00dca39000e28ec1838a3d0baa277451f807d067a006a010c58711b20b4415c401b94722914260837d11ea0a0c121400397ce0bcc5fe8653009e0c4c65e8367024633542d18c85065a00541948265000e066c70e8a3f146628e451d84371b4200e46f98a45146231cc07b87a5147a37742118325003e0edc48c89111bf60554053875904e2015451c8007147628c400d8a3317ce2ff43d28a3d0ca6368451f801f18e6387466a8ddd190a37cc21b80f7197a0cb400a83b7123224446fd80a7009e168c179831306ce0ca421181550eb2048c132819b064a) (q (ReplayFast.packedGroup 6 0x3541bf4007800a28cc5228a39147e070400387050015001e0028a390f4a001a005c01101a21a1400540079466001c3f280051472291451f81c10772175400784b705021d2c15c826b01ae110a007c003001e27dc4478a3b108a023c003867f146627743f280051472291451f81c10772175452081430ed20dc434588ff03aa28d41d58503012a0d9400a83650006211451c8a450316203c36b86dd0ade11343d08541055a183424d4015802a07a4342827504a900561b2800313ee223c51d8845011e28cc3f285d5000a11942268541064603f2007c005147228fc52281c11206035c1bf4007800a001c3d28a38800f000c518800713ee28cc522818b1472130451f87d1075e28d40c881d5111e277419580050382175451d884511e615bc047800f0cf616cc3c083bd0ef6035c04c809f021a20b2007c0031462001c4fb888f147621140478be717fa194c65e8c7301ea28cc4ee8a45031628e42608a3f0fa20cfc0c887b9075e3354180831f05e602e40278367128a367c0ef856f11e600fc0968a35000a0ee470e8c850b3e0edc236863b101e24640fc8d8b022e113473686b705b6101407d81d101260e9c5208e5b0eb2097c1b48012800f28e40028a3f019a240a002ca33000a001c51e8a45147e034400581a1033e0a4a005c003148a0a143ba8190800f1ccc002ca3d14660014003800b148a137451c8a3313ba06642ea8003101e0a140b881411462290428181f50cfe155c1c48829026d002e0018a3d111e27744fb8a450332175451d8845011e28fc0058a45033228e431d8a451472130400189f7147a223c51d8845011e23cc4ee85d5050a046420d8191075e07140ea867b146a03ec1de877b013e0a5c09d812108e9002e1428a3103220ebc19587e503aa28d41de85b30156035c06a800b1482190c2a0844d0281002e5228442800f001c51f4009947a000c1c48008800f28e45228005033228f451980030bd2001c15583eb0581001e0018a3d111e000c0028a33147628f44118a4113ca1e2c4118a41148a06641a4859f131a000c01480cd0fa217fc39188b0800b000c51e8015111e28cc4ee89f7000e39745208c85065a2f9c1798cbd0172194c5fe804f06ce10cc6ee800b148a38742988e6d0032111c6c580a307ea13d41aa801b17ce194c5fe804f146632f4642832d0032111c05182f301720d9c1fa800b147a362c27a8355000e290451c8005148a28fc2988e6d1c3a000c00a888f13ba27dc72e85e9086637740c5800f101e1f440b0808b0e9a158c26c833f075e0cac15b833303aa1ee466a80430472041c0238341042203a425d8097047a1c9c3c98024803731c411b80e9012e1c9c3e88563067e0ebc09387b919aa0ac411e87930eb203e400986a31cfe3a04291848908b100660038a41147200145228a3f0a6239b470e8003147a00544478a3313ba27dc72e8437190a0cb42f48be70ca62ff402784331bba0bcc65e80b9146231cc0c5800f101e1f440b0808b0e9a158c26c833f075e0cac15b833303aa049c3dc8cd5083a010c11c803f084a011c096834104220edc1ac8993012e1c9c00987590f262444135829900f50056522800714820fda004c7630029001e6ee80031466362c5f382f3197a02e43298bfd009e0d9c51e800714620dc4642832d088e0ea4638823701d210cc18e8cd50bd217543f2841300120e1c3dc8245047a1e4c4f2888f0f1619fc00584f506aa025c51f8e1d0eb209c400c8e6d01f21a8c291820b011a02ac37940199c3a28fc0018a3d13ca223c3c5844114621f942ea845f06d229142198ddd023a396c0bf8781089e114c0a8815d02a605dc088849102d61a8c291896504d602342cf82c908f100260028007148a28cc51887e5147a279451c800313ee23fc0048081010a256c38e869710421b8c2bb84030dea03bc0984009947a2794022400797ce0bcc65e80b90ca62ff402783670016000c5198d8b09ea28f40028c85065a10cc6ee8007000a0314004400788821da4680873b128a041c66a835501d2011c04b8003147200ec3e8863b0e4628f43b489e513ee049c1c4873b19aa07542208d011b1610dc2f4865317fa37745f38a3f0032244411e85e5076e368463980070121006670e8a3f147a000c3b4874703aa223c2208a390c7639b4522818b06d210cc2ea87930eb209c40d780130ef6396c213808d06e9005614b82028013000c0028a3d147e0e1c066831a800f000c1b58869072100165198003190a2f9c1798cbd0172194c5fe804f06ce002c51d89391b16335427a80470b460ca41aa8005002a000c0028d8b1b3e32f45f3865317fa013c51d893919aa168c17980b906ce32140238329001613d41aa8a330bd228f421985d51bba001c5188c710fca111c20980f70f72108c2f2800900b6025c2918793049a09c45198a3d0baa28c43f280030826291421989bd1c3a1a8c07c804b1cda05ac72d83ee802b290472e8015148a000c51d859f11e62634422846d1b16367c2f48a3d086617546ee8a39031618ec1d08e6d0fa20a9c0c8869713ee27744478b1303aa1ee4093808f063e014c1638a3f1c3a06542f280970b2e1a4439389110ef61e4c23b87590796004c05082dc802b28c46388003147a10cc6c58be705e632f405c865317fa013c1b3800b09ea28ec49c8cd50b463214023832906aa) (ReplayFast.packedGroup 5 0x13044f282e50012006c207401794820fda004ca3d011201fc04280030c9600241368288802b000c51c860b0e0a1e1c18783028003003c522800114820fda000c0170026003c0028a370fae003451e85d505ca28fc00a8019003600041a18197003900560098a39001e1c6452284c10006005400f87d101de1c8a00fc0050519007634183cb0e29006e51f8a39148a0ecc14d857d10b10066001860b0105005600b8a3f07a6005200bca390f49004e0028012802b28f44f28a3f001e000c09d82970f1620ac1a381ec802728c41af401180060214057400f94721e9400189f7147a223c4ee800f06561f42007c005146d001e0078a370ff629140088a3f000e10ec19b8a3909821d0c31682330c3201242ba80e08023003c51b8a3914621afc3ea8a3f001e28dc3fd82cb0c5900365228410800f291412d8a39001a005c073800f146e00cc51d859f04ae263451f83c10ff6005451884c1007a0b646428bfd18e6265403380df01e627743a180131c3a00c46c58cff07620be4187806d017a03043c780b5120a1b3c36683fd068a04d423283df0cda064422189451cda01cc1f48a411cb60d5400881ad000d005e51c8a3f07820be405e80c106fd004e51f83c1001e28dc30c82f8801b29140078a37002628f43fd8a3907920054518803d0d720e3c13a83c9001e28dc3fd8015146200341188128802b28fc0078a370d7e1f5416582f8802729140098a39147a0f240078a37147e09e407380bd0c320ec418783d5079e004651d800f146e00cc2cf87fb0196263451c83c9140e2814008810f1462144c01e84c10d721ff4520838f050609d447f89db034e1e3c2ad812909061cf403786b3072a139421c82d28027003c0da40119472003c51b8a3f04f202f430c87fb021e28c412e827508c1003e51f80c30c5a28e2003cddd147628f46f9805f1cfe3a044ae4005800e00143d28a38800f00140038a39147e291437c83fb0e9a221a005ca39148a28fc0e083b90a7e110a003ca3b0006002c4fb8005146628e452088ff000e0b5c23f8591147d001e0088cd5146a002c5208a3313b6396c70e800f000e23fc51d800313ee29144c682230e461adc137859f0ada1c2c45583bd016625ea003ce6d11fe0da451d800313ee2634391856d000d003e51f800b11fe28cc4ed800313ee00145228a3901a211fc0a189c9044e1dd2003c40b197a2f9c08485a305e602e41b38c851b3e28ec0038ddf000a28cc0018bfd11620bdc1968d0106520c7c6c5848f102e108c2f2834f0e4e004c3ac83a7001e05b45188c73076d004600283791471003e6cf84010bca005a005ca45147e001451c890301ae))) (q (ReplayFast.packedGroup 3 0xc52286830f22050c52083ee8017004c51e800b147a28e40078281148a12dc0008a3b0f5e000c4798a3f07721d0c4fb88450fa226342b386e50b3e0d4c3538a0506dd002e5188a39148a13040018001147623cc51f83b90e861f5c0088a410502002c4c68019022a167c40486a705fe04ea009ca3d14720f32008ca390006002417d874302861e4444d827900c60a42007c003001228f451c8a4102861e4413c806306bd00260028008801b2634001800d11621fec013400d800623cc00840098002000c52280570e8600aa000c001000a28da000c60b001e291400b8001001e004c51c8015147a291400687d70b9e) (q (ReplayFast.packedGroup 2 0x1451b4001948a000c00489f70e860004220888f13ba29042b14001801628f4004800f001600440018001147623cc51f8a39147a0ee45228013096e0a044c6859f0d4e0032009c00300120bec51e8a391482050c3c8889b04f2154c031828c802328c451c8a45098204d431d81e90519003e51f8a390772) (ReplayFast.packedGroup 0 0x28cc00380010c16001451b40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800400100000008000a000000004000008008004000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800400100000008000a000000004000008008004000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800400100000008000a000000004000008008004000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 87, 99, 122, 157, 159, 175, 204, 218, 231, 234, 243] 0x804800400100000008000a000000004000008008004000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
