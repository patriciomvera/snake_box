import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2e45b897)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xea1a432825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622bc4782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469895)) (.fork (leaf 0xfa1b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xd219c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de33c5786f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ea1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10e1d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1161bf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1181dd)) (.fork (leaf 0xf21d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c151) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x11218f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0x10a16f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x73066)) (.fork (leaf 0x1171a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023fc7e881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1722644a889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13625c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d86d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc53837)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea19422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1171b9)) (.fork (leaf 0x1021842c851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10116f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5d03a)) (.fork (leaf 0x10f1a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x11b806))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4768d1)) (.fork (leaf 0x114197) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8d1)) (.fork (leaf 0x10a175) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61d439833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x11218d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x12581a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x133836))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2b45282d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1131a7) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2e45b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220438841) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x104139) (leaf 0x1161ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1141b9)) (.fork (leaf 0x1021842f851) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e29c4782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1da1b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844e821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778d1)) (.fork (leaf 0x110197) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1141df)) (.fork (leaf 0x103175) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21c434867) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1101b1) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e434859) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e18d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45288d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x10d1a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x17e2ec578ab)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101f7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1121bf)) (.fork (leaf 0x1ca1d432825) (leaf 0x122894))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10e1dd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x104151) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10218428821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10d18f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x10716f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x6d05a)) (.fork (leaf 0x1131a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11719b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 44 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c629451883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15222414809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10c17b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10d1e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc48831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2744a893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3b86f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x102139) (leaf 0x1121ed)) (.fork (leaf 0x16a2744c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10aa13) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5702e)) (.fork (leaf 0x1ca2d452825) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba35469855)) (.fork (leaf 0xda1942682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10d1df)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61dc3a873) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2a81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c53867)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1141f7)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11318f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x10c16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x79072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a473869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xde19c31847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4568a5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a625c49883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0xf61dc39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac568ab)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21742d84d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ca1d432845) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2744a815) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1181e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3646b897)) (.fork (leaf 0x10616f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1111a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f19b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x106a0b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c23827) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4768b1)) (.fork (leaf 0x115197) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x12e25449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d452895) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ea1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c457891) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x11518d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x85)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12589a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1de39c678c7)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1181ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1161b9)) (.fork (leaf 0x1021842e821) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x108133) (leaf 0x10e1e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x10e1a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768e9)) (.fork (leaf 0x111197) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x108175) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c48821) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3ac658ab)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a473869)) (.fork (leaf 0x10f18d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c470881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xee19c31827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x15a2944682d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1101a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x1021f43a83d) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1111f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1141bf)) (.fork (leaf 0x1ca19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1151dd)) (.fork (leaf 0xf21d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x11018f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c69857)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x72064)) (.fork (leaf 0x1161a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19231c62889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43a869) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1c619c31823) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d875) (leaf 0x114621440))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2dc578a7)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xde1a433863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10f1e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b454831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x87)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xea1a432845) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1ed)) (.fork (leaf 0x1aa2744a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x420740c815)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbee1e883cd03710bde1098b4285eb23dc5fd88fa85e72b5456c83a685e327444e981b685db25ac17642ef82fe24f4176c96f03750bae050826485d316ec2c142e59226245c0db417f969624e40bf893c85c7166c3f942df86e20ddc0dc42d99fba3fb2115c22b1c650b5e1158e3085ab08ac71742d3845638b2168c22b1c55074e0e98d46857b074c6a242bb83a6350a15bc1d31a810ad60e98d3e83cf079c69c42b383ce34da158c1e71a690abe0f38d32855b079c69841eb83d6346a155c1eb1a310aa60f58d16854f07ac68a42a583d6344a151c00b1a150a4e0fe8cb4851707f4659428783fa32c2142c1fd195d0a0e0f48c9283df07bc641428183de32020fbc1f718e907fe0fb8c7283b331940ff81d918ad098e0ff8c5284bf2cec45b425b96761d1212ccb3f0c95095e59d863284ab2cf4178418f967a063a047cb39011d094620c8b4c849f0b4445a8b4e849b2d4457a824991962862121c0a7087a0482116ce47119a3922115ce27000238a2114c20f1685009e0908027024d089e4ea89d7036d00ae1a0802b069107e66458c8d03db1a2c5a241eb9a1e070468841e79a5a34bc0c4c1890ed22d420c4cb4303122d1c3b58b5083af34745ce8d1e83a734ec0e28d3c83a31b0c5a441cf99f633e46678b9681ef040c672400b801633d46728111001607ec0fe8cf501ee329465a8cc7001607f40f48cf501ee33dc66e8cdf199e330c65982271945044665c8b95197503de6728c9b17123272005c22901ee07f465b81fb195207e464c81ef191204440e881d303ae079c0e7800b1fd63fa460c400b8016309a0e7c1cf1869079e0f58c3e83af079c62641d383ae31720e8c1d118d904460f68c7a81ef07f40fd81e903de07dc6658ccd197232ec65a8ca5194e326c64a8c8318ea04440ec81d318aa315c6288c4501ee310a088cc650222317a114c1fd03f607a46708ce3199e086c6638cb5194e089e6498c8b1706323210dcccf19722e4465d41ff83fe31040de8c4283ff074c62241fd9956070c65641fb83d207e464b41e983f607f40f481d903a6319c6348c6118aa315c6288c4501ea310a0fec1f718ed07ee0f78c8483f307e40fb81ed18f107e60f78c8683ef31bc0018c7083df31f40df8c7e83db07440f48c6a83a3075c0e88c5a83af079c0eb8c4a83cf07ac0f38c3c83d707ac0f68fe91fce305a0f6c00b184907ae0e78c3283d307440ec8c5883a3075c0e88c4883af079c0eb8c3a83cf079c0f48fe71fca30520f4c00b1845079e0e78c3083b307440e98c4683a3075c0e88c3883af075c0ec8fe51fc6304a0ecc00b1841075e0e78c2e83a7074461b81d303ae3f847ef8c0e83af002c60e41d3839e30aa0e8c1d103a63f8c7f08c1083a7002c60f41d1985a073e59e8c2880172ce460d400980122f4c00541cd80122f4400541cb80122f3c00541c980122f3400541c780122f1c005400780122ebc0054005800a2dbc00341c5800a2db400341c3800a2dac0034003800a2da4003400180022d9c00141c180022d9400141bf80022d8c00141bd80022d8400141bb967e2cec5ad41b9967a2ce45ac41b796762cfc5ab41b596722cf45aa41b3965a002a0d8cb2700150696591800a83472c6c00541a19632002a0cfcb1700150676555800a83372aa40054199954e002a0cbc9b5001506564d9800a832726bc005418d9352002a0c5c8dd000d061e46d8006830b2364003418391ae001a0bfc8d5000d05f6469800682f323440034177919e001a0b9c8a9000505c6453800282df22840014169913a000a0b2c8990015058e44b800a82bf2254005415d8f12001a0adc787000d05663c2800682af1e0c00341558f02001a0a9c77f000d05463bd8006829f1adc003414d8d6a001a0a5c6b3000d05263588006826f1abc00341358d5a001a099c675000504763398002823719bc00141198cd2001a08bc667000d044e3328006821f198c003410d8cc2001a085c65f000d042632e8006820f196c00341058cb2001a07ec657000d03ee313800281f3189400140f78c42000a07ac61f000503ce003861d000903c6003861b000903be00386190009039e00386170009039600386150009038e00386130009038600186110001037e001860f00010356001860d00010346001860b0001033600186090001030e0018607000103062fe8008817f17ec00440bd8baa002205dc5cf001102e62e68008816f156c00440b58ab20022059c557001102c62aa8008815f112c00440ad861a0012055c30b000902661848004812f0c14002408d86060012045c3010009022617f8004810f0bf4002408585f6001203fc2b5000101ee157800080f30aa40044077854e002203ac1a5000901ce0d1800480df0684002406d833e0012035c199000901a60cb800480cf0654002406582be0002031c0bd0009018605d800480bf02e4002405d816e001202dc0b500090166059800480af02c40024049815e0012022c0ad0009010e0558004807f01d4000403980de0012018c06d000900b60358004805701a4002402980ca0012013c05f0009009602e8004804700ac0004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0xeb45a5407d837e01f2280c1bd005d085610a8b428937126c5a7449189222d3a24bc497169d126624c8b4e834f07140d3421184222d0a038c00300e113fe0e0873084d309a45a3426b84d62d1a133c267168d09b61368b4689e328145a744ef940e2d3a276c1cd165513ae5618b5289d32b1c5a944e780122cba272cabf16a5138e42c8b4889c31fcc5a244df958a2d4a26ecac116a513262c28b52855306fc33b428790b62d220fbc853169104460048602818f0aa40638d03039e33e467d8d050e2633946748cd503ee32e40e88cba818f13241438ce50222132406381f719ae32f4142847d03f20a040ff848f04c6313c5ba8c508223333c66a811103ed031e65c80c71975136e5a4885517ea215a26ccb5315ee103226bc0d3019e06d226ac8650d121b82269cb4302f6087410c44d18532013409044cf9afa1f5c6bf43b185f60ec222ec45d036913364bb897d16bd123e2478c62850f0a1c676431d863a3ec2265c31d1f5d13261438cee83f307e4647447d88fa327a263ca8914d513165a380a705320992261cb450d0e13065a2882b0fed12fe5458a6d033623e225ecf8b152a3e321bcce9906f23a6a25dcdcf105e374225ccee912e23baa25bc027037102361a0808d068512d63ee823b037612ce00281b8896338341458e0a895f37746ef8dcf1ba2370c5d68dba895b20745a344ab969a0ff45c784048953220442944a786922dcc1a244a594ee1192251cb4b05f612865a5840f075d085e10b8b42893f2b3c5668b5e892b2a641dbc3e914c50a8e5a782cd0b2e124a14fc537035a1452145cb49053e22145a1428396861d941db421b8f561eb40db41fd837a18aa0fdc7a70f3e06da0f5cb450ff62fb43fb41e9968a2b4c0f3c7390fe5075e5a3875d1052207a0e9c125170e04aa07bc3cf07962d72005c1d7092a074c0f381ef1a5607ac1458283001607a40fd81fd1a1633e46868cb9043603dc65d8cfb191a1b3a07bcc93194e03dc65c8cf901fe326a07bccb5194632cc6648cdd01ee33c2141c28319860a8c0e78cd885170a8c0e7828b19ba33cc0058d0c892b120c6aa41d79ace359424a81d71aad12560f78d2705660af4155c4831aa507be1558495050e33cc0f7828b19bd1256684828719da33946838cfb173233e2143c1ef19b6336410d81f783b232fa0f7c1d9050633120ecc287092a127c0f781f7091e076224fc1f91921125623e8ca0891f317c02a8c60891b38640038e1a891339540028e56890f3c7c2208f1c87ff3e042948f82863b0c747d683ef1f550c765a7831d1f5a0ffc7d5431d863a2d4a242cfcd039a3f3a149cfd500123f5a145c28319920a4c23e81fb19490a0e145848503f20a0a242c47d1945120e6a48b490f5e352a116c22d16a109961328b4689032d1c3b2887b104511fe5a18221008e0bda23ecc9b0152327223cccf919f61c8c38e81ba860b3a4c7538ea91d323a6c7468bc31d09084e5a3876510f60c12107cb43041e019c1094477837611be0e181b888db0ffc557858a88cf0004233446b92122d7a234c8f311fa18fc22a81bb12022d7a22ac8ff08a9119e16182b888cb29ac5ff8a6488c71a0c3fe44198ff22d121cbc419081e0e5c37044579eca13c47b34455920a06ea229c3f5064511465a7818702fa2802227c91b0cfe19da226c18901522064132444b85fe06da224c685037e246c3478324888f2d3c5018bf71409111649b8b4a887f1fc45a2442f87120dfc0dc442b8a5200aa213c09f037110967748eeb06b225fc5a5441d90e206c4186418f968e09ac1328069031d10365a98abf18062b1a137c26f168d0ffe2cc83ef169d0fee2c48b5287f32d4c57a89c9157d02261de808907850fde4e089c3036d0fd620b8b4c87df2b845a243ed8e1a06ea1f5c34900562d3c24d8493015601b40dc43e991c2238c0db40558c9201545a143e788e611c40da43e5969624f45fb893e87a724e45a543d18e3e1c845af43bf945a28a45138a2b03761c6438d8b5e87773d945178f66877325ec4c081ba876f1f2c5a1427f9b9e09fc6e843b38e4a1c9c5af43ab9f6617247da431d9f563eb418e8ad716950e965a4887d10ad0e8e435885487432e7c10a439f96a22304194839d946228d45af439b939a272c0db43978d0a2d2a1cacd831b2d0e4e387871106610bc65a8876305e10e364a08b4a870323240db437d886a2d321bdc4f716b90bc65a88af705e20d9650e8bfb14410d8e3b08a1886c33e540e48f9686b33ba41e98eea86af3d947b38a39147606ea1a8cebb1da1071e79481c71e550cd67db8334869f0ff45a6434d904a2d1a19ccb51118e05bc197431b86363f0219ac31b1f7d0c861908b4a866728a45138b5e86031e343b0830086632bbc5728b5e865f287c5a8432d90522092195caef110e2cba194cb511436303450f43278f3229aa192c6bb0ced0c8e1ff8b4c86430eac5da83ac863f2d0c29b82f6863b3eac2d08fac86373eec0e58fbc862b247c18a43198f3229aa18bc9c914d904ce09981b6849b2d444e4824c862b24740db421984322d0a189c14b02ae06ea188c3fd16990c3e4638a18861b1b745f186da861723345a84309918a23ca183c497176a126213bcdcf04ee3742177c2ef16950c165a38af710390c0e0e585da8603070439b873085ff2d0c3b087ca85fb070439b87950e61) (ReplayFast.packedGroup 6 0x2a64531466186862ecc1a3432d968e1d74196465f8e7e06ea0a7cb4b0d0e15b40a785088cbb0d345f8856089cb16ec2e484e48cb728ac51681ba8cb30a2c29c445d96962d3c1668493093601b4251426f968e09b45c5826e87432d0c1d082f688b7116c22e465781521a6c1e0465585820ae2019c033019606ac280465382d6078a327c241047e06d2325c0350b41192643c885f0a7118fe10e822105f518ee16181b502ce118411f8161830205820edc1db174a077231ac21d044206e22d0c2cd0a460d021f7c3ef0b422d3a319cb4702f609ec134462b807608840f044a58f321292314c6c50551189e4e289c7036d1896462855a8c473bdc77c83591dba3afc76446219e8a3d5a169cf391e2a0b4a30fceef1e0118761688ede8c373b1476f46199d8a3b6230bce9f1d6518561168e888b7339d4744448d9cea3a3a244c48d091116de6ea8de88b6337546f745af890636fa2d5cda91b7d16a66d48dc4856b0ad46cb45a79ab635d20dec1bd1add16966ad8d6e896312c42dc8ef089630b442db8eda85a30b442d88ec685a30abc2d78eb4855f0a042d58ea0850308b42588e8a845b08b414082af05a238f2116c22d1ced0a062d182810b5238022d1c59b0b4e37aa2cdc5990b4a375a2ccc4830b463702241c4830b3636aa241c2b50b32366215ac2a509063612152c1bd056a35c20dec2ad054a3572017c1bd009e00ba23bc44113410dfe1c48903121a0dfc23b44b58fb208cc25a46138f3a26f40e087610e721cc2178c0d5019a0bc2308c8930ea1183e4d386aa8c1b269c31d460b95461de2304cb11161d17a658888b88b972c443a545c796221a9a2a7cb21149115365908776890b2c843274443963e291a1ffcb1f0e8d0a8658f8a7e85230a84148438f88860e3a17cc44305f1024e221809286c3153c2a641918b960642147c5e9051d07660ec85c683ff076467481ff090a3402156c1d9055a0ffc675431d86c20c722e1c3610b8516f62de85c28c0f3d8c7b946059ec23dca301cf631ee118067b08f708bff3cfc7a845fd9e7e3d3a2fdcf0d05ad17e67738efc8bef3b9477e45f59dce3bea2f9cee51df517c675d8ed28bdf3af476845ed9d2a3aaa2f5ce971d55179e74b8eac8bb70aec740422b9bea08aa2eccdf70455175e6e68de08bab372c6f045d39b9a378a2e8cd9f1b69173e6d08db68017002c6c845cd8016363a2e3cce9055907662e381d91981171e65e8cd685273f1414942bd9f860a4a159cfc51f910aae7e18fc8818f031c6bc4263818e35da005c0c7001635ea0f7c2631abd031e2e382ab057a0acc06381ef1a51171e1318d628b8b098c6b042939f8e0a4a18dcfb906350c767d4831c8b873e9c18e44cb9f4a132a2dfcfa309950d867bf83608b7b3df41b0448f9ef6123a243cf79091d11f67bb847c85af3c6c16b42d59e320b520e3cf17038e121c79141c7838e3cba2dcced70b6f3b0c2d8ceb10b5f3a742d5ce87096308b473942bb9c8a0aea15bce43056d0ac671f82b0891338ec157422d85a212c42448e39045a392a244c4891cb112c67318e668457382411542a79c0e0a9a142ce03050912366ff828085a316a4168848d1bfa12c4707448d891a38722d4cde70b4f374c2d2cdbd0b47369c2cdcd950b333604241cd6d056b0a946ac42ad99fe07fa152c48509060ad41568d2119fa0a92241c4831a99121667383ff997a334a0fccc5103f10b6662781f885270b6414984851fa50a4e1498fda85b30b641ff84851fa10ffe1498fd886c30d847c983ff1f110d861b08f9c891f123c7c883ff1f0d123e1b08f9a88fb11f47c783ff1f0911f61b08f9885af0b5c2438f2685af071c79942d585aa121c79242d5838e3cc2169c2d3090e3c82169c1c71e590aee15d82d3045a394a169c4891cc10aee7318e6e856f0adc15d822d1ca10aee2448e5e856f398c73642b185620adc1168e4e856f122472e42b19cc639aa157c2af056208b472642b18912396a157ce631cd108ae11582af0962385a157c48d1c490a9e16b82a709623852153c48d1c450a1616a82850962384a142c48d1c410a06169828109623842140c48d1c3d098e13182bb018e34941584263890635420ffc1ff056e0abc1538d2283ff120c6a741f9850a11f40fc828103fe098c24745958e862d12235c9c70e7213fa234cf1304a23c4222ac827105620b44148469118206ec31f88f708aa11aa2c8c1bf0cf619da227cb4d086a0ff21e8cb5110061ffc50c4397882e0e5a1dfc1bf089d0cae5138a2907a20efa192c1bf06490026004832a8b1b0a2c44542e985d22d4a2c5c3c7170e0f022c4c6df17ba1b922c3cb450ff62f7c3fc4307860e2d3a180c9d30601160e2c18b528b0b162c5a9457990462d1a2b7c81f168d15b63fb8b448acf1fd45a245638ff62d122b0c821168d001e003889a8abf1f3c5a1455d8fa22d0a1d3c3a71695156e00088aa83930724556455994022d3a2abca1b16a115565118b508aa728745a841cb83962c722a2c00511bd14fe50c8b508a7b28845a841cd839a17e2202c405169914ee2018b4c880310045a6453990ae2d22299c855169114be0e186b88a5b24fc5a5451f92762d2a28ec189167e1dca15cc001057114460548b3f0d41143e0548b3f0d45142649e8b4a8927124c5a74161838205821d4c3a916950ebe1d78b4a875b))) (q (ReplayFast.packedGroup 6 0x18b622f8461036907f631681fc8dcf035406686e68253049c5bc81288fc317ec2fe47df87762d423edc2a5056a0e541128d688257049c5bd812a8faf3bcc3e9c74b1e0a071a134c269168d1b8e3708bd50dc51f4667d813d19f11bce5a78f411e8e3d7c30385bd06361bec19a85bf0de6121a3e7c3691d090e1e74c83871d351f361fb88b10ab50e0e74d83831d311f2e74c8bc31d35187e30f82d28f933d2438a47c5969214e426d828b10fa2d0c02981228f832d2443a88610a711eee3d589cd14c507960f28b7703c507de5a481f717ca138a167c2cf16891ece3cf8a93139a29aa3d8c69d0ced092654882488f5f0b9433c47a7813206e23d2cb471b7212ec3d0cdc31bb11e6e24386918e8e1a423c8c27f04ee2d72257cddf095e36e46e1462f8c8a1e4431781fc86f73d947b3845706f51e5e6e787351ba108e61a28bb1068508d611a823916b91dee27c8b51037228e43bd47959dee3db47848f5d05aa1e3e3a38f4a8f1b0b841e3478b8d0a06ea3c4c121171a048a2c5c30b0b150ea65a583af17020ea2333c0d10186199c5a44787814e0f0a3c2c8650d121b72333c8630cce14ca3c1cad515951e0657b8aca8eff000c1ee81b88efb2b5427042138152029c109477b800606ea3bccb4f059a0faa3bbc8c90ab51dd65698aca842b2d0c10a8b79042d1dce4328b448ee31d9c0a4476f851621ec5a380a704c91db64dc8af515951d664dc87588ed7136c29c828b04311da609981e08ecf218c43481de8b2b029c091416d824a0114090413382da16545a740fb81f605c4099475995ea0c5456547559d0a3a9411dce710b7108ce6be8d7f046608ec0dc4753887a029c1de43ed8e160fb2056c0ad03711d460e281ba8dfb074414346c796961b5c28f42d985b21b1a364c6bd050d11a616c84690dfa3aa475c8ea30d9107be25e8d6b1686355c11281ef1ae6361a34ac2d908d21bf434a42ab85b20aaa2fdc4690bf50b4e37e846905a511f616c847c838f11a40e345c5897a1712244c6a3091108b625e86a303f208b474742b18d460ac22cdc4bd03f2166c6f742b78d460ada2edc6a30bb5098e25e82628e9f12f40f740c7897a031a168c1f90d4612f41688ed8850312f435181f9050118560fc84bd0d4618522d7c4bd03f216ba2ccc4bd03f21662157c1f9097a1a8c1578eb2837b07e425e81bc8b4712f40fc85a28e9b07e425e859b1bd10ad625e81f905690a9625e81f905490ab625e81f90559073e25e81f9039d120e25e81f9090637122e8c00b0ba1173e00585ce8c3b12f435181f90c3916f616c85bc863b0b6418e45c385b2170a247c2d9091d121e16c84868bff1bf42ff45fd8dfa17f216ac46905a90b5e2348f0f05ad1d2e37e8f3a8e8f1bf479e47458d7e1b040db472d90ca1cb23a1cb4b059a103c1d344a989522d2239ec4af1b4636b239dca7114ea2d7a39ac83f107606ea398cb45105607aa397cb510376196c460832e8e5b22043d1885c8e57246448d81b68e532d2c17d83208e4f3a641bf8e9a8e4b297c299471f87ae0f7c5ae43fd87fa2d3238bccfb0e2633e20ffcb4b1d820d640ff44f19372196c27846f39eda3dbc1dd8f551eb10dd67b286f31ecd0dce1b9837516b9104e5a6841308051c5616c8f5f0d8a181c2e184870e130c6c2df83350df51c0610d8a628dff28bc5a845cd88620ef2005c4bd0b9a002c1128d688017098c00546fd9e6a199479b44bd9a3a12f468e816d1a3d12f65a785951a3d0b6625e8b5083f30b6402081f88df73f2c14946f9899e355a37bcabd157614fa37ac98108891bce5208a3f0375194e10e86528de32bdc4e48aca8d971b2c29e46e7836e0e6c3b182fc8ac315845a346d98e1e1c445af46d797ba0e3236ac1ed0d120c8234cc18502fa147a192c69906491b4e4658a248da32a6432388f282af13840ab856c8847108c4c38b4a8d9f00d428046cd822e043c36d46cb82f214fa255c43109551b2675b86959d9e3b8434a46c79ebe181c15586c59ede3d4c7ac46c3915a156a35dc389067d0c0e2ce830283ff3b2476e8ef283b32d142b38be90ad9073e0ec81cf03fd1ae673c8e8c844b35f41128d7e8d6f3ba41f18eea806f06e431a80370cd91ad67a38f588d67029c0904107820e2d0a2bccd7d0fba35fa2aecda51b59056e5a18b470eb215e40ad855c8d6304dc0dd43b99dd20ee477546af91ee2fe447c432982a6057419446ad9afa1f646bf42839b9e20ec6e841078eca2a4c14181070ab91a562fc86230bf63c242fe82d50d291a9e41386a68ce32d1c41486708d5713fc0db46a7905a2d7a352cee11ded1a8e71a824f1c6d00ce02880328d4302cc5ae469f94e629e45af46958c023cf415586919e963d747b642bd91962a4447e42ab8b7a121c18d85bf05560cd415e468f905606ea346cdad1b8519ee33d8bf90d17190454c88f88cf7190454c88f68cf31a04154456190561a5c2b046778cfa0aa233ac15d02aa15e21f7c4c5031214fa167cae307de2d2a0a4c4e102921062065c90b120e2d7a064c0c9019606d2127c24f059e2d2a245ca8b14e229b223dc47b09161612339c51b007a0d02134c269173e09aa338c75d0af119be54b84e68cdb077c5cd81e48cd72d2c16583cd075d19a63d0879d036d101e21a80c5080d0d961b28b508ccf1e5c3c981b68ccb273c5a846638f46) (q (ReplayFast.packedGroup 6 0x162229ac4fd0a0a2d142838865053e2d0c29a8b4710f62d34218831103a214e21c8cb4d086a24e2148c39b0ec614fa03bc6cd11e900e601c807707160a3414883908b1f266432188f28a6b2d4c283850512fe2d1434488650b1e0b3c270813309fa141c29a850b0d1221945a6867312e625e4211880d0dba01043db876900ee077222ac45511822f5c4ca88f912021a9a0acc1eb02b105f636682ed037605f4296498996a22c044db8987919615524bfcb530b0a2eac264497d886e0c424bdc17f127525e61918b93080925de211891e92eb05fc189497383a210dc1fe475b96a21d6c51688d486e720341b9468f90521a3a4b8c09b024525be34488650d7a0fb437284d512db01044b4c4230681259e5808818805f00d4069802e92c7041447c496183a214e20acc56d0b0e0b3c443404d806a01320a8cb5102a610fc0ac815111a9257e24989558266138209cc29502721fca368c9990da1252626b83108d4310d41a7415382a6057419740bb892e1a8424980bb092d19ce20b867281732d3c5a9858f0b0a02e424d42819b263abc46e82810c2e250c15747098756170c38449458b620a1226cc9c909b110ee03080310f4d044621d8110867f148c19f49438f963a121d5c3ab16a23ecc5828fb487570eac5a345cf9b2636742e744af9b9212ba4a0c28b0a7124fe5a989c909d120be417827d168d24f65a681d1086a0c42189c7eb09aa1b7408583128f531ea40d78b4292771384189856c82c3059c0b0473d968e36ec6e3873c9273135c188479b96961014128879a87f72d4c1fd858291733bcc45c42ad91ba23ec66782ac91f72d3420b88fa847300ec1bb8238926f0b34316802106811c5e77b8716926b1e3c7ae44ef969e28ac27749278b6e1222490cb4f059a165c24d491f80821b72137c06b00ea09ba48ec3c517160f1a488c8dd04661f443ed490f9b9e09ec6e8490b84fa368c6e88dad0f41241e31a88ff82d6078247dcb4d086e23de062853a91e30fa435748e98b761312472c4230809237e15688dd9972074465d48db9b5e370c44948d98e963a423cdc68908891c5e3f4879a8803031420040a5836a02941de43fb97960fea156c2ad039e1c5c67248d78f5613fa46ac32f17fa14f2469c02900620d12406c40b10191d461ee897b0ea123465a4886509b510be74c842f1d35233e75383051d323a6c44a8e7912061e5c466c2851bb237b2462ce9911771b5c74d48b98fa63d1a45bc35d068922d624685d686bf01541af88f2903b103c2d044c189822072457c167092522ae1d3805d075d22a65a5868911510a163a3828489131d1c24442a78e8e0a9a2ecc7470bb108ae3a3822a85031d1c14046158e8e1852157c747055d22a65a58ad507a50eb65a581b905f60b1c1d648a78e7e0fb23a8c7510371229616e82b8914727245488a6c914315b427086db020a0c4a348c3c30782110418588fc85b33d4c5a882bb1eba0b643038f4705563d0c1dd8f6c809b034c026850080af0f1c02b83bc89d72d4c56a891509d517be73c8e93060a179c75c85ef1d9a17cc77087e11dee18043f486910555227e39b8768913b1af4432885c9137270c3f246fb9d923b8c2fc87e10c0216f418d86fb066a16fc2438f6d1eba1e3c3f48ef70c46226625c8ed48abb377425784bb0ab91cd639a8b44912f0a0c5a248959d32243474d48939bb6368c2d5488b96a214fc60385568c433da47b583bb1e861882444cf651ece28ec42a476d95a21db2443c13309251e2e3c58b4a80db01b424d478b8f160bba442c7f909c120565a5896b1029017e02f826a8b231a4c2c8487390be21dc27148698ec613fa433c85309fa29aa42dc2cf0b2e13a242cc0a7086a0ef23a3cdfb0ff237e2063c747018e215c6b940c7818e362a42bcd7d1afe35ac5d48d6890ab3d9434c8f6690a72a445a8484f968a2b4c270484d968a2b54344813310ca1382424ca2d1696196c34282ee8acb0b3c2b284e8908b2d24420c7a303ed20f64df8b4e907302a41858963087a0ef2111c223043e2d7241bc67f055120d65af882d15b615b2419ca6d17e6298a418c435004d00ae20782cd0055209677b88238fd21e3a405cb4d0862202a410cd570b4e361c6c482251ad2169240fc2510a11202e5a6880a903b055c0dd481b9de63bd425c8ed50c3120665a88765152614fa40ac8b30d8d18be1f4862e901b10545ae480b881e1012403cf69091d175e75183790ea9174e2eb85d31b9e37446e38dbb175a36e20a4cb4515a605222ffc2e708620ef22fec1d10a6512de21a8089096d17ee2fd85fe85af0b5c2ff42b185ae17f2142c2850561098e1318d8a8e8f031c6c645ff8e8e17fa15dc7471e99071e0e38eef1e0d0ade15b86a305763a0a3fdc2b71cfd1d2e15b8e7c838f071c3a542d59e160b523fccb4510e51f3606f87cc8f5f03543d747f781c227541f4824f0ab513c62788b4e8e5b1af4396414f829e2d120b7c16f118e0ce45f885548fc7037c3f1424984922d42364cb4911021b223facb4d086214ea324c64916911dee34086288dcf038437346d7920610bc48687508d3313ec3bd418582fa2d2c0c286d70d311e4e39b879309fd023e0f6808e84bf093c12f45a78b8a169a3f9c09b024d1fc639b84e08fd33c2416a47e58e7213fa3f1c0d1122623243e6437386e60d22276cadd09d9) (ReplayFast.packedGroup 6 0x112e4c0875083f72d0c0fd844a941316ac4934a079d461c9476447d99afa35fc11981c30fb1281676a8dc70aba37c4153874b1b8637642f58e911bda3a9c14280b71cf217c4746846894071e541554a019692210643d884082b72d0c0ad8b50884f3b5476789ea85c30f1c1e182e1084d27fe6f6828493fb0e546d78dc293ef00ec1bb834493d73b842fc86230fc21fa430089e58f1e278e7ae89e19eda277e2438708828f051c5ae49dd836a276e17382b8817b16b405e83c693b302a41df49d596a226dc5f88afd13a90d1e01d8377068d275e1a48b77068d275653a8b510e760ccc576853c8b47168c24449d1817a20324e7c0cf014604824e3c62d0099271627c84fb0371270e7b286ff1ecd1f267658edd10361f2477948d38ec61f923abc09d0251159e2b685670ff2234a399c7330eae235a0b0c23f02c126d624286368de32b543784789814e1e22264c2cf099126ce4318b4493631d843c949af95ba2b6c5af49ad836e1a6e34d877a9357272457a8782935316e430b4177830605dc19749a7882e0d024d0cb5315aa13722c7c3e90b1d18965a286890c4a0bba4cdcdcf105e374217ec76105f9155e5a888c30aad044e08986da931f0fa44cd498b96921e6429948bd9d32032c74d46c3917a1b0a203c417080d259e24d8497059e25522abca390aad258e460890311e918be061862e91cb045c4b1403980722d32446cbf103b906f66b481bd16851db608586e08ebf081409041e9968a1a240f446eb8d12079e56f81e68d631a2456f861307a622c43a2462993162d42312c423064518263cf875f113500d601a86cf03e207822c1c8cb12cd14161f485048a171a7441b40398072141c33941bd837a263a282c8b11382189227ec8b10c490b76247870881b319fc34d86288073074401c8b4f0a0a13f42838b450d122b7c06c89bf018a2d24432884f02b214cc5288b5109de1ac206dc82f0371036616e8039169e2d1456f8b51136e03645a88b450d12074428284fd10a62d243b68865118214e41e8815881b300e45a78b430b0613f4282850b0a0e2d444db8b53168a2b7c34481d110a62d1c5d5823f1692219429c815902ae1384099874101b224e406d84d705720c2c0cf855514561ac216ecb4503a223420cfc73902be21945a881b3033e1634447888d0c16182428e8b0b11aa28ac19589850625036e0ab853709fa2d44429870b07da1bb437588c105ba23d206cc0db01b1160e282850716a226dc5a98b4515be214c2c185bb168e2c140ee876d968a1a240e8850509fa141c5a4886509c205640628b9311ca0c4a358c97908460c4a256c6b703720f7677483dd1dd5120648a876c82b7056c24086cb0d6212b24c7c3950df212c20eec0e701e2263a06cc0d903b9201e7b68f59100e1c223bfcee91dd61adc3bf83b8933b0394077898e864b19fc19244f1969e0394077873f09e113be5a788b309dd266e45888c70ab526563ad878b902a1e2a37ac6850de91f7645883d282f305e441447d98fb21f740dd41fd87d2045c08281fd1323231c47c463d8c7a07f610d81fd036d263e5a8865b0aaa0d94460875d037526366e78dd893172c041244977909215524b9c4350d6525b656a8b4492d3102c05d49398b12010448fc9690dc10b760ab82dd06fe006436b46158c2a185a488c1050db523765198a3716bd0a465a88291036d234e09981e2807300e45a4482991f22f5c47e47db86160ae2280c90303750d6e01a850106b60d120fcc61f03f21f261ac8ebe8f6f33e43e888d303711d1e1ce85448d17045c345462196a23d4c7ac86208df716fc19a46a1859e2b7c24940398072074428386738d422d3201ccb450d12219401c8ad50a0a13f40ac84e10ce6246c48c821b0a6519ce27e8b4d10ca1a2456a867308462d3428389788ce719cc36e89750082103c1a046a3927e2d422f7cd9312210eae75783ab0bdd12f61d586fa85b30eac16c44b19b2623743ed42d387561f220fcceaf11ba364c3a382d30d4607e425e84b11e011bce1d586f28e2b0eac38a44699d5e0eac234469587561a52155c3ab0555185e7578616845b364c46e87470459166e46e8d930b3517c675785f086a33abc1a842d19d5e23746c9874705a1185646e8d930c2916be46e8d930b5d166646e8d930b310abe46e8eaf1b260aba0dec8dd0379168e46e8d930b451d3646e8d930e990ad646e8d9305690a9646e82a4839f23740e743959b260e52241cd9311ba120a2e8cd930ba1002e6c9800b1b3e36da30eceaf1b2623743a3861c86370eac18d433587560cd2392ceaf1d6d0ba66c98d9c81db364c6cd40b79d5e3ae201cc4fd0a16141c01c80b7016a2d14432868905d22b7c27081330e8207840f180ed127214d64bb834887230fa43e642e98166141427e8497168a219434481330a0a13f4059849b059e138216ec349084619cc48f83448073141c49c84fd0a0a2d14344886502b21c9429a8b530a0a141c174897f047e0b3c2c98b4d0072074421a831080732d1443285050a0e1a2427084fd0a162d340998b450d1221940ac867312f20e44211840b08ce0c4c36e82dd0f6e01041a2876903ba240c01c4725968e2d3441588290a0e219427e88530ce625e4227842312c2240440187ff0e4a1b2c0dd493983a20df418849018d122194321810b0db9190e43284d512da)))) (q (q (ReplayFast.packedGroup 6 0x283c1568725017e3a8c45a8e8d09123a142db853104ee09fc0b7880c86b71fa43e982d7057618044f140e781e6039c078872e861f1cfc22342ad9daa3bfc34a8725116a12242db8dcf1ba20a0c13d8727140611a475f8e8d10163a1213ecdbb1bb2224c2bc879684ab13e424d4247891216dc6e78dd10f2e09f413d84b2848b3d7438a86071e8e3d0c1dd89e082df373c6e8827d04f60b7a010cb51168a1bc401040c18fd21e3c38a40bd886a1002051ca6b144100be463821a80470aec7ae402196a62d145a48853076e148c5a68255059e2b7c01180a316920edc5a68255059e2d1456f80231d0a3bfc7388d570e9e031c2e782e91b4636c42e98de50456176c5a985230d1221947d084bb16a23b5442980bf017a1af435f86c119ca0e6c5088435039e2d0c0f784ad01da36bc2d484af1bb237c46f682a7050a1d2c73c8e91060a3a342f380b70be200845a28adf1e862b742918f5316a23dd43d5821b07d2231c3618a6d0ab624ac499816f1dd63afc0cc85f31d9a29f43f08ee115063bdc2e587e90f1e3d7438a86071e8e16f43e9831b1de60acc76e82931d920cd439285bf1d46121c44a8f6d0d1e3d940ac856308ea28ec12d402194c60fa443487e50266117c2b88491005e008205ec0bf0a462d143448b4910ca214c41688d102b2158c5a1845f0ae204cc2488021086a00ba051c43507fa034c067862d099225fc35085850936059c06080b3048a151c1b08246805f02cc0518547142e0be42a8402396a62d144328431004610c45a98b4510ca02fc2ee82ad03a21af4187852308622d4c5a2868910ca1e8c3d48b43005e14c414b837306ce16b405e835b12cd0c3e271828b10f62d0c5be802f139e06a40d5862d13b90ab6432853311a214e43d48b4305160ab2011c74907fa008c3d187a90a7225041568b4280470a1c145887b10fa2d0c01780cf0352008c4ed8a48855b21f4017425596922d345a2868910ca214c2b688871ce2355c3a780c70b9e0ba46d18db10ba6379411585db168a2d24432868902ae130c1568a4d1d0a17b42b683b7169a3bfc2918fa109763d4c5a88ed510a63dd405f8801061e1af43608ce50736284421a81cf168635ac0f784ad044a03b46d785a9095e37646f88ded054e0a143a58e79060a3a3405b8ea30be21c947678ee10bf2188c3f482d7101e2d444298801061e1b045088b4307361af40e88f531eea1eac10d8a5d07d200044638f430ab6109c0b78f6508ae215427c8547013a154409482f900c209541e2480f89c629ac53188030ffe201440786cb1b723d0c5208479084e1e3c66788550e2a0a0416886b71e8e1f240e348878e9220b6400830e8e93074421a83fc861f2d4429985390f5a086c40187ff07360c3a156cb450d122d24432856d105a055c27084c3076e2d3477f8e711aae1d3c06385cf05d2368c6d885d31bca08ac2ed8b530a463e8425d8b5110a610c41bc82ad110e290441080bf0bba333c07688011b5a12bc6f882a70e9617ac53d81d10d7a1b043fa8ce50736102c128840f1d7e0f4c0bf835108f212c42d48dd91bda0a1473c8305016e29fc7388e7913f63d0c67281331ea62d446ab88531eea1e8c3d5821b168635ac12d8169044a2df42cc874914da16dc2a78489116a05bc39281991486109c537869894ff138c53188ed07a129ee5a2886516a214cc29c87ad0436200c3ff839b118e14fa537c37b052e05b2017c4350a4600bc5be89cf138e276c24981670369299e1a080410db9299602a8258876f2d145a78b4910ca1a2456f84e10e7207ac5a889b710a620041db4a5d936e20044c748878d122194218880b09560ff420281d104a225d2400c6bf106e200429c47e58ec613fc3f28886917312f476486231eca3d9c76e87e909f628ec3c7877f11721c5251ac497179612422f7cccf1aae28d41ca80050bdd29567b28f67147613ec3934a538c5a119a528cd57116a294424480ef01e216dc23c84b10b5529466ab88b51d46122474c8e9b0b6e1b5c2d587d10961293674c8e9b112a14022bcc579072922d673888b48edb1db436e4a1f86160ef21adc52306ce0d6c50f862c90db1a24387886d127112b66ab8b431ad6089425647558e4a1f2c3aa43e19d1a28921eccee91dd60f641f08b5c82f3061c0bc4a4b838a06e2524cb4d09ae19ca523cdf1054d29164328538948300f44d34a3f886a14ea1fbc21b07ee29aa51ecd8701d928de5338c0914c520f62948523107a29aa51acccf1aae0e5425886ad08f128be25a8d7e944b3a8c3924a238532090a510c529134e2d32192c74f018e0ba46d9873d095e36bc19284ad8b4a0e52192c1cf064a3392255c4ab169908d67748eeb095a0f841ec8234943f028c1de4a1d8302131250dc9c51ecd22ee21a84d707f90eae74885e706a239c476a8e7907563a3435b88bb08d1280e76a87270efe3a9c2f980b70fc23b343008ee1140528661ca8dae876f263c1db4a1781120ef41858254902704fc5ae403586161552010c62d0356148c316803500420fcc1a0480d901a275a407c8e116a227bc4fc886907d21d1441b880f102614f24c7c7ab131e086a50ac3950b55284e17d82e0869f0e4c2c440238c5a008c1a74a1190f61e8c0fb444b9dd23bac35b844a941f3d4c5a88b4f1e820eec21344d989b22d4a506c75d14760d923a8c4cb0669) (q (ReplayFast.packedGroup 6 0x4dc5a18b510f461afc24a8613168904de5a2868903ee13fc1458877026619cc09b89850b7d04de429802116a22d245a187a3099602fc2a1854b0322063c5a7840f0c960a8c316857b026d063e053894d031e14242bd86a086db37644a241fb9692197c5a88b430f46214c53181d10d7a1b0435f810706da23bc47081fb0516090a19cc3391699197e5a188d116890e0e1c188da8c6725642aa45d78f0a135408585d688eb0bb432d8475037517a6345867b021e1b922ebcadf132916fe4c18b5e8b2722b4296449b8b360a121fdc61307f62d3a09bc0a1031d041e5a18b4916a200844298b4710f6126c08389cd0e8a29145a2410796a22d0c3d18b4710f6041c58081368b1f196c2aa4585968e1d8c2b745799196163a141cccf14a2243c141455b89960d02235c76108d515365a9859712fd15161ca85a88a43368c3a644e59ea62d441dd89ef0c023d044f2446f87d211ba157c487055d12a65a78f410951132e294852310ce13264db8b4e89530eec25e449b96a22c0446489cb103111d646188b30a8911be46586d088d3078c5b881e0887f07bc076442b904203b2213cea50e49106e35e887d1489100614584e2878b1af425443b78c6a07821c8c7ad0722086a1d5c9f913ce29b21c7c87b03ed0a0e75185d70e4e122414185b6871739e41f04383817637621b9cb431ad60894140433f969a0ce6207853a866b0e54002890b04650be667d814319f10abe18e847d0636132c159833505250ab6157861719f633e43e88e991d361c7436b428990f214e20e6c5210b26106c14481cc855300f42918417069509de43287450a65058e110807082b733e40a3c145028d053e34788030ffe1b2a0a6c837036d04de5a38b5116861e8c43d876502b504d641a8b44817712ec6dd40359eca3d9c1ab84fb09f211ba010c021169a105c0ca4021806a2d445a48b4515aa00844298b4d10ca1a242b684e101762d143448ad510ca13840998b5113922684429857d0ad615fc09b8523092627e40f4816311461e8c3d4898f0d7e04d209bcb450d122b5443281570ada2d444e48acb15de2d1c2728b4f02c61e8c4c78b430d7e0efc32c80a9089a04dc135863301ce06ec0a7882f000609440dc827713ad02ee05d8749029a09444bc40bb968a2b544e4868910ca15b42708acb15de2b945a78163131e1afc1548529169e2d143448865029e24e44c180ba855321944e48ad509de0c4c1288978829b1a2443286dd029a25d213bc099010e0f020bccb51118205e42aa425f80760cfa0d9cdcf1ba2036e13d80da833f2d4451588c10aa900d65a68035033d05860d48160814726dc4c780a28347197c223419f882e065621a88f6829f2d145a78adf0d12219437086dd0082042c0a785290682103c40f83d3032a27d421f816503461cea0a7cb45169e2b7c4db84ef127502ee0b2873a806b00845a28689169221945a98b4d168e16ec429803502c62d3c2918373033e074435e8749017e177421a80a70786022429d840b04a2103c271828b024e20c403081b902d602ec0448b4510a602d42a3855105f20e3c50b838b08be1b5c350814e81770d1402086db028a02ec5e5857b04de12420cfcb49006a2d14432853282c72d14344886515be28dc47084e10e721d14299414d80822072057c299024100d60108b53169a2d245a385bb10a61e8c5a182770a4600d40a681d10d7a1d2405f85dd086a029c14c83c3011204a4090883100c202bc10281b904ca099c0b582730af602ea0a6c85300422d245a68b471ce2355c3a780c70b9e0ba46d18db10ba6333c46f882101da1cf42ec85db1b761e8c25685ab1b5a370c4498df3054e1d2c13b8523006a3d0c5a985bb1bca37b41428e79168a219434483731d0a3a3474985e7060a02dc2f88b510f5a3e847a98f75029a199452d839b106e259c0ac8137016624e40cf8f6706ae282c472414d90a600845a48b4d1ce2355c3a780c70b9e0ba46d18db10ba6333c46f882101da1cf42ec85db1b761e8c25685ab1b5a370c4498df3054e1d2c13b8523006a2d4c5a28de51bda0a143d687ab0f523e847ba813514da3d0c7388e79168e16ec43286890a460dcc7428e8d1d26179c18280b70be23bfc5a18f5316a224e40a6825113ae10ac05a819f1eca3d9c0558a39147613ec4b781b906fe027c09e8691086a0a64091806303650536344886512723d0c5a386dd1202010412b8345068218dc31c860d08161054207854d0bd22a1475f816301de03c40a6851d103e14b456e825f14fa066419c41b3840a099a0cfceff055a109c05f85dd0e4a3a8c2eb838309121e442db4163816a39c473c8e8d1d26179c18280b70be23d4c5a883570756109c05f87250f22249c2eb41358a462d0c5a2868910ca2d1c2dd83e9127206fc15481350a72058c374851110b2271c354860f06160564305889102a614742c681b30a7d00d65a38b530b761e8c5a2868910ca2d444db8adf131e1afc15481eb02ae138429c89f112721ba40cf803510b10dce1b3885884ef2d145a8802116922d345a38e711aae1d3c06385cf05d2368c6d885d3199e237c41080ed0e7a17642ed8dbb0f4612b42d58dad1b86224c6f982a70e963bfc5a1868910ca3e847a98f75169e3d044db8adf0776263c35f82a903d6055c09b8a4d0bd637946f682851cf20c1474980b70be2) (ReplayFast.packedGroup 6 0x2d3c2918689139627343a2818f02b2190c0a5813710a600840518b4d119619dc06c843512ba0af41af81a70dad049610d8532820f2d14344874510ca2d444658b010f6205440ac8967043618f442e868f0ffe155a051cb51139627345a28a5b04ed01de03b89a1168901de0928b4900ee2d3435f803d16a2214c0518b4f0a46269a03bc021169201dc66788df095a07bc0768daf1b4616a47388d570e9e031c2e782e91b66174c25785d90bb6049435e86bf169a07446b58107044a214c0ee81fd1ce2355c3a780c705d201dc0f780ed1b66333c46f84ad1b5e12bc42980211692041c1128d6b024a173c2e985d90bb6368c2d481dd168e36ec46d8df3054e1d2c2d58b51168a26ac7d086890d7a2f9435f8b4d03a23d4c1f481e716fa288a0f3ce851d22179c0f18b4f1e86079c33941fd94c6086c000817f968e10d4053817f09a2193a0f3ce91168e0a646dd8ce51dfe39c47ba80bf0bba37946f688cf050a02dc73c85f11d1a0a0c3928ecf0b7628fc21a80a710620cfc20581211d7e081425e8267040609d41bd41e383ce2d120eecb51168a26ac7d086891b461af46728eff17ca1b0435f8b4d03a2232c73884b91aae3dd45808629049a1d740d084bb05220fa46ec87e30d8629b45318df31e8611e4294819910a20a9c2cc8de50e9616c42db8285091239e445a83051d261c9405b85e71d9e17c42fa87e103ba20242b6858715ba04cc12d8a7d0c222a1a0eeceff1b7215841408a4d1d963b8c77b87e90f1e1c547a387d31de6186c30e8ebf1d0a103c3fa417f886a05fa0d0cb510ec618a2092c125169a105c0628a3e83231a7433c417f968e0a64053875f11d1059601d86ba824b2d145a4885302ca298c3d687a916a21eec432868914da04945a7852304e6008446580770c86064432c81a1169221943448125169e148c0c7802116a226ac0b28273169a232c0838853037e19e4285828d02fe15a44e3849302b205ac0a9837f12ba0af20d0c21b03fa1b0c3bb893b125a2b743c2804104ae18dc3068485150a29f425f819b00aa20a412c419190ca1a245a888cb168e2c0431487b103c605443ae81fd03321b0c0dd893b0e321c6c2b08add10fe04d20b2cb4510a600845a48125169e148c1398077020e1a244328643031e0594527853282cb2d4446588e111c605444328689169e148c5a6846503ea1ea43d5821b037e1a6c23a89c712ce05640a9816503ba05944658a331472068427d81bb06fe1c84082819083bb23542aa851d15f6182c0ee8538851b2d3c291864310ca1a240df804d0c5a25e42a6897f04a20b3c480897a82ff2d1c5a7852316a2232c0df867908ea02a40bf89c7051e259c0ac882f10761a620eec88f0b1906465af899711e904960928b4482ff2d4446a8555160611320a8cb5116020642092c85300422d245a888cb04e60494536852915be21943448643031e05442b6814b03f6243408286ae824b2d244328125149e14ca092c8e3169223847388d570e9e031c2e782e900ee07bc0768db30ba6333c46f84ad1b5e12bc2ec85db10a600840ee8dbb11b637cc153874b04e63a1474885e715be21943448b51169a232c6b5810703ea0fdc34d867908ea339414689d7024a214c4328dbb15be1a245a883bb1dfe333c46582251ea612e46ab8f750a463d042778da302a211e4526859b1d4e0a1405b8e790be23a3475187251d9e17d43f0860102fe3d743c787e91dee3b8c76586171bca0c3c2dc41258c8605440fd890d020a23d44cb832b02490dae0d581a903690c3e3a68488851f2d1c2dd826a851b2b7c3448b5104a2103c3c284d507ca042c4a5897683bb2b7c432868916a2232c5808629131207743d88763131e0fa453487e313da0a443fe863d0d1d09ce5a4802116a22d145a6835d13ae103c12887850d12219426a8137021614a42918b4f15be1e2c424830e809b06ac026424d96a22c0446a85550ec623243a2420d89ea13cc0dc420b94de080a104c28b03ed080e50d8f6483eb261427641e396a22c043d883810aa9069e09e89708323142c148417f877612047b68fa113bd04964ab863280ef2d4403b803d16921e8c5a684170ab501de03b8b4910a61e8c5314077968a2d241b58b4d11c2150c3a28107041a080c0e886cf004206445a38b510ec216ec429824d0416082435e854b169e148c12488d517ca232c0fa87a30e6613fc099876903c601040d38689169e232c128840f0db6049422083f107f60904316846d0c4a05fc4508076834f275c4bc853b016a02fc2ee84e30882151c3e3854911ea0a3c1bf828d09f609cc0d34125969e04940908311028a028405f862d0a69152e5a886131689150e5a48b450f46219429945019bca27fa1b5c107041608341018b4916a200841ae836706d606445a688e113ae2d1c128840f0a02074435e87450d9e04840e080a1036a0ae422f8b4f0d622d12280c35d13ae09444298543169a14045a24543969e148c45b80410f0a2d1229ac41512d1100e12884028a03094420785d688eb1a4c33c41fb8a0211d205ec0bd169906462c18b50820f2d44010819116922d4408389cd13962d145a1874510ca136a0c8cb5313562d120c7c535068904de1ae8535116d041e5a18b490cbe07ec5a686bf03a2041c3d18b510042214c2328495142207043b088d5049216ec0cc8afb15d6))) (q (q (ReplayFast.packedGroup 6 0x28f45a38db90e9e031c6d98dc70aba2d346f28a470e963a442ee810b0d763e8425d825b108233946b584ad1b5e370c46786d70d5208947428f43169e02e42838f75021602fc5a487ad05ca3b5477f8d5711be169c51e8b471b721d3c0638db31b8e1574523874b0016174c2368e910bce02dc46d89ff1cf23a347a982d916a2368c15986930b723d947b38427055a13dc27d8a3b089a079c0ad87270efe17d477087d303f21f8477b882305a51b5e531817304ed1a4e3d187ab0f5a12b417282b31daa08ea33dcb4f0a462d3452044c3839e339412d420d8fa208340ad43e58aaa2fc4197437582162d4c6018b470d9e2d42085c567017300e45a4810b0cf602e45a78853122e244c1f240b98a4602e219bc9b514c9042e05c8b4902162d442948b450a462d3c4db8adf09de24f4255824d0846219434486d68217214c5a48039017214a401086e902e2238c2918b4f0e423e847a08b471ce224f477f8b4d1d0a3dd435482251b72355c3a780c700162d146d184bb15be36c42ea8dc71bba11b43498407049a379443d8ccf066e108c6b588650d12237c74c878509aa35cc26181eb09c212b40858a3d06ea0c4c6d78a051eaa26dc277472192360fda374c03910a602e42948a6d16a226dc2918b4e8d63238c35846d1924a248c2078a668383039439f85f081731ba45a28689168e214c5a4886501722b7c270856d169a1d240e082aa87cb086c2e783e9146d0aae5a889b701cd07061898423049902e63748b450d122d244328b4d01720f9409b40b9968e214c03b80b911c61ac43688b4d169e0704230845f1175070637480390172214c5a486d100ee1aa41128d57199e237c2d38a3d1d0a238c7ba8e71199e2d1477f8b4f168e1a4c0e08de510fa3e8415540b98e42214c5a486d100ee2d3437486a90a8200e45a283e50d762d3c218840504a21e1402080b908c2117c45d40b98862101420a840b169e02e44ed82230e4a07840b388ba8e4b06a445d4721968a214c5a48b4700ee1c8435889130d82245c10d88650a651c8673886a90dd21b444298b49007201dc35d8fa1169a3dd43a482251aae333c46f85a7147a2d1c742872110fa0af2390ceff169e3794155471b828606e2375c6bd05791ba65a680c5089d197632e8b468d77246c48c821b0d7507065a8872b03821d8c52487db0ded1a1e3438b448daf15b418984e08da32d1c5a98b4515aa2d44367cb5315ee24fa35dcabd14c51ac65a88913122e2c044658290855733945a38db91aae1d3c0638db31b8e15745238b451b4636b43d289ff0ff6002c2e982b71d22179c6e188cf016e39e47468ed509763d4c5a88f43055616e415984b119f633e43e8872302861c7401a88c5140900de00a8013002e00da357cea7016d0b4649384bb168907e616881f8847739ec1828e8d016e08ec2a64077807201da355cb450b5e1aaa11dc23b084d0d6e77081e70bf2188c1ad46ab8976249a155cf43169e3d4c5a88427089a3b842fc862305550e1e336876911090b661c3845705b11aa65a38b491686210234bc41704991a4e22786928d2b1d1415e469383a20af2348c4170fe91a2e6d687a48d0b1a1424245838e8a234216cca250a990aae3f087e90f1e0b647ae87d30c0e079c155861714aa3db2159cdb90b062d1a149c2b3052517262e48b488c7b18f45a246878d1221940ac449b859e2b544bf415b82b633ea05dc9450176126a33dc03900ed19e643281ea8cef0c2c46588588cdf10d4317465f8ff63a4231ec68910ca055a31bc6690d550d365f0834c8c6733ec1d98cf88c5f16ec3c3423f968e16ec11f8a1c8c4b1a2443284e08c3b16a41c146118d8606ea306c8b10eed17c634787fc8bb72d4457a89868bb31da427040e796a222340734287969221ec143427d84fa26322ebc7a513fd14be34386970a5d173e5a288650dd50a3e4e0828e8b93073c67285bf90ca1b222dbc1cf0b4916c675382e88b37103c126458d944a109c44a85b90f2e249a2c1cb451b4612ec50445678a0e01da2adc2bb0c3e0b4a2abc5b90fa6185c0f3454d889a27aa2a5cee31ded1526053812889a3135c26842379afa08dc6bf45439eba3b8c412452195fe19ba282c7ab0a0a086a285c56b066b2134249427d9b762d1c13e8335112513f60f1827689e71ffc3fe44ed8d7e142a1aac35507e2275a244ca2f1af912160dd82ed0a5d12065a587e712e9100e2018b4c88eb273439942b78bb20ada115c22b056d11b62ec85da863708ac2ed42b386360aca05bc0b70be1113605b8ece85d302dc766426384c60ba2063c0c705d10a9e6f982a681db3624076441b96a22c142e48b4682fb05f45a543138fce0c4a1fdc8bb16990f960e8897c83b307642b343c5947e2d321afc3c516910b6e5228b48857b29145a4428f922613f2146c0cd0c5d0a164748b46850703443e6427581861eba139c0df0fed07d643881f484b7106c5a4416188c205820e6c5dd039909664de88d2849b25e45a6420583a225020fec8d516a107be099825a83cf1f240ff41dd8f1e1bca0a8c9c5020d052e2908488824b02c40598107946a2d3a06cc8dd1ecd028e16d82b880ef01dc0518b4d16a226dc5a78523007a269a051c85300422d2403b866516a226dc4e689cb169e148c0518107168e1d145a288650cb2049403b8b510cca26dc5a28b4910ca) (ReplayFast.packedGroup 6 0x1d8431b42af9ea63d247ac86211ede0aba306c5bb0ea501760da82c113b5010e02e8043078501160308045078515766d6873d1b921572241c0190026027417d83c286230744188438391be17146b98a3d1b5e120c1c18b44871f19a41c74535867614d22eacf6d0873121c38440bb8b3202ea097c12f0ead0c3e6dd830e81b303647b240af814202ba216c439085a088a090c0a90e06048203ac07500d6099a262cb4702f613122dacaf708362d1c0538088819303245a6455b878601be22088f280cf019c03782668a9b088402583a08a630bec31f88fe8a17108c126406d80da124a1aac28b06a90d364dc8b5086470274091429b82f606e20aec15d069a19d2064c0c90645044614d811089e726ec30644df8862014c053829909ae04b2265cb5315aa056a0d3c1a70e35132651284bc898321ac3a2853285d70a6417544a989ae14ea200c0c90a750e36200812086df06e416f804b06dd0dd629687ef07190d6e17289ac86ab06243e1822884e305ec1384305844a28f20fcc1f916990b662da8b5c83bb3b2c7a081e71dba1f4c77c87e905620772088c5b502210ace4318532855b36b414fc7a113fd083628d829e8417014c2dd8a23014e17fc26b41f9886e25220b9c863026d05c66d18dad0c3a2d120adc4df181a137209bc53317ce138a08ec4d702fd046e0b9817114d9042e3128b4481732d140ad810b02e202e45a486a9044a36e45a38d570e9e031c00584bb0baa0b645a685e51bca130c77f8f750b4e28f46d98dc71bba291c15b8e710e9604741bc8b511ea617ac0fc87a30f561eb410d84ad01f61cac172811b11b63e8476a89ff1cf20c1405b820b0a462904432813684172d3c7a083bb0a9a2894159848c83f32d1c25d8db91aae1d3c06386a9044a02e416c8b4d0986169c51e8db31b8e377400585d51bca291c15b8e710e9604741bc85eb16a20d54298810b02b617745a48171017e132c4fb8a41199e2194344884104b609dc0fc8d6b095a33944e682591d7e236c4348b4f06ea0d444ff81331f4239e40838305041a0ba42d789270415047608e8b5084772b7c39c84f31135047616c80b9169a37945a384bb1b72355c3a780c70d52089426185a7147a36cc6e38ddd148e39c43a5800b0baa0adc7428e910bce214c5a485e50216056c08e835b108212b46d78dc3119e02dc46d89ff04b6219429981d119ca35ac0b88277199e3dd477f84cb139a11d412c8869169e3d0c7a98133020e1ac476a83c5081e3afc1748ee10bf21f841ba8fa11cf23a346dc8da3056616e411d8427055a3d9c31181e70c3213ec3f487d30efe156a1bac57d0a150d6e1fa80c5078904765a88b4d0d520b6405c8b47023a096c0268ce50bca056c52781f50216214c5a487ab01f60b6c6f284bb1b72355c3a780c7044a130c2d38a3d1b66371c6ee8a471ce21d2c00585d5056e3a1474885e70f4612b46d78dc3119e02dc46d89ff1cf23a3447182e51daa1cac7d081710436046c0df8d6b14b63dd477f8b4710fe21946678e851ce212ec1128db91aae368c15985b9084e0ab422681e71dc21f4c2fc86230fd20b5c15d86f30a461c54321835b1e8e200c3ff8f43065614f208ec2d901722d346f28b47097636e46ab874f018e1aa411284c30b4e28f46d98dc71bba291c738874b0016175415b8e851d22179c5a485e50f4612b446d89ff0216056c47187ab0e563e847ba8eff1482148c254815b01720b645a685e51482148c5a78adf1bca2d1c25d8db91aae1d3c06386a9044a130c2d38a3d1b66371c6ee8a471ce21d2c00585d5056e3a1474885e716921e8c2568daf1b86233c05b88db13fe39e4746810b11c61eac1728ed50e563e840b8821b023604745278a5b1eea3bfc2778f411d0a2d1c6dc8da3056616ac2dc858d089a3b842fc86230fc21fa43c786f30fa6079c30b88950d1e0dd426044a99eaa3d045a786931eca3d9c37f4375909619721adc68703d618b45a742d996922d1c0ad810b02e22d4c601891b0436238c4328689044e13a42b6880303ed056e5a288530d52056c29b8b5105a62d1c25d8db91aae1d3c0638da31b62371c6ee837501722d346f28a470d52089426185a7147a36b43d289ff0ff639c473c83050016175415b815b06f217ac05b83550bba214c5a4853716a2042c35d8fa11ea63dd405f8a4110ca210412d84ad05661234512844d1dfe07e475f84a90d12219429b885304162b7c1d584e085a714a429184c914d9082e1bc8e711cf212345128f4313ee29047a985371eea2df41ae813713ae0744207840b1dfe3afc10584bc83f31b440e8833882b70dd405c88531692141c085815b146e1aec7d08b51136e29b45a2852916a20eec4298b4705563d4c73880b91692141c0858de50d5208946ab874f0f4635ac6b98a3d1b72031c6d98dc70aba291c3a5800b0ba60c6c7428e910bce1eac3d682e51dfe3dd426184ad11b627fc1698e711692379435482251aae1d3c6b98a3d168e36e40638db31b8e1574523874b0016174c18d8e851d22179c6d78dc3119e02dc46d89ff1cf23a3456f8b5107763d4c76a8eff1eea27e40fc8b4d148107e666788650d12096c0e085f119ca11e444a85af05a228942dc844d03f10b4e7a0869283f3185c1ad415b968a214c5a480b906ea141c5a887bb1d0a39c435482251aae19ec66788df0b4e)) (q (ReplayFast.packedGroup 6 0x10d45a6424b968e1e5c13e411f823e2d2443e86bd168a219429c411f968a2d242d2811f16921af45a28865110214e208fc4ad11be333c5a680c5168e2d145a185011bca27fc6d1843f1b5a092c13e827f0532114c20b85dd0a7610b408f82188b4b05c4215843f0f4617222bbc43d014e0b9c3544395968a355c21585a504fa0b2c1ca4501969221940d7813688a70314229430991be1692156c2ad0a590706432868915be0702074c0e903a50ab612786a081931a6c1f4830880ff21ec304869480cb01942bd807f055a10fc0b884ad11be333c00780c8855b2d2403f857b00ca0ab421588df199e003c06442ad82e22d343d1807f001e15ec03280c9199e237c4258b4484fb36ec6d18de50559025e13e89fe80ff01fc2bd850080ff333c46f842b02e2025c5a484ad000201fc22f8b4f0aee33945a287a30b7d15de66788df085605c42568b51169215dc3328d570bde12c42d28cfb19f235a4391871d0cb62d14309874510ca2d4454987a3050e14e45a68b470f8607f442c45018d2e2d321e3c8d11689025e3458500810b021404b83c690ab1f4417c8a4b08f11a2e327868a8f4335cc51e424b968e36ec12587a0909712b46ab804d1ad216942f785bf19c903265a6841701911e866e787a082e305c46f289fe87532d2c07b83a890931da45a28adf021504462f0811086132664184835a908f2d3c40640639b8e3772024c04900c60f0a414c21b105121060ba8218907b202c5a546798cf22d12223c73b088d195632d83e4863329dc18c45538aa62d421d6c2e70ca90b1e20d85bb09d1076e0bd821d042d005e002801d002e2d2c20782c7075a128c5a281ed059e21940ab84e107da04cc34281da83bf00ec11081de8213042447e483b90ca1cc22a9c75d16a228b44db8552906b0b044eb47bf89da0a423a0c7410f7d02ee6d180ba84b31eac12c469380821a4a417c2c713ad111e5a78adf09de229c223408181022d4a416c22303c920a61f487ae904b0b3425148238862284a2b2c41b0ac920860b584908cdb148c3364797921e12cc3cb481d8f462a4c531466d8ca618fc17d803b0cd920660f687288d3f1a7c193480f8a52145c53540d7859e165c06b480d884200f42d048098d0a247a039c07300d6085a3f8c63505ed0b1616289da857f145c01c851481470afc05142fd939a0bf225ac7f116890c1e15f88a4859735fc6be8dcf1ba2266c41f84b484ab2d3c2cb89c504aa0c1c0b581b884ab2d3c165825487472d243cc83a284bf0b3412f4559849e0b345a7865b137215622c6ce8d144a163474d45a99b462d146e185a91b76130e26184ac8bab3d7430185d488233d742084807968618fc10b424391020a2c43d8243168d200631681b50586276a3fbc689031d1fbe5a488650a6509ee13d85868a5f1a3c176852f0375085e5a1821716fa08623f3cb49136604da3f2c9c9152629aa1f2c3e516a11a2e5a28da30d1502064df8080833f2d44548819e8fc72d3421a833e8c4f2d1456a86890ad902565a9862701032b4c06b407d8102025403e47db808e074a398cb450d061cc23e6c2cf0ad613a23e4ccfb034e33e22edcb511522176a3d8c7330e4d1ebe4e48a9114c5034606880c30e03272454887008b1b28942c689031d311e963e9879186b23bca3c5c0a903ad1c5e2fc87e10c023afc5a584bd0b7a289414988950df60ee438b428f91c20a3a3c3c8650cb11c2643286890c8f1c2426a42ff9686191c54e82fe80132a6c4cf80088eff19f40db477d83a210d429d468580821b922d6c4350dad0b662d682d888d305ac10e846887f32d4c39589a0862b2d4c18a83f88a6b03c407180ef0d09098e1318d7d018e1d3c6ab8ba71afd14965a7852514f9095e0208256867b0cf429a44818fda120214dc29b168502ee05d8b448c2f033430b41a78e26069a1c1ca1116910ad615a83828ceb0ad433a438f871e2d22260c4c116911a5634a8b48838303cc0e045838b062d222bcc0c30af116d657a85b48c4b18945a1415d82aa05720b9c173169116fe2df8b4885a7146c1694191922e06423b2c59b16991d7e4208b488eaf146c41e4753922a26aa2a3c8530a8d035e5a984e9180a137201fc03f01ae023a090c28b024104de09b8b4889db245c276469b922e1a6a325c40f0c950b8e5a2821b0cfa0b8a3a6cb4d0bca166a39cc017002608ca399c01d003208ca397cb4910ca04da392c2990e35183e307884680531cdc014472190e62d2238dc0a710611c263b6897a85672d243cc82b282b7056c5a947038b062d22374cf691f3e0b72208cb4f1e821ba2204c4110812088a374cf470dd11bfe45f88f512060d221b1c36316a11bae56984e88dd32d447a983bb100d15e654885788dbf1bac5a444a99692219409b4355969a10dc254429b8742085c025829a81732d0c145818901720d54108cba504211b5e0e8853a8cbb2d1c353865c8da33b8c2fc87e10c0216f414986fb090e3db47ae878f0fd21ac61ac8ef68d5316ec1de46938b121b9436f81ed08460e9a2cfcb490d7a23421b1c9cd15260d8a12fc37704bd0f0618588cb0781107e5a5841f0b3e0b341d7467b8bca2d3233ac38313fd00a64318636804b00a401281228c6f1df45a2418f894e063a312c21d02f6085a310c8af169d01a6034826a8c3b22ac1f5454d968606b429b854c8c2f) (ReplayFast.packedGroup 6 0x103c1e943299cf612320a4cb4515a6052420c83290375101e5a4874d1696172433d8b4515aa101a27fc44111e909ce13984fe891312c450a87d10911133e28d84ce871f0e3c5a143d98d5e0f6405b42898d7a2184144427f81da09fc6ab46978d2e2d3227ac5b105d20f664a18e8c86e33afc4988ec0804f029c013430386e20f6213cc27909ea0c0a1a2c37105920d12098c1310fb515ce1f48832841308244e740ed8ae628f40768857061108461088b428d53368c5a288cd0b8a12ec6dd8a148d471d9c2ec46a18836155218cc5e506311a661128a3c848b0aec122469788620cfa2cac2990b2910062008b4c87b7088410e882287ab18d41ea83db04451a467428233118a052c4d4468b8b4e1cf231bc7e909fe18da333c309142919563f486378f1e1f4c3794407968a2d3420386730e9a09340e88b4b08461c2230ec7290cd601640dc40ad924201b405646178406180c2de82930df6121c7b68f5d1ea50a7e73885b105d21c9c7468733121e39e450c829e839f073c51e80ed10ae16da304c4a70ba33394118427d8ba209f2286c5910b4e174c031850c8bdf16442d385d30e7a143200bc01b002d0ba675482e8889b3aa422640b79d5202da2f5cea70899047e3fd811e8bcf1fec74945db8e96047a2eac74b1d250a9e6ed82a68b8b376c4ff426384c636c22d5c2631b65002e131800a818f031c6d845a7818e36ca2c8c0c7001512c625885aa8af312c46d7457391be169a15ac8df0b89073e0e785a681770ad405d44818fd6120203fc07f169115a62dd86768a83038430b431186222d2228cc9cb0ad112ce3d184b28223150408845138dd62d4a279c5731691130e48b859082e705cc5a440cd819a15e20aec15d168d12d648984f2885b039421644978f460d7a188c6c10ccd08ae6b58263087e0c446f2822b148e12d4261849684fb174c13e450d948e08aa13ec27d045512d66d9873c894f073c2e244979b6636bc2574063968e36e425d806287b30b242534311801636cc2e94235969208c643e86de845f3d044fc8f4283c708d4117823107b1019e2e48c030baa2d3418889151232246c1c78b47014e2d2433481f70516300c0448b4510ca1a2446887030bfa12d40f184e10dae1c6c0938133008a06e40338075169e14642868513092e0cec1c34311862223445a2434d858e0d322eac41b0d4517265a489191236086c5a880690a6621945a245b9813a011409142ff96861e745a1888105fd16965a286890c6d0b462cc82d08b0b3a1474684268ae7218c4c54499886e12622b5cb470b0a1fb4434456991c21dda28ac0fd1221131e4e285da896721ec0fb430f969e2d2c166861c85a30b44187449980a602ba1d4ca73098d0e163488b4c85e31f4417c84b308f1085628087d280d3272410a8385169601a448c896d0f0101a610a851516862d341c28b4b07522a444e482150ad210d41c28b4b07522a444e4821500d2074429186bd0d7e1b041418745043615f42ba856b0ec6235c535813313f2100c2498499049e15cc48a8ab502d20bc41488a0d0d321bd42c5457393921e0c5a24569969e2b443c086bb01f609645a2451590f61e8c0fb438583a21f8a14ec38505390ea633d8282853b0a5c14e83a8866b13ec42983e485071d245a642738c36206a10ac2150cf607443394215842a2d0c54889c9168e16ec0348b4d0cee0fbc2bf893c842b27245a385bb00d220744708b4d0cee1d141b1417f80a6288a034caf7168e2bd435e8b4d0cde2f9435f8c0d08360744141817f169a01a433d874880d30a0c00c8af50d7a2bdc5a3841b169a216418580a717ca1afc55d8c0d03a22a4403487010f5e20744198273168600840d78b430b760a6431284b682ff2d2c19a8a9100d2298c380881d00022d0c31f87a902f605fc10a433583a219ec3394069968e029c49e88e10afe086c26284e316860a2c034876e85072bd435e8af7168e106c5a688590616029c21a808917ca1afc55d81d10e9219ec2bf857d0ad61f8c5a5828311c2086c271828b004e076c0dc42838e02228c14182730a520cd2014c029168905ce3cc81728a033b540ff44ff9d822d2c30d879089572d143b487708213042447944278eaa28920b4c09d008a04a208dca25084e250c2dc40c3969a2d142bf811b01862d2421884ab127a202c2028b4b084619f44328ad50c8d030e06180d50e5620f208dc5150a0213fc5a48a57149e086c08d81690afe2d1445484230862101228ac57f169210dc18887730a6514062bf876489ff29845a4857f086e0c4429988651689072651381c8899f179428a44ad99f633e43e8871d1189114e21a8126885b03cc39a442b969e148c5a582cd081e1872114c40f169908461088228847b08f438f44118f1e17521cacf530c02104213fcb431ad2133c3d0427d8aba291a125c65516a106f60de85aa83b72d1c04f804904d505c60ed8b42823f179c2f589431d21019608f8ce5039e10ac0b884ad072a355c08f8ce5039e10ac5a48171095a01945a6827d04fe333c2588cfb19f21c8c17c8b450fa2092c43d87a310ca1bf421643959ad20e54500442d969a10d41fe427d96921e8c5a88a9d0ae615a42f281f714021f0c5a28b4704fa266c46886771b9e374444b86c10d7e20fc1cd849514d60cbc30984ff0a522d3c0998699093109fe5a680c507fa))))) (q (q (q (ReplayFast.packedGroup 6 0x16541e1885101a60fcc3398b4b0c6a06bc10c84d3030210ec41a81b480632d445a680bd01ea1eac2f2808b10ca00c406e867d043626dc54883e9118e29b41e883e513da27a420c40dd8f8e03d43cc80dd028e00c4074808b16a226dc42888650dca0414429814f03d5051e5a68b4b086a03142094031969a03745a5840f01ea1e640d78851086a1f1c145886500aa2d1c358859509a60004160821b13ae19f40188147059e128a06ec08b10ca2d3405e80f510a21e640d7868915be015414587c716a2051c0e0887f10ea26dc2f28a9101d2064c5a6843501ba031429d41938f0a1b944c18985020a0cac1f282ab029e23ac0dd848b14da13345af89d5039504d64c18134828f10d43e3828b00aa2d1c37e859509a603a437281a7000a0e9a0a1c7ab09da03e6172850481eb21942fe80f90116219405e8b4d0a6601541b98b470bfa17943448adf047609dc4588b51078a0f4c07d80f481f32d2c3f140f5952228da02cc4350032027402c812281af19ac21a847f041e051c0dc40598026016439440b980d214ca045c70501150236520864281172d3402a828b086a273c5a780d716a6148c026862d0116103c1668597108e16b4187864301ea0faa045ce710f8e35ac0058ce5094e35cc34c85ab0ba62d3405e80d716a6379418d805505162d440c98d570b6e089450c84af148e176c02680e91ea62a442f28f751f4210d44e78f43169e3bfc4328b4b1d7e0d4424f885101f21eac0d7808b086a273c31686fd0b2a058426985890c7206d2045cb470bae21d443f8e79042a050c06283f30b121e1408280f51306261404680d90076112c2fa87e10c0210e47b68f5d0f1e1fa477b8ee11daa13b44658b0105ca022c10d83e90a7e1ddc12780b882872d3421a8f43169e3bfc432805503a605b418b85890f0a041438e8143084600d446287f507c212f224fca911bca17947ba84351ce23d0c5a7886500aa17f41b9853303a605b42eb86c10d7e39e41cd821514c616b420188e711de03743758e9b1d0a222474684c8862f03741e2419390ca1e640c98373168d064e54885e50f321b9c13b89cb11c220ca06bcb4f017a2d343e3828b10ca01540c98b4d086a1f1c145886500aa029c1b988510a4606bc2698b510ce627245a582cd00560bec251856501ae0f0a0c9cb4710ea21fc5a889c915222bdc3e684d916961d0c20782cd03da19ac45583af0de221443cc80e90c6a06bc17b82190cda141c0c480eb0a7a14fc36586e50dba23ac1d38193062e066424f46f1969a10d42fe853a89b3113c26c46d18a661eec3a243e19d0a0f821b9c0a706e614ca162c45f058915a640885690a7d1ac621a8b47047e135c3594639860e069a31bc1af035a1eba1cac7e90fa61e3c1ca40bd817a2d2c2cd45459e8216dc7428ec11696368c2a286a91cf208542fa87e10d7628542c68ec91dc61ac431b40bd8e0a02f212bc25703de172c31c444f8b921bc205ec7c7089e015414580bd0da2113c1d146d181d21e14211824c8ce72d3421a87c70516219402a8ad513921d2c57b8b470dfa16544c585330b6a03a40d7858909a6069a07ac09d027a048a074c0f501d113d62e784e107d20eaa227c1d1089d08562f384f4812b3e7c7608b4b1d923b8c35886d10fd23d0c16b8245012a085230ec5171696103c40682cd00562064404432396a61cac26540bd81ba02f213cc21d1081051e30e8322828b2d342f2867281ef2d2c0a28143028e03dc2d982790b3a18722cdc59b16991c7e300871e8ee7246c26547718aca0f0a3b7cda31429188621a8b4c871721946d187311b5a29342eb838a876f205c408888a86832d4440b88110ad2222a19bce7119ca073c27a85b11cf212b42bc85d681fb2a443dd408d8a4602341a082c3036a059c1db40e981fa0cda06ec0dd01d1118623086208ecf03f4372476396a626e428945638ed2158a33fcb4b059a165c1d7465d8f7a0c9a19bc33704ad0fc626982fa874f041449d438d8cfa07aa1becb4b059a165c1d3437383a20df41c643719f4201a47cf4325932e264c32e42b9906e086a045c7a31686089421f8d571ad6272c4e689b7169e27245a98b4d07361ea43b18ccf061228642768dbb1b862d1c0b0867f0e8a1d3c2c885a70ba639c4172832508da297c7ba8eff0a4606fc25c8fa11e86199402682990c7606d45a28da30c860ae41ad8865142a33940ac89670fee0a9c04583530bb601dc742862508fe23643db81b3037202ec2d1813d1cf212341ec8427089a17d43f0837104a2103c24084e109360fcc1f887f286e32d144328da3199e3bfc5a785231ce2355c1a080410f0a37941b98ecb1dc6030475f837112aa0a8a3b1c417018a0f1204dc85310660082030c09b0cde0184229467b8cf610123aac6130b051d2e20685c915951cf64d4890f133610ba39ac78f0c2d1c7e3ca84388e13370c35447039dc20d642fa8ef70fc21fa4208405f968e026c02f46fd886a1e22139c2d505621042060cf4304e6186c3e98ef91e8e030237ac4b91daa3b722d4c8c702110f266f28b43044a10fc50c85a90d510bae1758b46847b0bec1e4415b80d2056a11bcd7d1afe08dc11e82328bab39e42ea412b90762d1202fc05f0255139e5478afb09cd1bae38e86830db51aee1848a15124e3a144d484ad05010c3e5a78b4b0b2e103c18743d38846) (q (ReplayFast.packedGroup 6 0x2d4426c8b4b00a601ac02c8b4f042201742ba880a80bb00dc5a38b5109b22d2c5a684310ebe096c029806b00b22d3c108886500d214e414589cf13922bdc3ba848305be062442986f70b1620e41e6856f029e000c405804d037215f40ba805c80d72d1c12d8af71392219413081ab035e06a4104853300d206d40e886cf000204842b5874480b32d1c5a884d9169600dc02c81d10d2d01665a38b5115ee13645a589c910b61d7c12d803700a62d34432853905160c7402c806a863b103c5a540d79696035c17b42df8a720a2c3b588070f1a18d2035cb4b0a461f8c20782cd094201341a485a1019e0814336880705be07540ba806b1002084424840d78812035a056cb4f138e02b2157cf53082100de5a38b51006e218c37381d281d7230425f40379aae1d3c1128b4716a213645a583591d823a147ba8ed51bca1d7c12d8d6b087e08ac67285b70b4e286403185d7148e047c12e83511dc217cc77b8321168e2d4426c8b4b06b23b546f28d570e9e1d7c21f85a700c6291c7608e85044a096c6728d6b0b6e28642eb825d1dc23bdc115811f06a217cc5488af713923dd418e886516a201a429981af168e13645a583591daa37946ab874f0ebe10fc2d38063148e3b04112825b19ca35ac2db8a190bae09747708ef70456047c1a885f315ee272442d8b4d006e3d0c1588f531dfe1fa43c78f5d0c0e37945a3875f087e089412d8ce51aae35ac2db8a190bae2d2c1ac8ec1097636e47ba8ed5059a1d0c20783af0cda03ac6d18ccf142a249c73d858503fe1f4c157861f0c3239c435d431d969e3d041dd82b11ce23bfc3f4878f0c063d4c4ce8f5d1eda121c18e82930ea211f47b48f591e8e1f4c1c581fe86433e7c10886cf1e862b3c56682b11dfe1fa43c787151e8e1f4c0ff832103a21f8a190cde5168e1d7c21f822504b633946ab8d6b0b6e28642eb84bb1b720af43e0887f117a28947468e7b124e368c50a403795ee13645a589c910b6219403482bd0e8607b433c884f0ffe27c41b2401790ca02f401b801685b71eac1c840439cf63a34213401796960b3429186bd10ca005c33681df0ca61b5420f8321094206e4167859d0aca13840218133086610a441642a18f32218c2fe8384852f1cac3bd4085810a18d2130c1af03ed03966e8842d1b9d006e00e801b085d038e07180e5149903ce07880f3149900560098015085d097673881ca84232d4c57b876283af185430c40ef81de04840eb41c99b4612c201bcb4b084200f4291867f006e14c20d8ca8914e207220d2cb51152226220ccc25d04c20842003c85f10ea209c003418b835a133a0aecb5315ea13aa07ecb53139203f406883f8827710d4196411b8aa62d1a084c11b1d9103be5a38b010ce102762748b4b16a200c4432805501de00c4432809d0d7e14e2077cb5313922b5426c877309ba2d1c48c821b113a0dca04ec4e916961a2475f8eff169a39c47a98b510062219402a85010bca17742f08f751bca13342b9844f0ebe0b6c12d86090d2a138c7d08d6b03a21b046728d7313961e6434c8d570456169c112804d0b6e28642578a470bb60d4421a8a9107d2231c1f28a6d013a2d3421a84e916961a2475f8eff1ce22d44018886502fe0e1420185d70a2a072c532864d0ca20a841ff85c702ba3b5477085f901de0ee477b87e903160b5c272409d9d0a02740cc8a91139600045a5868905ca050c5a780af02ba16a44ae8947064a06c40d28508813b3b5419685d71cf2072c7468ee10a1e3b547708055065a2d444638f5313de3d0c2b080e500061c5c7b284570406042427b809d052e04ec5ae456183322994326865105420ffc2e3852501de06c40c5450f969e3d041dd81c10e2d04ee09d8128865b0a64359418b83322d2c29281a503de17c40c588ad088903be077850f0659057658082e50ac20574308457390ca00c45a684cd00aa2d1c2b986bd0e8a00042a9457390ca00c429c455385321ac21eecee91dd61adc1ee89810d2103d66dd80f48a030a0c01888650a7109265a888cb152215540aa824889d313a40e887e289d300c415e40af82c202bc0da443b8d1e10ea266c7ab09c513266d18dac874f0e9c5a54271879a0bec06d82708983060410844a785f608e212fcb4b0cfe097c17d40dd96a226dc06e42a794320a9a1caced516a22d3c1dd8da31e823b043548a151cf208542c68ee10a02188c1ca449989ae12640da449f8a5a1b1c4c189ae88c722ac10140ad969e2d2c2cb8523059a103c33f823b00da0b7c056803b06950c563d5831482db2d1c0af80db1085042601a8203021211040b6443b88c606ea20cca2508990e060eb85530d3a0e02209c1d10a650ce621b833887e728dc470827687d72a4429986c10d7e0e6c53188e105210f862e78276874f103c166823b0cfe0db601587a713ad0cce2d7836c854f36ec6e1876f054d0c5e20782cd0b2e203434985a084972d44580833311922a442aa423b859a165c455408396961084041837c83a71e6429984c10d7e272c0c941cb9cf208520c9ca910ae5051e7388e8d0b1a28943d88a14820b244c28c40f594321c22074c1050ecd0376095824a817b06bc09b408b81161762018c7050061022e01e868480632d3421a8055017a022c018808105162d4c4df8ad309d2106c2dc89cf0f8e21945a886cf0b6a2d1c05383730d66) (ReplayFast.packedGroup 6 0x13ca001cb51006e219400181af0c6e02f44708533169a074439287e301562d2a001c0050006002401b8b51169e005c35e80210e5a2b4c1a68787169a029c21a87e3078604541f84021800a000c0048b51169e00dc00b809d10ca2b4c1a6822100762d3454880470cee1f8c081896100e21c1c1c488f4801300dc5a88005169e000c00b86bd0012238c4708ad30412219454889c916961d2c57280210b1213544c1898505121cec19884f107ee13bc22481bb021e04340d84021969e1c2c38687110e1e196c2234017969a238c4708ad3069a21944e48299014e10d400b8ad3069a219401084d9014e0a6443282211062011c0e883730ed6216426d87ab030211fc191872b00ee01ec08e4021804207a419140179696103c3f1859b078616b44b085fd07960f3c31f84db043619f401282990076011c23f86a30b2a02c405f85271025000e5a88005169e2b4c01b834d04122194548809d05a6005c35e805b169608a401f8a9105a61eec001822100761da435184ab0ab219f40b28991105100fe04381c5043a01ac47987070a71005e6ab874f0b22082466780ed0b4e174c5a88005169e39c411289c9103a35ac1848a19095e11b44518a750916034454887bb15a600dc1a68e85013a3dd46728299014e057c1ac805902ea0f3431f801715222d3c16987bb13922b4c432800300761da435184510cfa05244638828802f0bec0d986251dfe005c39583990135005e760801700d20dc41088de51b760a9c01f8544802f3b047a98eff06b2029c14c874f0b2203b42d385d306122864257846d15a60d341dd88651daa005c289821115de2b946dd82a7003a18cc05d85db0cfa368c12e83510b4617cc0218094810f2d2c17d80a702e9016e35e88a314ea27242458ad310ca1a243a583930dc2260c1448330807f176c1a84017969a14e41a084c50afe1d92002c037002e2d34002840f0b5a1e1c5a88523059a0d2401588e100b621944e487e30b3625842fe84db043619f401282cf05e6128425188ab0cda189401f80b5017e02441b08546804b10d40538a91058e0f0c17d801d102e15a43674017800a2d4400b8b4d0d7a002402d8523041221944e4809d059a08a40128087059e2b3c56682f30942128c0f68531038a1a1436c80eb07d9021e04e8b51002e2d3435e89c9006e2a4443282c70cee23cc383853880d71af443288c1118e0fb4380867d01150096291802a802f00dc14c801716a2272440e805b000a148c1048a91013a0b3401282cf15a62d342078743115601ac20d85c10056128c0b58625092202cc27d85470aaa154446380930e0206fc047406b881e0b3405380590cee0594251816b09220cd403a4025859a029c14c8a910f76228c4e4881d0a460b1c367893f00b22bbc5728b4d033610d433b840f078623cc0c6847713462694221860b02ca0bec0e280750a3a0cbc4f781871485005e5a8805b000a148c1048865139201a42cb8025169a005c5578a91059a1d0c25081ed005614c417d8685038a05e41f6401796a200945a6800900d21e1c00285971146016c291820910ca2a444e482cd04521d0c250801703da18fc351808b0ada055c2708041007607541f683ab083a0bec22e849108aa16041374025806e2d440348787000a16ec54888a31392207404e80a700b2066c0128ad3159e2b3455785250c422a0424183bd0786153c185863f0aaa14fc0c3818902aa08645218047138900965a88a91000a00dc2dd80a700d21e1c2cb805b0a4621945a684350cde1d0c31f81ed0d4600942b684e104e20eac2c0830e80b700145a88523041221944e4803715aa1a245a6874b15de2b9402d88e1005602ac20782cd0d7a1684404886d0fee01043868711061a24bc4c28929019624ec460874680b72d444e48ad5000a00dc163884d169a1a2426c852310ca2a4440e87bb01a203f439580690b2e1e1c20782cd0c56026c31283b100b6219454883ab0b49016e00f8493013e016c2c0826a800b2d442918037169621340af88e10c5602ac043803716a22d2c0af88e1109a148c31580ab0d7a1e1c4e48ad50e962bbc16384d904122194548809d0b92001431385a50c7a036c2408099130626140e1809f04ce062429987ab0c920e7c198896f03762424127806a81332d445a584d9109a148c0af862b006e238405586bd0f0e08244e48ad5058e00142e4872d0d122194548801f037213d44ec801c810f1dcc10d872e800b1af42918865000a0b244b787f708ea021c04c83e90cae0efa055c9c915aa0b1c5a684d910ca0a64053843500421dcc10d80890bfa05a40dc817b04ce036c3134021969a10d4053829913922b543a58ae5058e1a2426c886500d21724299801d011214e40dc82b90c4e18f40e185110c1e05b200fc62b015618d40dc81e103b205ec2698625003e036c13680210586193a055c2c9020e02ac3fb415f806e2d445a580fd00d2034454887bb0e56272456a82c70e962d341048865013a19dc29c84bf11e623e40c681850c4e1694189815f130a0cc2104c3f50259007600e817b04ce036c2b64195832a2d320d5cb4d018a1f8a0bac3c10ab504b65a680c5078901ae4718b4b15220fa439586810a3e0f8c1e084ff0785016617a88f90882287a01bcb47006e01645a884d916961e6443185fd0d2d0176389812c80b300dc5a68431168e))) (q (ReplayFast.packedGroup 6 0x3b0401b8b4f1e820964738803f0bb635ac1a885b70be628642eb825d1cf23b8477b82b11ce23d047428f751daa368c50a858d03fe0b543c786f31dfe1f4a01bc02f1d8237946ab874f168e08c467281cf0b4e018c523850d169a005c2078359044a000c5a984bb1b723a147d08f751daa165c166823b006e00bc00b8ec11bca355c3a78b47046233940e785a700c6291c286835916a22a4476a82591ce200fc2ed8d6b06a216dc26485f30bae39e412e8ee11dee2d4473883bb00062d4c5a68017081e08ec7608359044a2d1c25d8db91d0a3e847ba8ed51b4604ac50a88c5124e16344d481ff0c320b540e382d70576180c21c8f6d1ebe3d2477f861e806f3d0c01b8ccf140235ac26485d7023e09741a88ee10be63bdc1588da30b6e3d0c7608ed5142a249c02181ff05aa1e3c38a86171e8e005417c81d7038d00be00b83591daa355c3a78de5168e08c467281cf0a1a169c0318a4716a200bc5a78e710bb63a1446c822500062a4412c803f1ad616dc50c85d71cf20f642f981c11e8212ec6dc8fa11eea368c095838b035629342f58ccf1dfe3b8435d87e11dee079c32a403f8f460fca017c01706b23b546f28d570e9e2d1c1188ce5039e169c0318a470a1a368c6d685d7023e3a1432f8e711cf20f642f98e8d00062d4401f8f43044a12ec6dc8fa11eea28046b585b7142a16342268ee11dee0ac4025801706b23b546f28d570e9e2d1c1188ce5039e169c0318a470a1a368c6d685d7023e3a1432f8e711cf20f642f9800316a22d3401f8f431d1a36e41128a011ad616dc50a858d089a3b8477b82b10976249c21a8fa11eea0314097802e8097333c35d81e705aa1e3c38a8f471dfe1f4a01fc68910ca2a444db825915be13d40f5810b01be27c434a88030ffe14f201bc083039a00dc026862c806f0314291845d02620a74154402f9e863b547388eff0fd21e3c38a86171e8e00542ab40179aae08940018b4d1eea3bfc01e8ccf006e3b5475f8d570e9e37945a3823119ca073c28685a700c6291c00b8e710bb60d4411288e100fe35ac2db8a190bae097477085f71d0a39e47468b4d000600f4667802f0c463bfc3f482d71d923b745a882590d2a21fc43a874516962b7c0e089b710ca36e47d08f750a66293c0fa803f168e005c4708b5104b21a545a58adf136e1a2443281eb0216200c3ff89f106c900fe7a081dd09de1e3c23c86f30d561f4c4d48ef3084a22f201ec4170329005e6ab822500063dd477f8017007a005c7a18eff1bca355c3a78b47046233940e785a700c6291c2868b4d086a3afc5a58225000612ec6dc8e851f423dd476a80c5025e28046d18d6b1b5a16dc2eb8a15023e097449383511dc2010c2fb8ec90c461f8476e80c10fd21e3c38a8f470fa63bcc7748eeb1302231473889a8807b333c01bcf431bca1d3c5a3823119ca073c2d38063148e143475f84bb1b723e8476a8a011ad616dc50c85d7023e09741a88ee10bee1f846d1802080673b5477085f70fc23afc45c8b4a804316dc7428a15124e010c76480c11ce21aea00bceff1daa3afc6ab874f1bca2d1c1188ce5039e14342d38063148e2d4473885db06a23a1446c8017199e0cdc77085f700062d2c00f81c1044a3e847ba8a011ad6073c5a384bb1b723a1476a8da307160082017cdb9168e3a140218a25004b12b435540218d76077200fca9115be0eac08540179d7e355c3a78de5168e08c467281cf0a1a169c0318a4716a239c42ed83511696070477f8a9105a62d3421a822500062d4c7428fa11eea3b54062803d07fa280451b85e10bba35ac0d785b71092286410e81e30bae1c9c2f9825d1cf23b847468ef7144a1fa476482d71dba3bcc3e982451ea50026225871e800b00ec1bb840f059a148c1a5400396a2272401b801700062b54163400396a200145a6800310ca02f43968009006e1af43c381711392005c163856515a62d3c29182391049005e0028b4d0006219405e872d001200dc35e878702e2208c02580a7002d00160048b511392000c01b817f000a014c21e8299014e074443288d10a6606bc0b88b4d002e0b1c2d985c10aca2b4c5a7852301ae0d9c253891c802f17341ed836705ed00265a58009006e000c5a880050d7a21944e48ad50e962a4400b879907520c9c32e8a79069d005e01b800316a22d2c00286bd10ca196439680bd02e21a245a6801710ca00dc0018b51000a02f400486bd0cb21cb44e48ad5058e016c39788e3169a10c426c87ab00420c8c05480c3077a02240ed836906ce1fc200bcb4f0a46213439780370cb22d2c4e48ad5058e136400187ab0f5a0c8c3958b4f08622d2c56a801f0c56076c170857f07c6207c2024009806e000c5a88b4d13922b5416382a10012000c5a88037000a2d3435e88650cb2272456a82c7002e0e1405480210bf900260048b4e80431eac3d6872b052e00bc16d4017807a105c2188a910bfe0ef41b4836706a60d0c3ab87a309821002004c03d082e00cc21885230cc22904181835d06a60b0c02b836f014a06a4234400593922b5416384d902fe014c05381d110ca2d3429985ff0f561eb408d83228007000c5a6800500061e64431803716a22724548883311c20c9c53c83a915aa1d2c5778ae500120fd40ca40098d12002435e889d072621e437189830d3d00261b98047015500165a5840f0b5a) (q (ReplayFast.packedGroup 6 0x1abc010825915be26dc34488651522007c47088ed0d2a0f441f289f10ff9008677f87cb1eea008423c80e6804335ac67282251aae3b54355848d144a113477085f703ba368c14040179aae1d3c67281cf0b4e018c523850d044a35ac2db8a190bae047c0018b530012005c75f83511dfe3d0c5a78b4711f61f2c25d8db91f423dd476a802119f633e43e882f90e46080c7a9844b0be61f8430084391eda3d743c787e91dee3b8410a8e7b124e368c50a40219d7e3d0c5a78ccf1ad633941128d570d5639ec10a8f53006628946d1822c802f2d3c291840f0b2e0b14166846106a900260048017169600840e887e2805f26dc252401780122d4400b86bd0041005e004800316a6007443180170b760a640538b4d086a022401081d10d821afc3928061073606e40c9817b0e6e09ec13340218f32218c299401d90c61b9c0e94009803a3d045a78d570e9e08946f280031f423dd476a8b51077639c40048b4b1d820d64010802f092e35ac21f822b0d16291c2ed83510be600dc5a6803c806f333c18480f504ba3b8477b82b11dfe1fa4157402f804200245a583591d8200745a78b511ce20eec0018b53169a3d046ab874f1bca005c2dd8e851f423dd476a8ce50356029c21a81cf199e022401b8f530bde1a2c73c8a471d1a011c2ed88d904ba02dc0ff8ee10bea00ba010c00916960d64760801d169e39c4432800316a62d347a08d570e9e08946f280170b763a147d08f751daa08c45008ce51ad610fc11584350b6e169c2418a19004212bc73c8a471d1a176c46c825d016e3b842fa8ef705623bfc3f4878f0de61f4c0ff8a250e622312004c01d169e2d4473883bb1e82355c3a782251bca000c7428fa11eea3b540258497046235ac21f822b0d163bfc52385db11b200245a6803c8013333c18480f51cf20f647a980091d7e0d642f987e10c0210e47b68f5d0f1e1fa46d18dbb1d0a3b5407a8a151cf21634746844d1dc2188a025c01d169e2d4473883bb00062d4c5a68f411aae1d3c2c88de5002e16ec7428fa11eea3b54672803d014e10d40e78ccf1ea602242d385d30636012c0018b53002e16ec33b8adf0d1226dc5488865076e09641f2869511c229b44f684e080971a2c5238037023e197c77f8e7907b2002474680471d7e113438140479d0a3a346dd8e710b1a289425681c880133d047428ed51cf209747468ee1097a17dc51287e11e822d3c00a80e31386002201fc0a7086a134201bcd57039e029c14c82251bca16ec07a806500420a9413284c5040e1f22010cd571ad616dc1e4401d969a005c01b801d059a000c5a985970a4619bc026802100560bea010c0a7053216ec262807502d60904316849c803b21945a68b511522005c0018b4b0d12012c470801d0d7a12a405e853914b6086c01881bf007e013402c401d8096238477f8b4b006e21940018b53169a2d446f280170b763e847ba8ce5014e10d401e8089199e3d4c00e81af06e608041f08d6b0041007600b8b4d006e000c5a98f53009600f466785bb014e10d40448b510cee0a6467288e11dfe219454885231bca3e847ba804700062d4c01b8017053216ec5a680a7086a02240268f53009600f46678ce511c23bfc5a88de50eaa35ac7388d57039e08942db80f51cf21d3c3458a471d7e09745a58adf0bde176c1a886891b762194548852300062d4c00b85bb1d0a3e846d184e109ea18f409981bf028e18ac31d805b003a1eda023c0211ad61e8c2c188d106e603544e687610a82074436b804703e60cbc099889f00c2271419d810680b32d4c29181610c5a06d431d84670fee02340ac830b0dda054c4b1896e80972d345a880590095016e76a8ee10bee188c3f482d71d7e3b2476e8b4b1eea09143e98ef3103639c41ee40598d7a21940018b531522005c2dd8677013a23cc383853880972d445a58689006e21940018b53169a2a4400b8de50b763e847ba8ce5014e10d40448f53007e333c77f804b004235ac3d1866313961b42010cf431aae1d3c0e7868b148e17bc75f8dbb044a3a1476a85b701ea047c12e83511dc200cc2fb80430fc2052c17c81b31b460082025cadf0756138201fc417025900de0018b53169a2d4429180170b7610d401b8597081e120c01f87e3009601aa01fc00316a600dc5a6805900062d4c00b8b51169a219411885bb0cee280400f803f035e016c0fb40599d823bfc00b85bb046210d4241835916a2029c01e8ccf1bca355c3a78a01087e169c1128ce51ad616dc50c84af148e19dc1158a911d0a3e847ba8ed51ea602746d183c900b2047c12e83511dc217cc77b87e905ae09143e981ff00860b4467d82f9022e03747a1873480d71de4067893680b7205c1f5403780062d4c00b8b51169a219411885bb0cee28045488b4b006e2384471804b007e06bc0fb8533102e1afc14840378006005c5a98b4d10ca08c45a88b4b14022a4400f803f035e00dc368404b91c22a4412c8695068100fe3378435014e0a6429185bb007e0ff429d80610252012c2f084b7067605ac3298625020e01e409289d0809716ec053843501120a640308907096d00fe0268523019e258431d862d100a1a1a01bc9cb14c5005e5a38b51002e218c37381d2805f3bdc13940179bca005c1ac8d570e9e08940018b5115222d1c6dc8fa11daa08c467281cf0b4e14340318a47005e) (ReplayFast.packedGroup 6 0x2d4c1808322816b339439c80b48217016c6e141018f3e11aa07fcb5108ea0e045a340fd924e0b2c0a540f78d36086c09b40f38e3226ba077c003168503ae12c874481cf186c3d240e386b2152a06ec19f08f103565a782c901a9035e0db83e90d8500d63f4803481ab13e408340d185d618b2065c7ab0a6500d676e8034818b1eb418a40c390d61e6429940bd9eca3d9c22b820309ee04fc05e40c187062d0a05fc0c7010502f60a08b5c816735a45a18ccf1aae0c2405940bb8f6226a2059ca150df202ca00dc01b01e61f62021c0431d91029620d85bb081900d67a98f43126a2d445a7844b006a1f5c7b68f471e862d3c5a88f53006a029205ac2f905a102ce6678a150d5a12c424480f108f102c608b86e4815b39c414040ab856a09fa052cf59011e1ba203dc07b0525027e7ba8486813721fc2904099844a1e8204ac0750525024e3028f52811b3d1c04640919ce2176a047c78f0c0502363c78f5e81173b8c77c40879dc217da042cee11df1020e2c885d28017002c2e9407f9f3e16f203dcf9f0df501e67d085bc80ef3e842e140759f421bea038c9c1049501ae2668b48806f00dc5a4403f801e00fa033c23b1695019619c8b4c80c703542a04047808e2d22030c4b31691016e076857880b3265c44184e680af2d1c58080ee807b2d3401e405195261e8c535404b86a217d2023cd57087e073c43d86df19c900de2db85d0805311845a74021881e20ba009ce8519ca004c35d400788760464003400995aa18f2002c00b0ba6368c131400380062d3401e4003969a00844328de51ce200a45a5840f0b5a136c29c828b000a0e9401b8029169621945a6840f0b5a136c00283a50a722d340018b4b081e16b44328b47035a002201bc173199e2d1c5a78ad3069a000c0d68003169a2d2c5a38037044a3bfc3a68f9f008d00261458b4b169a1bbc3f1861d022a134a002cde51ce2333c0108865169a000c0148b4b081e16b426d81ad16a23bfc21a874d1f3e00245a680291696103c2d684f300062d340148b4b0b360084432840f0b5a14e414581ad09b6145c01582cd086a2d440028b47014e2724283862505f61dc42514009969e08443b18b47083616d40048483046613cc023cf4116960d6476a8ec1056a16446b58d73060a169c2e9831b0d16291c2ed83510be61f847428dbb1aae0c2450c8dc3072900a64328021005204dc5a88047080e000a023c7730996246410d402980422d440148b4f009600845a888650a66011c3b984cb1232086a025c9b910ca01a436081e907f1011e0018b4d086a2b5434488650b9219ec3a684230c8d00a6010868916a2011c18883a300d200a2023c0030a2e2d3421a8b5100422b5434481ad109a18ac0238299014e012c0e880690d821afc3a4877d02b6152411383230bc6177c033874b058e16d41e1816907aa06e41c381e50c4a01e428185cf0679012e0108b5110ca14cc00187ad0f56101c191404780422d4426c8b46800b379466782b5004221945a680031696103c2d684db1ad635cc18285a7044a355c1848a19095e291c1158435067e033c069845b059a06b42cd85df0bc608143a68f9f06b23b046728b511dfe3b5425d8af704223d0c6d183c9023e0d442f987e100962d44001851716960014023845c8097012c2cc8a1519f633e46dc80ff020203dc26981a70a560664044404b96960d647608f5316a2249c73d82151dc23bdc3f4878f1eba181c2c281ff0fa63d1c3628f5905ba27242838f690f9a11fc2314047859e1b3a01bc4310a9a05c4509402980520c8a019c0410db500b65a78adf09de196c0d14021969a000c5a985e500420a0c1d14021969a10d40018b530bca21940d683fd05061d3428d804d040a25840678533169601241268a5f14b20f9c34484230816062c3b686e10dba14ac01c86ef0082008435185630936053c5a34021843e07c416c85b9010900764598444802f12b40a54013935203944878726801314dc029843d0532083c18f8595005a284a001cb51002e004c3cc800316a600245a6801d0fce08fc105401d80261e6443180090462014c1b94017968e0074009c00316a600245a684310092005c08880330b76004c00c82e107ae0f7c111809f0bfe015c01088650d7a08c401b82410a72193c1b5888100a20d9c1d040338042219401987a30d9100ce0108865017a008411886bd10ca000c5a98009169a10c402480170b76012c08884310b7619640b880470066094c1de808906ce0a6a025c4c5169a10c402481110b7600cc029860d06ce0e82024cb4d082a1774202404782e2085c019c221006500de04f804904d100ce1ea82e08043000c5a980170b7600240bf8053053215dc0e88b4d041621643588b5102c20c2c15e8b4f15220eda00bc017168e08c200fccfb0e4633e200bcb4d1aae1d3c67281cf0b4e018c6f28a470a1a08945a38a011ad616dc50c85d7023e005c76083511daa2d2c1ac85f300062d4c4328b51001210f40298fa11eea013420785ad057a14cc14581af139e02b47a983bb1ce2072c7708ef7003e200413c825e803f3d04158860108723db47ae878f1dfe1fa200bcb47169a28045a88de5002e000c0048b4716a223ec6678d570e9e33940e785a700c63794523850d044a28046b585b71432175c08f8a910f9612ec6dc8fa1136e07047388e790bce)))) (q (q (ReplayFast.packedGroup 6 0xcc6b58005199e0ad404c868b1bca291c0728b490746355c1848049044a03d412e804b10ca2d3429987a9168e013414c8e851b762d443a98eff0a0a39c40df86b90c76005c2b3854b0c4a1fa416b8f5300461f5c30d8da3015901667a187e100b2152c3f4807f0fae186c04f8e71044a355c6b58b47053218ec2b38da30c4a02b204fcb470b76232c54881bf04820e6c1f483ef12b623ca02ccccf01320c2407a8b4b16a22a440648ce51d0a36ec75f80171ce21ae202acb4d00a22d240198d6b000a333c15a80990d16379452380e500922d445488e851b7601145a5875309723afc77f8865169e3d041dd89b7051e0c647388d5701ae08941848ce501ea072c35c804b002e1f842a587e9011e01e41498075027e24d47a94051850601445a4804900a901461418b49169e2d2c56f811880672d4402288cb152200cc02888e30c8a253c4794051969601140198b5111960b944a9836280672d2401986c1078d00ce5a4804516a201643d18a9116961a2405886bf0736125439084750ec200cc17681fd00a228c40c1849e80a32d245a88b4d01621afc1cd87a3092a018c024804511960d8c23a8b4b00660bb41af8b47053206ec0e88b4b0d1216b4053845312ca207c38e87ed0a6900ce5a88b49169a02c435f839b0f4612541af804910ca018c028852303a22d1c14c8b4b0d1210d4053897308a6100c10081f30e4600cc44f4055968e2d2c11f83fb013e0462028c04516922d3c5a580e911a101265a4886516861e8c02486c10a65006e6dd8a070036005a024cb43008a2d2c02482e516a2232c4a98362809301145a48b5116861e8c5a38b4b0d122d3443280a50d7e07441cd84e3103a1254028828b08ea1d8403180fb16960bb45a181d10d7e1af45a880590f462a443448973086a16b405380550806207c229855f0a5a2b6c56e87ed033a0ecc024817712ca121207dcb4316a22a445a686410abe043421a840281d32d4414786130e8902e666780ab1b762d1c34688cd0b8a243c17881bc81632d243d188650a6502965a188d081270a3c2e781b68113096425a81b6810f03a447a810f016100765a58adf003901ee49d815709c21b943da825680c32d4446585e88093232c1b183e8808b333c15a8b49000602ac2d3808316861e8c5a88a931daa21945a68eff00922d4c39689c90fca339473884350426379403088d1108a0c6c5a3868b0d8207441458a470fc61c6c09389730bb62d2c75f80550d12029419181110a763d4c42c804500c604043b08d5708461f3c1178b4f0abe025c086865f0d720974101844b02721a9403d40499692000c5a1804916a22a4c40e87bb13961d14468404996920124432812d168e183404381d100062d0c3d184e306d2090a043c00316861e8c4328532810b2d2c3448b510c261d1407d812e80932d345a4800316861e8c024840f0b5a1fba024cb4d1692000c5a187a311c216fc21a804919ca333c15a80ab0b4e020c6f28e7106363a1477f8b51152635a476a886516963afc344815b0bc209dc2fe84e3017204b44e6847500c626c43b087b308060a2c5a38dbb0d1602946ab822f0c5e1acc0538a47012e016c02a808911b2097435c855f046e021c00b810d0fc23b741dc80850125056e5a68b4900062d0c432874909b50566344893309c105464fb81508123148c5a8888904061a0c415803b0442077c3fc856280b73a1466782b501da169c04885ed148e12b402d41559d0a04e473886b8829f1c9c04a411380560db4263882080f71f843f4807a815b36ec5a38ccf0159042e03e89c4812f35a4667830901562d0c07a86ad1ad2333c18480ab168636ec04b80f50226042a011c0231e8601fa09bcccf06123a1404c89fd119a1ae4012402d969e26dc0164025999e010c0128a06810f04dc44c808680f724d4047807a829b05345a54017999e010c00b8a06829b0bbc17682ac813f117c24d40938fd21f5c03fc08d012601e404f829280873a14021407b80fe04fc03d409f80ea027c7a986b4812b1064503814901c60252008c6010a9600420a0cf69028105261ac804a828f04fc5038542812b1f843f4809482871fa407380238046181403c829300ea04fc3ef401180f21fa40088292812b24d40478077027e0252008c935027e01d2007c00f0022294a004c0091689026615a80990155027e7b7809e82833dbc24740779eda01da09fcf6d013d02de73d85e680f33dd403c407f9eea01fa043c0b7010d04e605b85f2826f02dc2fa405b80b612ba07bca19095d007e00f8b4281af03dc5a440c38736035a01fc0c316910036006803e81cb0adc04840ad815a1aec07282f0826b333c07683091432370c2d8825d095a0cca098c7ad028504be5a58adf0fb904b6001875f168504a65a28689130a04d2089c73305e10436086811281771d140a640139d0a36ec5a38ccf0176004a092c68910ca0a3c27e411990ca2d2c344856d09c2142c24040ad9d0a052c39e80ac81fb21bc07e402182de00840d940fd8faa18c43a0409b932e026a05ac75d160228b454889b70da502ce5a18d6b0231007e67280b31ad2355c66780b5003e03f2090c865100a09643bf81ea81972b4c0658758823b10c4173823c816b355c6728ccf1ad202cc05a8246817b0dec09c8295017a049a08cc2250ccd045e5a88a9107c9013e02781208223) (q (ReplayFast.packedGroup 6 0x3e2002c023044a2d445a48865008a2d3c02389b707763d0466782b5004e00346f28eff169a3a14548802f1ce2355c076868b148e039446c804d016235ac18480f50d7200147428b4f16a22d247388ccf005e355c0768de5004608946b5830901ea1ae415a868b148e236401380e5008a00ac011823f16922d445a789b7152212a43d48ec1168e0a6402288cb10ca011c1dd8f41169a003477f87e3022a135c2698001043619f40f58f5302a6053a002cce50a661eac3d6823f06b23d4c04e809f036a0004160821b00923b040028095038a1cfc00a82e30945012633e8b511196130c13a895d12ca021c2c7404780d2032c3d68532806700343b2402b96a2033434d809280472d245a187a316a22a4c5a6800d008a008c36086bf03a20e6c0238465092a14a4309876100c62d3c09982cd0056192c15181070af600ca023c283004500ce316810b03f9008e5a188d080232d3406783fc801b2d2400686c110ca1eb4299400d969201240e88045169a003400880231e862d3c5a584ed16a208d467284bb0ea612e43448ebf1bca3bfc66782b5009a0894027843700a6100c02a87a30f561e6410d8d6b04560b946ab8047000200cc01b8e710b4e02bc07b8db900ae291c4fe84790bb6233435581cb06520424025854b0fc21fa403f87d70c36368c140405596922d2c006804509da2d441cd81a1008a2d245a5800d09da2d441cd8a9107d2298a027cb49008a00340088023169613b45a8839b16021a244328a911196026c02787ab0f32086c17283e901860414536805513062614496809d049212fc29286a715061ff42e581ee80ab2d24022809b16a2232c5488b0116961a24432809d049223cc47c84bf13261b340be82ef01e614ba027cb5115222d24022800d169613b41cd8a6307d20682024cb4d001a08d4027843706f2333c15a8b49057a21ec6b580990b4e21fc43a80450022008c7a18b4f169613b45a8839b19ca12ec3a984b91d7e379477f8523044a01643d5879904361ea41728d57045600044648e71006e012407b8db9148e27f42ed88cd0396012c3f080551306261420180d909ae059c7a981170c0203541ce807910aa0a4c35580750652051a02ccb4910ca14ca02ac52316a22c045a5868910ca13543c2876d0066010434783450ac618d40e1813d03761e2c3e2404f9696013c5a8804511962d240068011057a00c443f887509da0e6c43280550f560fa425f812880ab2d244328532809f2d2c3448b4910ca1db426a8b51008a232c548800d00220af4018887f10ea13b41cd804f0f560b941f488f1097e065c4d7897a809f2d24432853280472d2c2768b5104b20fa4044401196861e8c43d886509c500360068b490d8221943d68532801b2d340068b471692219421b80110046013c35e81d100aa01ac145805900a604ea02ccb491696100c3d58b5108ea2734022868910ca2d0c54986130ec2018c407805100b225444a9836280b32d2c1768133029a0dd42b8857b049e07f402f815080ab0a0c02740518a2a04342af404f9692008c3d587ee80472d340068b471692013c35e81d10046014c09d4023808a2d2c5a48b4d168e0034008802316a2272c06f8b430f461252027c04516962d245a68b47001a00440118001009e01145a58b5116922d345a3800d0022008c4e580df16861e8c24a404f80a610dc5a3823f09be046c26b871308061352024c053053210dc0b0804d09ae06d424c84030142017426a402385ca10dc34488650e8a0d6c0db80bb11a209dc29c81bf0152008c5a185230f520a2c316805302c218ec0b881230932202405181a680672d2c4b58592804f368c05f4023886e034c027401196922d2c5a785cf169a2d245a58b4f15be003421b8eff008a0b9440a802300222d3c5a18b4b15be2d340068689000222c41e9823f06a900463a281b7008a2d3c7388de5199e0ad46b580990bde1a2c52385db16862d2c5a889b707763d041bc8b490ea612e475f869b04ea0acc6728d57044a0c247a980f50396012c3f0860100f20a4c03a813f126a1fa42a58a0712ca0ca4008824908f1008e5a48b51136e207446881d108060212008cdbb1aae08940a5400d9692219400687ad0d8214ca006cde5006635ac0248b51168e01145a48b4b0ea612e475f8b4d10ca004448b82e5073611d401186bd03a2009c5a78f4300a217842ee80550f261cdc00640558d7a33940e88b471dfe2d346ab8225086a16b4053840b017a3d4c00240518506008a013cb49008a2d2c00882e50b9d008e5a480451696004448b891304362194299401196962d1c0248051004601547a18b4f16922d4454886bf07361af467281d1169a17742f080331ad601143a984b91d7e379477f8865044a01340b0801108ea1eac53584350b5a029c20580bd1ea600146ab87b9004e1e4a008cb4916a201143a28001036a027404f400d801a009a002cccf056a02643458a471d0a39c446c800501ca36ec5a3830901ea0a7c35c804b002e1f84008402783122d1c14c8435014e16ec142802704ce15ec3278587060e036a02acb490d7e01142828124804701545a68051169200cc6b58005199e0ad404c868b1bca291c072804916a22a440228b4b0ea612e475f8eff10ca14cc29c83a30f5600c46ab80c9044a01343d4830919ca03d412e804b00b23afc0228b4b0972) (ReplayFast.packedGroup 6 0x645a58003169e29dc14780fd004600b2012c011168621943d18286803b2d2c24d801d1275008e26181b680232d440008b4d0bca008c5a7845900322d2c4328003035a0afc1278105004a2d34026800100322d2c0118b4f08b217940d682bf16a20014548809d10ca000c465863b004201bc0084025968e064410d8532804700040018b5100322d2c0028a9115be02745a685e510ca232c026802111e6110400883e7031600e41278441128e1e6a010ca610a6500663a68000802b126c08c4005802a00140008015169a17945a1820d08e211cc0fc40178d4211ec0c7401580062d4400a8b5100061d4c5a9401596961a5c5a48865018a104a007cb4305fe1a6c237400d80ee050403a82928013152c37a808a800f2d4c0018b5113920572001c00316962d145a480ef1692219426d81d10fc5000e5a2800700062d22003cb45000e2d4c56a8689199e0ad46d180c71daa2d445a180ab153a15745a48de50b3e00245a684cb10ca09f45238eff19ca10d448d891909b61b5c1c786690b060744128840f168e36ec05c81f70602274c30987611d7e0b1c08f828b003e3d0c02888590e3625cc05b83b906d2055412e80430fc21a9401a400b801602642d540079692001c0018b44800f2d145a18005969a00042f2874911a100065a28b4900022d4c5a88045018a272457a8b4d0ea62d2c2078081169e216c16683af10ca104c1da853a800300145a480c1013a37940028b51001a08d45a4800f03a201940608225199e1d7c6b58099056a169c35f86c1073601145808a911196001c2918b4d081e0b3400a829101c2064c6ab803701ee291c672822b00b6238453187a9009a165c0148001036a3d0c74280691dfe219447887651ce223640b28f5307ca09240c384790cea1ae400c857b00fa02444e28491026605ac2178095002e3b0200cc52316a20a8c12a813300ce005e0ac8104802b2d445488b490d821afc1cd804510ca096407583e9051e29b41d5837d13e607b42704007800a2d440068b49001e074403280c115221b0435f839b008a2d3c12c80eb07d229b404e8b5104b20fa44658a9111e223cc4c98a7516a202d404d8a9110ca0694155807113da0cac4f48006801f39c40028b49057a21ec5a18b4d009a0a2c006840f008a219429987a9002a0b342cb8523001e0194067862d00320e9c2768131043600a40008354801f39c400a800d199e0ad40028b49057a21ec6b580990b4e020c6f2831b1686089401f8d57006e03dc52385db10ca14cc018823519ca12ec5a6840f1dfe3a1446c801716a201144658a911ce20054291800d0b2e0b345a4800510ca14cc3d682bd169a2c04408800f0c5219944e5806d0f7e0e9a00bcdb9002e2d4402288cb15222d2443289b702620df40f683d103d5005e7a1801700422d445488b490f5a1eac5a1804d008a2194344802705ca13b4061821b11e20e6c1f48777021e29b4499807a80433b0409a81370292368c07187e10d761fa4073807e803305ac039849c802b333c15a800516920af443d8d6b0132169c0418de506362d0c112803f1aae00dc07b8a470bb6219429987ad046a33940228b51160212ec0068eff169e3d041dd89b7008e00545a88045169e26dc00288110c5100566dc89fd119a175400a837902623b047a9809506521aac07f80dc802b37945a18225199e35ac04c82b50b4e001401b80f7148e12ec4fe88cd0baa2d445a48865008a011c1dd80830636176c11a8ce5001a3bfc74281310d723b041748149004a1f8407187e9011e01e41498075027e02340738da30d75003e402881116a226dc5a487ad0f5621ec5a1803110fe21d40228b0110ca2a443698a29024204ac1c688e10cb623c453689050e7500165a4800f0d7e2d440198005001a0744032804500462d1c3608b4d02c2013400a87ab043600040da809d013d00565a4804d0d7e2d44360839b1522148c02288cb0b2e0b345a3840f10ca138c2328a6300621b5c1a483e9088211d437f88f506fe243400c817b03761a0c00a85710af6034200ac77913f227cc270400f800a008c5a38b4d001a103c0b0801506aa003c166840f0a460d4c1a440159692008c5a6800d000a00540198021008a01342918597168e103c2d08041004e10ac1d385710af618b40bd82ea804f1eb43d585230b2e0b344328b510d120b943c2892f1262146410d81bf0c5a257a00bcb510a46165c166840f008a1d4c4e480670cfe044a00acb49008a2d340068023000a02c45a3802116a221940238f53002e2d444328a910a460b3420789990056027400a401799ca3a146678d6b0132379411287991aae0c2407a8e710d720ad43458a47004e03942918dbb1dfe005c5a48b51136e2a440228865051e012410d40179d820e9c12e8149002e243c07187e91b4617ec35d814280432d244328532802b0c5c1d381c50dfe0fb2002c00d000a2d3420785ac800b00cc011800d000a013c0178023000a3d4c006806500a6040c01d8de5199e0ad45a487a30f3210fc3458a470456008c1128d6b1aae0c2407a811f169a0de45a88865008a2d3c02383bb1e8236ec5a3800d1dfe005473880211d82175404a8329124e368c059404f969a014c08d804f0af60eb201dc3770076058a027c053168e103c05385bb098a046c08e82c1068d00be5a488650a6500563d687ab0d36))) (q (q (ReplayFast.packedGroup 3 0x7a00ec00108b22d342f2849b0c79005e002886500322d2c3448011168600945a380010042008c5a88003001e1d4c00a801308b22a745a685e5136e1d6c1768017049a108c00e8396802f2d2c00180010a361a245a685e516a2232c0fd865b002d008e03080028027000c5a584b9199e35a400582b501561a2c0028de5148e039475f8ce51aae025c12e804b1b762d1c7a98b5116862a7477f8e85169e3d041dd89b70fc21804738875b0d72006c00487e9126a003435a87d70c36368c00f8012802b00040128b47004611640018019169600445a1828d16a20bf41728b4d0bca0052011cb5100222d0c17e828d0f46) (ReplayFast.packedGroup 2 0x24078800f0ea6004c22c8b4d0bca126c126893b072d00260018b4b000a2d44007875300262d1c7a9801d00062d2c25c8ccf1ad2002c15a80ab0d1600146f28a4701ca3afc6728d57012e09740258eff0fc22d441ab86011b762d1c5a18e85149a39c435c801b00121fa449a800d0d6a1f5c30d89a91b46)) (q (ReplayFast.packedGroup 1 0x40a24005800607443f14003969221940028b51000603142994005800600645a58011004a2d1c5a88005002a21943448b430002008401180171e86) (ReplayFast.packedGroup 0 0x5a2803d000a2d2c003800303a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004009000000400002000000000000040008424000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004009000000400002000000000000040008424000410200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004009000000400002000000000000040008424000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 74, 77, 82, 87, 102, 157, 178, 204, 207, 218, 235, 250] 0x400080004009000000400002000000000000040008424000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
