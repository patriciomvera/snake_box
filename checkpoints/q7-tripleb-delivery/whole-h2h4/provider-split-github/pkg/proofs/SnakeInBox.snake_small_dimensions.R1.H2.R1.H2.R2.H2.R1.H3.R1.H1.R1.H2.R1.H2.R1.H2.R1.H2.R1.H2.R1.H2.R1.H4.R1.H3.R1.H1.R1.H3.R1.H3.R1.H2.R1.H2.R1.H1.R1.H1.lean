import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x159eac556)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a453889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be2844f89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1656c3584)) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x122894))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x63e)) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1822844f821) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(finish h)⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1606b9296)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15687c)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4888f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f8ee)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x14624c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c45782f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 50 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15d6b3564)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0x1021e43a869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x112a23)) (.fork (leaf 0x1e22c4578a9) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f861) (leaf 0x123896))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x107145) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16626c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2d452895) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1626bd578)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121812))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18ff1862e)) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1762d459833) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x173ee02a0)) (leaf 0x19631461883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233448851)) (.fork (leaf 0x1922a444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1121cb)) (.fork (leaf 0xfa1d439855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14a864)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722c454889) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1538f6)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10f1e3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1686c929a)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xee19c23827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1cc31853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x10d1b3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1616bb574)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x15787e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x150870)) (leaf 0x2023045e8a1)) (.fork (leaf 0x104169) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1c234466891)) (.fork (leaf 0x15224444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15e6b5568)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x10915f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2b45582b) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1558fa)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4781f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc48831) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0x20220430841) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1662ac51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1722dc598a7) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1646c1580)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a163) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b9)) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437869) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4c821) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee65ca)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ae35469893)) (.fork (leaf 0x15623c45883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a23346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2644b893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1722dc5a899) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15aeae292)) (leaf 0x1822e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17aeee2a4)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x17e2844f897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0x15a2444688b) (leaf 0x12689c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x165ec4586)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021fc3d83f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1131e9)) (.fork (leaf 0x1c22844e899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c63897)) (.fork (leaf 0x340580a012223846010) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x1e62cc49833) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x160eba572)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de344678cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1887092ac)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x16fed829e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x18628c41803) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa25449815) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 50 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15deb4566)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10415f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e42c839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x181efc2a8)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1161f7)) (.fork (leaf 0x1822c457891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x20220438861) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14c8e8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2b45582d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b5)) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1518f2)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623445883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x10e195) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6704e)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15ceb2294)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1422644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e6f52a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56831) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x168eca29a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x161ebc576)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3446788f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x114a27)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18bf102ae)) (leaf 0x1101c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4e891) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x172ede2a0)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e234466891)) (.fork (leaf 0x15226444809) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 62 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 55 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15eeb656a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842f85d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1857032aa)) (leaf 0x1111c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea35469895)) (.fork (leaf 0x15e2444788b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a433849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x14622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x1722dc59837) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x164ec2582)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c31847) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d875) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2bd)) (leaf 0x1d232462889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f891) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1776e75cc)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15229c52889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 56 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15a6ad292)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a6ed2a4)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x13a2444688b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x165ec4298)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1a22c448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x160eba296)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10218428821) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62b45588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235462895)) (.fork (leaf 0x19e27c4888f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17a2844e81d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c48851)) (.fork (leaf 0x18624c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12b826))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15deb4294)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021e43a859) (leaf 0x11f80e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc568ab) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1141f7)) (.fork (leaf 0x1622bc54831) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e841) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15629c51883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d44a835) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14c868)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2b3)) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x151872)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x11e23445883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2b452825) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646b859)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14a8e4)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2781f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17def42a6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1686c9590)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227448821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x161ebc296)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b62744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1578fe)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128820))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1508f0)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c234466851)) (.fork (leaf 0x19224444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x1ee2dc59837) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15eeb6294)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22844c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3983b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762b4558a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x184f022aa)) (leaf 0x10f1c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1aa34c62895)) (.fork (leaf 0x13e2444788b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c4568a9) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2844e88d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc51883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x164ec2298)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6388f)) (.fork (leaf 0x104a07) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1da2c45688d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2bb)) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f891) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1776e72a2)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d639471863)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ae35469853)) (.fork (leaf 0x15626c45883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x73066)) (.fork (leaf 0x1722dc5a839) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(start h 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15b6af292)) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22a452889) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1be2844f88f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d86a)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1161e9)) (.fork (leaf 0x1422744c821) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110a1f)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1616bb296)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x188f0a2ac)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2d459893) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1706d929e)) (leaf 0x2023045e8b1)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233464851)) (.fork (leaf 0x13224444809) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15e6b5294)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10815f) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15587a)) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b42682d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c457891) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c2344678c9)) (.fork (leaf 0x20220438841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5382f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xe618c29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c629c51883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1646c1298)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45288d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b7)) (leaf 0x1d232463889)) (.fork (leaf 0x10a16f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x176ee62a2)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a23346588d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15d6b3294)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6985b)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718a5)) (.fork (leaf 0x17e27c4d897) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1822c4578a9) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca592)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346584b)) (.fork (leaf 0xee1cc31853) (leaf 0x11a804))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16629451883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1626bd296)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3446788f)) (.fork (leaf 0xf61cc2d83b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x18c7112ae)) (leaf 0x1151c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844f89d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1736df2a0)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61b435863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234466851)) (.fork (leaf 0x19226444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1cb)) (.fork (leaf 0xf21d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14b8e6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1021842f821) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746d89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762b45588b) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x185703604)) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e2444788b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456891) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14f86e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422744681d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467891)) (.fork (leaf 0x18622c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1656c3298)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x122814))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17a2b45282d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bf)) (leaf 0x1b234464889)) (.fork (leaf 0x1021c434851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x14227c48821) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16228448889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x152874)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b839) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9226bc2b1136a134e4f182ea899f19f45f844c995921dea263c0e901d60ba225fcc510fa912f64ba897905cd12ee1158c3b044d12e61f98bf085632fdc4d882b1136912de24d84b387120e1417244a797e20ff404380cc89370bec1e4438f871e0e34172448b86b60d841744485a16243021d4c3a91dcd120e1d48ee488fb0ea4771447b87523b8223cc3a91dbd0c8e1918dfc88ef0c8c6fd446b864637e2234c3231bed119e1918df4867f0cfc6f74443867e37b221fc33f1bd510ee19f8de888730cfc6f343438686373221bc3431b9510c61a18dc888470d0c6e344218686371220fc00b1b790db61b68d6c883b0db46b5441986da35a220ac36d1acd0cf619e8d46868b0d1469b4407868a34d21a4c3491a510cde1a48d26864b346419283371a1510061928d0687cb2fbc45542cd97d20b32098cbed026104665f48118814f2fb4053406397da018a1f0c89717f10f2e5b885ed0fa90f261f583d8878b18ec5dd8828875f2fc402480cc875b1e14375874a87571aec35e8c0887533b6c0008edc86f7021c03e437795022a0c173437597e60ca401a833086e31d2c63c8748869734fc6a080978bde025c5fb43439b820c446e1433f9bc63794097c12f17f50ce66e78c371ba10cce6ff87191c010c8e6f883151be50c866d68dab1b0630c46c2400b9ae2002c1ac836d1b4e0c846ae8d6d1afa002c1b6833d1b4e0c846d48d911b26360c6c28d791ad60dc46ac43219b32353c6178d5080170dd41bb836d1ade0d646b0834b1a9a0d1469e834306460ccc19c833f0642002c85f90bd1999002e0058cda86430c84674433f867e33ca19cc3391a010cce1998d1086470c8c6904343868634ba1bbcd711b010dd61b68359067a36546cb8d831b0a35c46be8d6d1abe0dc66a38d3f18523502192c32519ea0bb467b4325864a33e21b6cd63062635921acc33d0696352a19ec35906da0cf419b83251a36347468a8d091a16341467c818519ed0db61a48d2a86b30d1469c434b86960d241a18d2c86970d1469d43499a46000c69243459a620c2c699434386460cf468f432386660c8c687433386720ccc67f4339867e0ce4678433f867e0d0c85e90bb19950d0e0058cd8867f0c84673433d86460cdc686432386660c8c67e433386720ccc677433986720cf485d90b919910cf60058cd686730c84672433786460c9467d432386660c8c676433386660cdc85c90b7198d0cde0058cd486670c846714325864633ac1928333216a42cc661433380163342192c32119bd0c8e1918325216e42d466243258016334a191cce106432fb466e400b97d2333a004c00918ee002a18fc00918ea002a18dc00918e6002a18cc00918e2002a18bc00918d6002a003c00918aa002a002c0051832001a18ac005182e001a189c005182a001a001c0051826001a000c0011822000a188c001181e000a185c001181a000a176c0011816000a175cbef17d63012174cbed17d2300a173cbeb17de3002172cbe917da2ffa171c00b17ce0022170c00b17c6002216fc00b17be002216ec00b17ba002216dc00b17b20022167cb9f00150b2e5ce800a857f2e6400542bd972e002a15dcb3300150ae6537800a856f29ac00542b59186001a159c8bd000d0ac645d8006855f22dc00342ad916a001a155c8b1000d0a4e43e8002850721e4001427390ee000a12ec87100050956437800284a721ac005424f8e1a001a126c70b000d08fe3848006847b1c1c003422d8e0a001a10ec703000d085e37f800684271b6c00142118db2000a107c6d500050836367800284131b3400141f78c3a001a0fac61b000d07c630c800683df185400341ed8c22001a0f5c60d000d07a62e9800283cf174400141e58b9e000a0f0c5cb0005077e2e0800683b716fc00341d98b76001a0ebc5b9000d07462db8006835f16d400341ad8b66001a0d5c5b1000d06a62bf8002832b15f400141938af2000a0c8c5770005061e2ba8002830b15cc0014183800e15c40024173800e15bc002416f800e15b40024147800e15ac0024143800e15a40024141800e159c002413f80061594000413d8006158c000413b8006158400041398006157c00041378006157400041358006156c000412780121554005410f8a9a0022086c5410011042e29e80088213145400441078a260022073c4210011038e20f800881bf0bb400240db85d2001206cc2e7000903261728004818f0b8c00240c585c20012060c2df000902f616e800481770b6c00240b9857e000205bc2bb000102d615c800081670adc00040b1856a0002057c2af001102b615680088153050c00240a58282001204ec13f0009026e09e8004813304ec00240818272001203dc137000901de09a800480eb0434000407382160002038c109000101be05e800480db02ec002406b81720012034c0b70009019e05a800480bf02cc002405981620012029c0af0009013e0568004809b01ec000404b80ea001201cc073000900d60388004806701bc002402f80da0012016c06b000900ae03480048053019c0024027805a0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1cce4da8bf68b8b000c2e2471d862e29ca088c31102210ed61da8bf687730ee45fb43bd877a2fda212c31708490eee1dd8bf68e1f0c2c03e40cb81962fc2066c0cd17e1033e0678bf081a7034c5f8432986522fca386c2ed00610c9e1938bf285df0014177444d889a2fea22ac45517f5114e2298bfa88a311445fd4145862a0512260c319098101e600180788dbb0c4436e434f869e2fd2198c33117e50cbe1978bf286570cac5f9470b95522fe2384caab17f11c1e5568bf88e0b0c7c5e8435786ae2fd21a6c34d17e91c0e0048bd68e032a8c5fc445d8616175a22bc0090a9d10c622b845d180d10663e587cf16ad01260248bf2869310c420c8db51b6e36b46d58321069210646da8dab0d6636b21a4cbf101e236646ce8d891ae20d2220cc4190e021c0c20c8d710692362c6b984150cc20d2c20383370d0a10046818c1f1a091c0e20c8d851b1235c41a447019b0636246b883488dff06c437ec29904dd16fe7d185bf1f491b7e719878d1c691b6e00485270a9d1b664fb89fb18111a163428d168ce319c484246d78ce2420a20cc4191b450d2e1a58d428cc319846a946d585e62fd2369c1bb0cbd1b4682f906109622fea367c3f317e51b367a983631ea9197e18583890cbd1b2e74287fb1d0d1b267d189e51f491b1e5f98329018e0caa362cec1053a3afa35ece931d2a3a147438e7918a639c2196c32d17e51aee5c58bfb05ae115234dc12d08a512e65f98331183a0cb21d7c4b9075d1a5626f84ea8d1f14bc137468d87ba316c1eb468997ea0bcc20586108d0f27844ee8c0881ab2fc406a8c1d01a116061178228889f1c7439182e683ab09f413241d383aa074c172440d8816103420fc6070d390efe0aa826486e715142e34359877e27945fb43538b5e0d0e1a98bf4867f113c5fd433d85da160219cc72d0e4e0b9a191cf5306e63d52005c3390d0e0c8c19f83451bc20d0c0058d71067a35e420f83211b19002e20f832106b236446d2800b1b7d1a1e1998e0a8673387c70e868706723832343c3451bba110c23b8437866638221a2c4370d0e10646d2834506b2364a343cdbb083236846cc8db91b5a30cc6d54419868a363c6b88349864a35d21a2c325067a35ea192c4190d0e1a241a283490d0a0c92344c34b1a891a1e3308d548d0b34542d78d128d073b340038ece8cfb3c2c0028f0c8cf72fcc78c82ff1e3519e67ee8a611fbd19ce5fc9055162a415a338cbf921022dbc83f441da1420c7c851436da15200248554359867a35fc1b6866106b2357219ec41d0ce20d2c19e46718cc235621a5cd3f06962fc40498d408cdb2fd477f8efd05b22fea335c5650a922d52330cd4f0c12354232fc08900f919765b687a916b9196e44889b88caf163c3a642ab97f20abc1558aa28cab2e945838aec8ca729d45818af08c9b188c2c485808c8b299c457463f825e18243f882208c5f182c316c6210c460b9a1c0c38117e518a65fb85e90c4626cc12a82e688b740cc22d903487072fe45548ca91555085e3bb82170ef50de61c1837905d1187609282268c372d5465c8b5c8c332bb464d8af48c2f2dbc5fc46158c76184e42d869c8c232fd424582e900aa151a307ca7714f20b9a306c3f317e5182e35081eb0bf71ab417545f988160f6a2fac1b3036a0b922f9c489091a301a2f8c67b17e117be61581fe8bcf08c408b82008bcb20dc06845db89f208d40fe4435836a01f2089c2310366044c1004433886a10cc17245d997ea29841ab45d596d6173a2e9cbf7136a32a44db41eb8d4207ac34e45d189160caa2e7c9b117ed17365528bf883db27640f689ce844f08c4114407b8442089c03d85cb84660ba22e4c0910199171e0fd8c2703fd170e3d0879f181115264cb85488b831dfc63f877c85972d7c4ec82cb13ce30222dfc9f513de0baa2cac85b0b290d461a88bf48b7b38e472745bb9d0a08dc74345b993b2321c4e945b793722fda2dac9d91912275a2d9c6af0f3621b22d8c6e70db900de01b8bf28b5b41a418c906a8b5720dc42585570b53313c13241ed83da152a2b1c2970ac5157641b855c8b4b2d646518b5e8b470f6c63283d68b3f3ddc7c545999fd60c5c7f64591a11616422cac8370c4a2edc390856d1051164e5fa84ab06a115ce2b990948b2315cc849458b8b161a8a2c6c2671896098a2c5cc7f0d49161e3a3822d0e89160e3908bb715e515fe5fa84a306a515f631085d68af71bb4175457995e2330457745778f0e1e2c604457593e230222b9d08f063642422b8cc6907bd15be3ae87590acd15b63e187c105cd157e4c8855e8ad72eb45eb45698f161e142a8853d05d5159e34e8c8b0d3d15963df87bd05cd07a60f482e68ac7072c13145618e2e2bda2afc98f05cd1576425855b837a09922acc777192e1de22abc84b09f915560fa82ea8aa71d1464b87428aa32e0c5c38c088a9b275c65d89d08a970ad417544d789ae2fda2a4c99505cd151e5fa835518b20d421aac35517e915163798bf88a870a7c136454185ee0bc41724095812a17c45fb453d939e0ab44ea453186221ecc37286dc8a4704b422545158f66144e5b88b568a232fc413c808501a1140613c81bd04d113f60d8826c89ef20fc4228c0889d32fc4048827901a1139e33c8bf089cb29145288c0889a7277c26944e39446286c60444e187e60f6426fc3910726) (ReplayFast.packedGroup 6 0xb9a43ece651cf10ad615a89d68aab181c4ea853d0aaa1a8a43dc5df08b908f62e6823d0e0d21e61318c3d04d121de3538c870d4121d635585fd0d4519d65f885ed108619d2439c275051e09a2438c837020121be5fc86f1162a1c22164c3e105922fda436cbf30922011c194486b85ce1c9419e4869839620ba394c83102031c4c41440ff820203fc60347258e521c941734867852e09ba38fc71f0e360b9a432c03b0b91217614e86090d392146094811086eb2c541ba484d97e217a435584e685671c2415985cc908f20c441fc721105117de13c81b104dd175e2fb85d6907b2db45ab4097812e2fc2412c4f5104a2d5a0b1c2fb02c517265f882870b91052e01d814b0e1920ee5f88287010a033241ac42f085a0b920cec19d033e0ba2417c29704fa0524137482596de2fe2411cb6b14ea2d5a0b1c03d02c61c3240fc63308b9207653e8a7f05cd070e0e1811503f11f6e1b18bf28f7340dc33047b7a01e408a23dcfff1fa611ea3d8cfa91f791e867bf8f988f3f3dfc7c947979eb23dba3cac4071e851e0e7968f428d073cb47a4467b8d0619ea3bece8b1d3d1de67458ea48eef119c73a476f9cc239d23b5ce611cf510e621c8e4e86670ccc71547659c2238aa362c3331c4919f67088e248cf319e481c87b9204119e633c87b9204919e633c867d0f6e400233cc679202119f6339847b0f623f52339c6710f423efa338c66d0f3e3eaa336c4790f2e3e5223cc4790f2a3e0223cc43b0f063dc221dc43b0d8a3d6a21dc4070cfa3d12203c66d080e10ec23c8ef08cdb19b479744078b66101c3be8eb68b6715f43bc8ea08afb15a43bb8e8c8ad3119c3b78e7688cf119c3b58e628a771e1c3c4856888cf10e43b28e5088730e3c2338e3a871f0ccc21c8e2686f70c2c009838f06f50cce21083331c2500c6007800d05da016c2a08030800f210400385b28827298420945399322177c18587b50c0615f225acb91113912165e38ac288372f1c456410588360412055c41b0155019620d806485a312d416841338a7604ca08dc53902350c9619287da86970c946ce834b0ce636ca210c325084212146cf45ad8b5a19c23e4c7c90ce11f3e2d687ce90371f243e74819a062411240ad02f208920368189042901740bc8214809a00e4072403d007203520167e4848290033e847db47ff9f3e3eda3fecfa11f691fee7cf8fb48fe73ddc7c647f19e9e3d923f7cf511ecd1fb62358f3887533aac1d447eb9d5a0ea23f3ce831d2d1f967408e968fc73a0c74c47e19cb239b2005c00b1c8d1f7e0058e448fb7367421043258fb60c946bb47db9ae6362a1b6d09906d911de84b836c8887426484e4437a12e42721a2c3451c5d10061a28e2c80170d140058e308693100470a43458fb610dc23b844306920d146ef47db8802386a3e8c4011c2d0db684d836c8ae742342b94671a0fa19c23e7d07b0ce11b5e83c86d68f9741dc36b45ada0a616b23e4d0510b591a1682786848f8f41343424661a09619823e2d0490cc11ee680686798f6e3ff2241cfdb090511f67ec847c8b333f5c2cc86791fc916662cc8ff28f6f1ec43db8fd10cf23f823dbc5991fdd1ec67dd87a19f4e1e7e7c887979efa1e567b687839eae1b167a0867d8cda3caa235cef908d511a677a8468887f3bcc21f467b9dde10ea336c4790cf619f4776866d1e0119f633e8f0e8cf719ec78e43a99d7a0ea2211cebb0845105675c84148d073ad420344798efa11e43418eb30d8a3b0a341c6831da11df674e87799d121dde739876f9cbe1dae72687659c6e119e71184398666383a210cdb106950cce339833308ce10e46e98daf08410cce1998e028ce7366c242cd731b0d0cde6828336883b340c19b436d890a0db420e90a686db0db48574485890a19cc20e90a48ce70db485645ad8b5a419c339905c8b5b16b483846858d0a4194339905a8d0b16b483746618cc2418c33990588cc316b48364483890619e47f444838b323fda23ec47d0cf23f9a23ec5991fe911ee23d86791fc511ee2cc8ff088d711ac23d866d1e1111ee33e8f1688d719ec792446988d211ac3368f0688d719f478a44698cf63c8a21fc43f08d219b478244698cfa3c4a21fc67b1e4110ee21d843f0cda3c0a21fc67d1e2110ee33d8f1e87530ea421d86c51d9510ee3418ed88847120c21186c51d91108e3418ed6882b11f420a86c51d8d10563418ed4880f11ec20386c51d89101e3418ed28803100423583491bb210fa200c3331c0d0d2e1a584690876108c6ea434b8666381219bc4150cc20d2c203833708021a122cbc59700922fc22eecfcf07ea3f3221ac30b014610d22ebc30b0bba175a03ec30b010a01f23b1caf309622fd232bc7890cad1bce18580a300f9193658186f30e9517be11881170bde179a2d8c1c7053214cc0b2826e8ad70bb43264227862216c2091c123044d0026004856a8eaf0c2c2be475397f62e2c2914557906e155a3a8c27909f9153e2548009081214942a7467797e219dc64284ce8a7f09946208268814f0fc418f848d0a3a14fa026c04d0c12029a30fc5eb062620244fd861e817f0c4c05f444b88962fea3a1c00710d90ede1db8bf68e830004440473f954e2fe218dc31b17451cf618f853e81a303445f846758cea2fc239dc67717e11ce6189861e8e6b26cc5fb4131825e04c2160c0010581))) (q (q (ReplayFast.packedGroup 6 0x1e9c1c649f9829e054c17249f78de22c0c2e642ff85fe2fca4f3c0db05d1019e0fc806703fd279673c8e8e81e32fc46c280f086b31f1c207835893b700ac067400990c600222e5c2310b9527661c384f509d5031622580c508a521965f883ef10ca2fc24e9cbf90dda17323bfc7850df21dfa4c3cb1d16461a1a302c98713160b9a1c6c98b0c0a1172180c38d058a0bc446740ef82ce0034180803d0e2903b607680ef0862131a4e8c1b10bb51c5638682e4867b1c542c4833c939b118460349cb8e2a15aa16cc2d917f527265f9832d18ae0caa4e2c40f202d26f64738bfb025622e24dcc5e905d5118e2318bfa90a3056c42847018a8a1c024dbc7bb136b2e245b049b38bc2222c17342c985922fca2e8c3171811025e2e88bf88127024c04b473f91ce000c17445d18e7e3244383433f808604865f982f50ba104465fd81210222027419f49b197ee222c5b585b6935f2db45b049a9845230b411249a5822a0a1c0fc49a391d62686474856c86ff2fcc1bf83fd133b010c195499b80860ba2149c7130e9507a60ca829303d126665f98047092a0ca24cac3ef071622024c6c0cd00be033a2fdc6ab0bf5260e0fc809b03f925f65f982c7066125d607680ef180d25c63788b030e8925be42d872892db0a7414c86a285b30b645fa40f1864210840788d9892d712cc44649698a5e208a4b3cbf3064e317419748d189ea0eda1f0cbf716e20f82460cbf711a21cd2362c6d11c422fc44608d850d8a1b7c2de47c9883a1f22402c5dd100911ee48285dd08f51ee620e87b88f8b10743e245998bba16623e8c6d10fa119ee44b867a880f1b4444b8337080e3d2221fc897087d15f636883370afa3a92234c89708d11fb644b87ec88031b4420043498da20d22199c3370da20cca1a2c6d1068911e619b88970da211e47c94795866e1b4444b87948eef1b4419b87768ad31b4419b85688cdb0cdc44b86d10cd910ee19b86d1112e10ec7b74965866e1b4436245b38da20cdc2d9481b866e1b442be8e9e88731b4419b8438871f1b4419b838e88431b4419b842086431b4419b832088cf1b4419b84671cf51f8600587e09013107440d45ad883a16b23e7c41d0f9d1a1620e86848f8f10743e34807920a2022292c905100d11f62ee847c890717747e5848289432414801440f920a4012154c50d0942103c154852508ad258e095811092c30a643a8494f9066253a4afc15902ba0b924aecbf107e600ba4adcbfb12b304b4114495782ca059c17249558b763a4a4a9caf915fe30224a3c1470b42182a32bc6570b1e1e244a34951922e1094603494f90b61cac414494d93062614173494b81920ba24a4c74d128f32443a3494597e20fcc4a1c03d019925065f8827901a924fe16c89d8927b2fcc1b08043065d24ee3b18bfa927314dc5db853e926f0be417e82e4926b1eec5c48b54926717fc4e9493184f214fa497c14f03a924b66d686b31b55126e299849a9257151437882009253216c3c04927903a0b9c4458aae91ff207447f82e6924b410480f9026924722441754921a066239c81a491f853209a248ec3370da20e3c36f85bc923729d45da8b5e92330cac48bc35d06be301a48ac48b05aa0d5a489c0910126173a488cbf1019e309c069459b8b36161419e490f811608cc10045c997e2011c1fe85c8839b1ebc0e6829704d924367ae8f5f0d9a3c9c3c1490b8ae61f2c2c88900921309e4297853e920f11945fd48ff97f22dac3efc88b0b99002e36887df120e38840d088ff0015241e200800a8343068470649059ff22a147fd46d19b9e15146e8441d8da22fd219bc3370b2e107244bc89717e517762ee8bf292070ffc5f84901a13e0db247fc349068923f631a860108b923ee029804f01a123e60a988da91ef055447ac4a3090d23ce251844a80a3054c0d7403780a200dc38648e7957e2af417548e582be058457648e385ce0ce4470c6390b4e0cf2078cdad01e236aa46fc3ef07c5237631a863905cd236e02d81ae91b32ed453a8b60835f00ec3864187835e076c34f4185830e061434e48d78d4606b434e42b5855e0ad246acb89114d1cee641873a91a71abc3588c0887c32fdc1f085ed0b9d234664285b68eaf18043ab46e185ce0ce437a86e0919f0b5c16043ff919e0ffc5f948cf947e2fda466c03f0e19232e30385668d6b1adc35a8c0891931e1437c878086d30da417448c78a1213aa03fc09f00fd231610381fc912b0a5c44a48c38f0a0baa1a5c60904410c965c48607139d0c8619283210695230620e8049066d22fe7ae88bd9e623d1a1e5c843079522ee8198abf206900be068802f0199068671981a11c691b861bb86e091732fec19f8c5908a522de4f185fd13a922d68099026910f221c3a441f79cba39920f7c1f703de1cca459c0f905d122c6184830305c9071e0e381c905c922be0dc81bb05c922b67bd8f829157143c5fd48a9850209d460348a796b633045ac4095812a17b406648a59b5a36ac451c0f701fa0ba244fc6dd05cd1b8617386e10db922767cd8fb080ff01fc38748979dd20b24775489582be098a0a5c05d0295224e0eb81ab0d3d223e26989d4911b0fbc1ec41d98e8a07643a54889889e2bb2443cc8f0e8d0d6680b902b207d077e1ac82e883a307440ef869e91070cd426047f98ff20baa440c3dd18be0f6243fc7110e2a) (ReplayFast.packedGroup 6 0x25cc512873297a339240df8e4a92ab39c473e895488430fcc1ec40f19ae214945e780f11b0610825e7c3f317412f36022836113912f2e0228120979314dc2978b5e86b33ec41ac4bc7938a40aa5e2c59706512efe2f78bb8977b1df433d4bb98b960ba4047820097670a6443c4baf850e243a5d5c53311292e9e6d68dab0d861b046044ba388160f6a5d0c40b07bd181617386050e812e7e1ca83d68bbf264c4c489770bbe0f7a5cecd711b3224b41c7422b8b9608aa5cdcd71084203c25a2ce671cf22d123d6c5991e950d6653383588f571eac3d682e69733122c1218916884324b421040ff92ea03fc3504b9782be219a5cac09301221cd24e0c4d31382271c46b4af195e632d457849b397ee23044d985d2972700fc2cb8948972314bc5574b8f8a8a17321f4c40507d20f6a558c3e715610de67a983791ea92e2e20a8e8f1d4513f613b84fc96f72dec5aa49bb944a26ea5c0c1b104d926ee2f689ba96fb2fdc2f68b7c8943201c25086d1112e0cdc3388fc2882b201c20a446b900e11aa33dc8070cf5108e40384228fd7201c3f543a9900e0ea23cac8070f2910ee403843a96fb2fdc5b885ce96f7327c5af4b7796c6234a5bac61716bd2dbe1fe8bf696d3285c1ec4b65852e098a5acc4f10e7926d64c489b496a709dc4334b5196e225dc5ac451392fe144a5a7cbbb13122d525a6c625106620a251fca79147d07de74986bd0d9607da5a5c61716da07e2231c463120e0ba25a4c36907052d162dd8e8e8e7f241c39f492583b224943a5449389e61cf21b4c49317e50c8e7a98f5506460da2416c82d107230224dcc9b917ed2cfe46186f106e12cf65dd8b3b8f5e25ba39fc4630e7d2ce602f8a26966b022c06b4b3397f623cc251808181021152598c91709712cbe301869c937326e426b4ab397ee277c55948f391e62fea596c7850e911c4609b813b0e221b9c37d8b18965729fc11349ab814226aa117c235045e301a594c231024a26a249dc4a312752c9e5fa835718460d0a592c7b30f6a0b9a590cbf5095e01841a64b1f93262d52555cb0317f121365f88aab18f22132552ca75176a2a92403ceb1051a3aba1a2c807068a2c6c7144345868a390258dce331c6a311c71044b189622fea58cc81d113d2c5e1c3888c962709dc0aa86fe9623185c5b583b8961b1ae435f82ea961306cc2158962960b2094580ca7517f12bf65f8827913192bee1f183f707d2301a060c0bb01820eea169c0df01b20eea160c2d305812bd641889708a472fec284852295d318cc31b82e695cf2fd4030840b06992b8e53a856d16c12b8617485cb011e2b7602f8069009e02fa56dcaf519322baa569c53302be09ba2d4c27d04cf16a41334acf8e662b2e1fa8bf290cf06c4433483f976e2164312883e959318944144ac58d923eb24f4c27904c915d64f4857495871e14376874a84ab09545fb89b116d60ab44dc85ce957f294c55cca6107b52ade0ff8067014a122a55ac09103f12ace44888c0954704e45514ab187e2301a557c27904c92ab64a68a0e95572fc42f486ab0be12aa60ff8aa798560802552c97f11112a8e227856a877b2fdc1dd8c2b07792a8627d873c953f185c0fc4a9d91d223ac2b2488996d62a3a3f3cb0311111f8e3f387e31d0a3a1c73e8c531ce12a5e5fc8b6d0b992a564758aec952706f41374a918396247a547cb5719422d7a48cc6330c6e0dda292cd991ae20c82241cbf30be62462207c483081d10fe2418524882b105421f440188023902403c3451c85103e2078806951b103c80c467389423ea47e1446b88f6225c19b86d10ce511a6234889708d63cea425c4691e6d16662348f3489431664250447d9f8e11f2258c4b117e90a36146884b17e1249e5b5892694b3183c52c4a0f827a283a47fc8ff17f1253e312894e951714cc13c815f10cd0026591800892d314dc4b4495b971222ac4ad49478286251a434c52f10d12a263d685e3103d1a6e5fd85090d3529a65f883ef09d10dee006837a860b0c145344301885a0c024e5c5a713952736819903508b62732428c42b10a122661648beb11311d963e88764950f1ed43d98a8391d623a41734a7394ea29ca53dcbf914e72dac1594a7197122d6a537c42908560b92536c7af16ad29ae16082e494d310a44674a679f8a11f2532c50f16bd1456541851494c701743864a5d892e1cf252dc27b04e2301a52cc2e706721bec3d28a3e94af32d4475837716a9295653a8b6b16bd293e4bb8b71149b1ea446a4a4992ee2e244ea4a2b92ee28aa521c597065129062c48970947f1ba436e4a3b922e0cc251cc299097528de5be8704946b076c0d6878094570ddc5154a318396231a515cb71145528b613c81fc94571ea44da49f793ee2fe2514c40b07c52016307861887032014292437d86fa0e0460343c387861b245fb404f809e01640fe4a2797e2022c06a42cd85920b32510cfad143b12847e0859894372ad481a406980d201bc0fe405f80be01ac0fe49ab8042006414c807a89cf2fc42738c790be1230e3c488c2934f269c4d585cc924b093417543c39f460f0c7d249018042007c452892d17e120668049013205a20644048573120216443e589250f8d284e5bc870487033d4c1c08f54941f183c445874086fb3d547a9837d17e51ec63d8847a93f7289450c45df87d62fda1c6c62b0bbe)) (q (ReplayFast.packedGroup 6 0x32de0108cb3814201ea658c0930ba532be0b781411371303624585468367053c0d94befa0661cfc81a48d9971223625f6c301094e0b923c9ce330f2638d233cca8d0cf126d65da8a9d13692fae2d0877a97230e4446743f5944a0fd2556c139027e2ab241fc837107d1fae0de8b908e2304fc3de871081df004400780ee88d31fac23443a9875211a23f6c7eb0fd92f361d487ec888715cc22144378ae610da3f9cbeb0fe52da65f58f8895c72fac7c3440188022fba1a2c34517dd108e754842291c738fc5f64283976e2b8a12ac28304a91e9e54188e28dc32c9437045e5851a17920d9c1b30f4d2cf66068bf096272f345f94aa38a6e2da2545c5331625283e31d8b3c930304d455148ed8272283a3d2c1b115151df617f88ec8bc726042f14493892e124a393c7a50e4d04662a2811887cb0b641f2403182a600c233dc77d0cf50d667cd8358995b072c37e46f3810a1bca637cdad1b5631bc4524cab870e0fbc4404ca99f623e3c7cd4435811210d2653ca3d142532960a48b529037206c33d4bcf85e60fcc5e78c69174515c642b87a310510166110805904510fd61fa85711239328e7478778968b0e1c63b410b82162d12650cf8f1f2d327e1c1854503f11b160a386c4993b0e1c1e4457d9466302220ac57d08292e0613b8b8099373e147c78f96993317bc27a8ae0992f0fbc2598880992b17f439c4c9383622eca648ca330ba51a9e2fd86a70c15323e2de876a99130bcc2fc4c8787ea0ff42e94c858532072c43c477d8eee16ec3be4b51964a2d42641c5a10d3d1af651286270d793206245832e98ff180c2c54c7d85fe2a0c1ef4bfd9ebe2ff263dc37714d91bf64fc86fc8c7b18f4541410b98e23a3a083c10b020e301a63bc3eb07bd30e617281c712c5233649b88cc917f22fc61c4c75824a0ba2639c48b184531266d68dab18922292544c8eb11d22962300c601151129b65db8a6c98e31b2c7384c6198c219ea637c005161931ae2a285cc98cf27e41324c65928e0baa631ca8d205531863e2877c98bb3ca45f98bf51e7e1b3460c4c5b85e62fd262ccf47189913f614c84fc91b716ec74745258a4a2e6c46d8d8298af06f41324c55861223e214ac2950b01314e75384228a3340cc2319034892714641f8849298a32fcc0238c1490bb2ca442e4aef9c7a2fb2575caef197a2baa580caab16022bca627c35b12f9222653a88888f4f04544b145e38bc61e9a626cf5d17f9312618a8b0c986b19f42de41c18382071417248fd840e08023d3c7a711f9088e624822283f707ec61a81fc989716f47334c478bd21ce23e2c5bd0edd1b5e3e285918dae164261fcf331e8d30f67ae8c3997fa3e0a44bc89717f930de24b8c0698673e5c5104c3196d62d82617cea308290bbe174848b05dd30b62de8e671cf1144e59285129847308c5f940638b5e018a615c917065d1fe65f982f30ff1124e144849298530d841974c27917e2ff2611c33118420cba2d9c5b30cf5307e8198be5206930763c286ed0e9122ce07988b28baf18cc2eb44038516100c24946ff84f21bfa3cbc2e70c062a223cac79508761e5c60dc6cd1e4d30663c18796982f07ac1754c1597e60fcc1944a6d96e229b2056c263015a099259dcbb71675304e05082e898230a641314c0f8a8a2492606c58f0d5a19da41fc7bb107d302e3de86dd8df61b72602c8d30ced300e38b8b0315850a465308a5307ad09ae148827104d530062fd86769267278c4994bff8f12163c3a349059c4224125e8c1bf0f7609dc13248bf9e7e2fd45f98f290d9a22fa51fc3ff144a0f62393c7270df628fa482c96512092b7e26985e90ba524761ff8a2507b52436147826e92171a1448549058dbe16f244bcf3f17ea3ccc7a3890c8eaf17843ab4819956626e23ccc88b0b9d1e4e3c9879905d5201e08a8b088f97222c46046d1915614245af42479d0a091c74346c58bf6251c2d086a7990e1a9a35eca830ce3294c50c41db835a076c3bd44a195be2b945ab447b8f9616421c5c38b17a235c4250446b871635c45e8846a866f0e2c6b88bd1100e11ec44b83370da219c47de46798d7a2062330cd7117a21b122eecbd11ae2247220ec38b17a235c4403841d0da224142ee8897066e19e4330479787161e5a203cbd11ae2201c203457d9ae22f442be47f387161fca2cfc38b0b3d0cce6b8833288f30e2c6b88bd1100e11e23cacd7117a21e523bbcd7117a21dda2b4cd7117a215a2336c38b17a235c4403866c92cb35c44b245b39ae22f442d9481b9ae22f4440d44399ae22f4421c438f9ae20e3a190cd71064116f65e885bc88cf2f446b884668fc32f443f0400b97a2002c72c8e6e8ae71af42b945918d7a16425fec38b1ee52fbe5e88e5497db2f447294beb87163dd251dc40b07ad1fe65588a3a8fef1fdc3fc4031807e00c25f4cbc10c6220a25f3cbf307e621b221dcbd1071635c479f843a92171af43e7890a97cb118c18988e690bb0494118861d10ba0892109c20d042617325a5cbe116952f8e581872115d92f865b5809117ed2f7e231844c97bb25fc41147798ef210525edcb6d14d92f6641a84ea97af2c0c57849e790b21e8c423406d80da012c4f340a5814a08025eaca8508951af65fd90870a1e42221c5cf6907163da44bd8f6a87172fdc1c58f6a849739fc35e42478496091c1744bd397ee) (ReplayFast.packedGroup 6 0x2f2e5f984910032006c5e5436586ca08ba54bc28715690df63788a96864703141744239864608e41be4d25850e172c56e81170b8d236e58788da9a4704540ad81fe99eb2fe44758a830c1e33d268fcbf107fa26322a0c2e50a82298e4af8a6283ef39944aa8e7f03ed2f5e38c8bd69a27298452983dc8def04dc37b446785e62fca085cb9b0fa238a45778e6708ce042c2de490396062bb220ac5690829206e738881a8e9b1c4c2bb874c87f30fe44814ce38a922ed45ab4b9194a62e422fac2e50bea04ac1144cc38f762d52653c48b139130060e38b64969314842948c0694270e1c58f491f84f206c448f48e79cba39c42dd847891b7288c50945bd97361f447148aef0cfa16f446d8e5d0ad216ec3bc48ab892223da36dc01900360074344467794c2102c43a46718d0a330c81e4033860e00ca2c2cb6b0b09161e42d88708b0b20745ab450792e619c21ebc4090a0e1b6a196c351017a0d3218cc2d906990a5626f83d6825318ec4f3409797f2338c1c1403996ae2d7c0df895a80670a5c3d28bf902522dac5db8587150a25dc5478b57037e2d7c4558bfb025a0a541538b8717061614312883708062fcc01c84ab12b6048c119823509160cb433b8033106e189459e8bf90cee1aac46988e71616025c1c188910dda3002019c8d3089a0c6416a8ab10b960cc44b3805708da00cc0cd432d8b2e0cb44b383e70be5029e27d80a6968721643dd8a708b0f1c8409484ab176e16143d289771692329c5c38b8317f22fec16a8625036204b441b840310462d0c14b87c10f86222c448895b05ce08cc2e5858900ae19dc6008d1f11a62c2c2c34ca794aa2fe25a4c12917f22edc4bb84ab0ea629524bcc5fb09cd1a6e2b68b568b27182467d45858f4a2fc2291c5030451145e16b87528a17167c3fd4403961e329a141c5e109cd04a6094842717f504a65f9812909560e9c244848d052e06dc5fd852312b20b54153815b0b9608bc02b84050b2504a642c8bb702522fc441b86250e4220a43dd424189120d7c25c41c18a2e100a0b1c3f309be28a20adc35b06c20902094c129084e2fea094c03917e6056c5fc81bd06160fcc49e816309562fec18182e5025225e409e813516d60a0c28580c5052e172c4ad415b89562fcc1f98039127a058c5fc8bfb06060704691815b16d616143dd88d88b0b2fec29182d50b960a5c4ac415b80722fcc5fd816306060704255852b0e422fe458183f3127a2f9c689815b090e2dac53a8bfb10a215141888bf91692173444582e70d362f942c287890e91348e29583f3072a25cc1ec4d138a56344a690c8d70aa90dae2e5836b045d347e0a68d1d833a066a68dc8310de21d2a68cc5eb0fa9090612282409a2f22ec56f892097271e345c9474d905a1d3268acc031031344e183816309c133c65f88625106e161c6004cef85aa0ba2671c1d917c9323648b85f30661311e492870898032fc441b8c0095bb172c56e82e895a71a94646869e95932dac6714a71906e2b22212c7bb14e10e9e0af8533090d00e66778bb717f22fec0968b6b0f4a2fc441b8bf312ee0b242558625167a0a5c1538b43150a24d45ab86d1037e0a540918229046608d424580bb0b96015c0af8ad303362c0c13d81a5007233c46038ab1074e101421240bb81b202ea5a1cbf1052e189441b8b3d17f22fec0968b6b12ee208c0df87bb1a2622ac5a1895b1172088404b82370c12239c4f186ab188d344e4bb8a5517f107762e581dd12b9344602b83509a1f2fe4686cb031a1729d42e6454f81ea03ec17440bb81761132142cc07045e0a140fe439f873e2232153c50d054e153a684c2d90b71341e11c89168f2f12f43cb42458492091417444338866121a50dca1b206507160e2807c9a0b2f045418a189a0710241ed4d019126061c3a440c78176031c1a14add81162b720d1c1a30289166e2cd82e699ff180c4e74cfd8192172a67dc5af00c21a7267cc509025a08824acc50912b1279673289e5185d100e246840299ef1d9436f8aee99eb1b9c2e64cf38176031c5934cef99de109c5fd43d788160f5a677ccef070e0e546794cef8f4a2fc42958625106e0b2459e8bf916d62c0c53a89d319dd33ce55587a517e220dc1648625167a2fe45b58a7519e323044e984d299df06dc164897709a623041d888c717f533b6587870482c701740b144239d1e108a667c599199d1bde37b86e3163133ae35980d699cb2e6c6724ce9808e0fcc0674a2b976e28aa673cf610fe51b2e5de86cb197133963b28aee98b316bc2a34b918c0e2752528cbf51e7e1b3462c486194c22922381ca51171a2184381430386062e424f4c8af13d1338e40e8a8e8887110c1b64ce187861ec2638c1b713b110563bc8c7108291b160a186c499bf3eb423e4cdd852e2e0266dc1550b5133664258f4a913f3ebc23e480782aa1faa392c725113d0ab615682ea82a305444034cd780ca047a5f3cbf305f62f9a21bc43708ed1e466d68b0d1b551e3e3c78791181123f647e870e8bff17ac2ff873899ab0bcc5144cd391420baa668c3210cf9333e7a58ccd9ec22b8a535c4df14d5332e7c7879e99930e441c98c66998f011c1f980cc998b13d404881fc8b030a3c2c04b4d8f462d32661d0090f6d236e72e8e650ed6236a65ecf9d1f6132e672e85690b762ef25ccc9e313ad09065cc8241122d)))) (q (q (q (ReplayFast.packedGroup 6 0x2f657380bd06a12cd61f982f31745150e0a485428c572fd42058d9c82e305240b88e211c6618aa2eac5d517f1207e3e1881e91c303a459a472d8e5a23ac4704d8b9b16173a363cbf3008e12441f982fb0d8d36ee0aa82669b73388436f862a9b6f07dc62946b78d6e1ce26dac1b1046e08a2633c27718cd359e4af8b6485630ac40f788c2835306440d487489a670fe44404b598032008457049058ada161a28dc9050edd125e3d5872887470e8c1d081f888e70bfc55584730c310a966b381de844334cc7d140e1825a0a940d889ab165208840708d1084ff09fc28d849716b11fbe3f78f3f1e9519f65cd867c93f725cc4fd462b9c522bba141cbf1144a18ac1414db39736189c6c2498191d626026b9c9770da11b8e09b813b027e1f0437142958a5a0a525bac09103fa33145ba410190ae04022dbc5b7159635ca6d8c0870e1d36be147829b180d36ae0d8827904d136a639a8d8a910b2fdc4b985b68f4f163c3a741858272217c3d38a530309181645088850c09369e3c485c49b4b2a244e58804954f39f474948638aea0baa42ac85510c6302220fc85f083d1c063808bf88deb151455386f48e3f1c7c5a14d4b976e352a6d1ce5d0b7616ca4cec99d0b952d763dd8b5c9543185c5f083b6909f0fec55045839606160a380c5450e0232fc385482b9056213a6d0c2c9065d367e02b819f033517be5f985ef09222f2c62782e89b3b2fd416b8b208f971f2c1734d9b906e33fa6cbc60714a614f267fc72117d122b636488ac9317262c67f42f985f22fca52ec4fb14b9327e1d18c9e9a232fd424584af1a22245243fc48b05aa0d0a2f4c5e910fd33ee5308cfa98e72fcc08b8c7299d32c0c2c48ce89b1f0d6c6c74d95963a2be45784d938d62292c35147798de21d3a3bbc7770b761de26c8c2c7184534ce6998fa4992b0d6c1b08ae0969f0ddc5a7497580de0ed243fc6ab13c63252427c84f0789116616a85d881db03b422c845f12e908fe116823f0fa91b7643f86dc9b1f0b1c1974d8d8042008c5fa82f509160b542518b269b170b245f3460d89660fac51444a997fe2fc430643d7853612a41eb4d0392ee26545fb45ff8fee134c2ff82ea94c700f45314909837a242239ec2f31a05144e47488eb0a250a06140873c9b13054c2d44d7d94ea35f2443c7171186221a6c3c5bf0006077a6c0c0911a6935fe4bb85849afb2db42164d7b85f60e9a6bcc2fb084135de4bf85849aeb2fe43788b03056535ce39a88c1012603326b8cbf104f203426b7c6090c0e089248ac91505d135b64fc81d49aaf256c4e7454b97f2024c0488be1172a32342a54223844608821bec37d17f1332e50e8ccb1f5d061630381849a7f247c62189609a5f007c00d8315161a040a32eca750cb9345e5c48c3192ee29d46184ce98e3e1d12549c277152525e615280610335133e2cb84ce8bc32fc451285e112f133260d88279121d2b6e25884a315b5143e2878bfa998f2b3c1648328991b2fdc0a0816f09a625dc39a4c4582e605bc3c84bc58c4e294c2c548fd97e60bd45e246bd984a355a200c4011c660d141a48e0d188a38d20b4c71902d116f617a8c8c882b072447e41e3882a16f20b1c2f302c507760f181dc887325cc35e410b8872042a531c01114c532ee21c8d2e995f345c5fb4c6998d2332246cc98911b11c963d78724969b34fc5fc424185ea09022c3c6250b0d2c066748bf093a7331c5f8485990b22d32424c173195d1bce2488b00839f10bc0e78962885b2d7465d8b5686330bfc4e9430994c20c620a5c3090295100e4248402836b06d43794303885a0c0a0efc1df1f4535ae02480cc805b0d5c016834c97b729d45ed4cb396521b6c6598688814f09ec05345d585920b142ea8bf688fb11f47d68faf0d923dec3cf4d69906e351a587cb0f16ce1c126aacd5517ed2b16562847c9acf0c542df4b7796ce2dda6b2c6ed06e12dce5b98b791811358e2588af29ac3151408a85528e0b21243824d5f97ee02441db83b91306032456e4d5d851a20dc13443bd877a2fca392cbb7129d1bd62a286e903fd1b8e37a86e30e49242e81d9073121511565fd84551876114266dc53319b5356e5fc8a751a71077e7d283c303bd13065f284c09ab317ec17585fd0d49355e13b8b1315c1184e2d386370c252236299888c877b2624823897717ee264c24d40db81b60ef26aac2c5076d354e1838bf48a3b210c4b841a78a3a1cf20cec2e9033a069c1b84d51836e08bc0ff4ba187de2e822f3c1bf0f5e179a6a7c6310b9135364a282e49a9729d45f14d49906e1c4c32b4d478e262b0a6a2cbf90de22db41594d43977626246a0c425197e24d269fc6f116da1c2202ec2e512be01740cd49d385b20d3233cd0730cf1152e4e9854b0e0d34f6245815b1a77023c0fd48019f3a20041c0880b1012110c23d87c7207e40ac4e28a6719423eca69cc61709ea2d72612c1b104ee17ba1aacbf514c217646128354962b2c545fc4d378dbe2bba61ace211c1a1b7c61a40818102112a55ac27909ea06f455a4d35837a13d44c145c38b1e1d243a288490b8534ce4f589f3181133ce5f98bf519e60d6c25c433788f21ec419b82c38d923dea160c2c305811ee63db87b89a632fc402180eb019d34be0858c2e9a5b3ebc50e49af8f5e26ba695c28d03f934a65fa8b291a4f0ba424582d5164d) (ReplayFast.packedGroup 6 0xc8619087648dbb0e8464f45bd8b7a2fca302c60505cd1a6609a8ce88217042c3bb460d85e6183234bc91517e91a3e38d873a8bc318d42f041e38216078a340c7bd0ded19861798d548c031ba437a4595803e2d622c1cb6b154115c66278bf28ad729d42c14513996a144a224c9891a050f562d7829d01ca1a821d4c9850ead09fe1fd827e871b29fc3714347960e2ea451787048683294c4c5424184822fca17bc5a110ed073e35980d6836b2edc5ed41018fc604020b1c27d1b7504a605e8f28820f314c1d441019b6e0ea2078c3210fa103864af8866817b02f41a48345001603c40b180bd17ea03c40708101025233dc1a4834508921fb47358955176e215c3d787291232041a0b1ce5d1cd21f8c3f681f719ee2e6c6c2883f029739c42dd8aa682532e6c3928d8482030bcc1a4834502962f3c2978d9909c20c8467b84491cd61fb41258e6704f2040461a814f022a073c5fd410182b2219a070c0f1017a058c5fa80f1017a0d241a2814b04f203845fa80f1017a0d241a2800b029604a408080f08253397473487e30fda06d41a28e5d1cd207dc13c8bf5037a0a6409441b59a862fe2070ce710ad60a640d885bb0fda3a4c73e8e691cd6397467b81290f5e2e6c6c2883317ea36e467f86970d32260417987af173636146d98bfb01c22624287887b169d058e6cc832119ee0d241a28e6b08921fb44aa81f702023972094c52f0d1e058c0ac8db882032f0409440f1817a0d241a2800b17ea052c74d8bcd089215ac3f18cf71cd20c8472e8d99068e2fd417983211b3236e40ac80f102b20c846cc891f07aa06d4172862b17f502f65fa82f317ea02f43e8834500160bdc1a08db91cd61f8c3f6895503ee39745078e0d0ae21e8c4188595176e0e34080459587e632241ed897714c218043038613145515c65fb883f0b9115ae738800b0b761f92292c6090d662f12224c00b1cd61f8a1c6c6370c6625321a0c0bd05ee1f441a28e0d0b7621a45db872100160d045db8e0d029209f40e6896f0e4a24642e48bf716e210b21a0ce5d1cd21f8c3f68e931cfa39c43dd8b430b922fdc5c4861b14ea2fe2083c831176e1c842b881070c6e157c49a42f7817a1f441a2800b1c1a3a6c5e687e31cd636e40a48cdc8303131c06b40bd97f61c5c05e8341176a36cc5fa82f7173636141908d991c1a09f40c08b3b12c1060672e87e112c2161c41f873b0b2a06fc3e18e710a922a0c54085bb08162b6c3f287ed1d2639f473484011c420184070812d0a8e1b444bc8617030102f65fa83211b322cd429b840b05ee2e6c6c28e0d0e2e0e3472e87e112c2097c12c8b431ce216ec3f287ed1d2639f473484011c4214945fd812d01c21b6c16a822b014212bc030840b15ce02f42248d1c8a4b2c845fd438d8e4a0d1e14c875085ef0c846cc8e0d029605540a4814f1c42100400582f71c1a053c38c83211b322e6c6c2885b106e09841f98a29166a12cc5f48bc117ee1f0c3e0843885ef3a6c5e687e3053239a472e85bb1b561f9473880f117860bda078c0f1179e12cc5278bf686832e6c6c285a711d615aa17bcb9b1b0a2fe41c68b031b49052e17b814b06921f4470681530a49052e00682f713ce2f345318e211d361fb447c814b05da38a442c8c5502a601446cc85af10b634dc73581f712aa092c72e87a31cce253c4a1866117ee36b438988c915ee09f41f9894f16022c3435f87a30c6619fc340894d0bee0f641ed821f04360d041a384d312f62f544eb88a10db92bde5db896e90b3003417b89e7179a298c74d87ed11f2052c1f98af71b721c4c1908b9b1cd607dc4aa8d991b0a397442c853719112536389852f18f60ddc083894c929f1e8c5db894e93cf052c00582f7001a1f8c73589e714c636e24f3c011001a0d243e88e0d13f214920a5c34508020d240a58e2091f30bdc47c89e711f21f441a2800b05ee2bdc0068e9b14c601440188e210b5e38a431d8d371cd61f8c3f68ab712a9279e5e687d1068a002c00687e31cd6298c6dc48f985ee279c19088f91b31279e6d982f7001a38341a4834513ce0d1400582f7001a1f8c7358a631b71279e5e687ed1d362f045318db91cd607dc4aa89e71cb92bde3e88345001600347068cf71cd61f8c3f6824b14c630d473349a595062bda2adc2770ab51b2e1648d0e8ad315a43654435871210d240dc2f316891ee61f982fb07b51b2e365881a89ab0f7c26a83da8a1b0bec27041c981222692054c0a90b8d027e3dc85908107020c04f838903921c3a22bc50d08ad373e420874297cf0b245f34dcd8092011c3a24dcb8b762ef2372c5a7049b216c43b422d845a09341c143c98026003425983c88dbb0b9c37286dc97fb13d4275c52b084e13aa3c1cbfd1e7e1e0a6aac3f3145110462088b6f895a115a352cb6f1aa9052e0a58e0c8a632fdc4bb83e083572fc429881ab0d49372600089569b8f26446a04ab794a6107a3abc7bf0ead0fb61c48b6b17ed069e27d828907da069a4a1cbf101220ff413c89428303060455b4a7197762f7239dc7c110b629c22f8c533155d176e04885da8a6b2e242b28b548a631cec2f843bb886e14d422141078df614c2073c3b70776039c0834dc585fe28341ef4dc396060dc26e0cf3f17ea1fbc3f88c1b0b3136fe1798bf286cf0d9c1b24dbd915e01f26c5cbf716d6362a6cec6171305)) (q (ReplayFast.packedGroup 6 0x173448187b50f66097417381910f9a25c23ffcf97197a337c21f87fe91a311ec4684a1d88ba110a28bc1bf038e145c453434b8a1e0d2a4c2cba91309214e429874293372444513899a87570eac1754a1ba08e1f1a2cdca83089e166a4e2d03f0d091f7e5fc8a770fbd049e093840515f5034e02480d28b3723742cd49859446211451b491595061f9a471c79f0ce52366055890888cb407c5fd903f208240cc81a88bb204e11944c240ab81562fe2418c80b1f2e11ec66f8830901b11ec40648d18faa110a466c7fd197a2022149cf97154e30f20d0c32103420a4a3f1c8150fc51f8623d87e086b30d6422e486988ba10da418cbc7101b110c81f87d490130e0453387ff90162f1c3f1c47b207e1f8621b87d58f8e11721c5c66d1f5e0e2a339cfad0ce51ede3db903c8f9f2a34406479b951a40b23cbc9c510191d6e7ce8fb28e0b3e6c3ff46f59f363eca2c8c7050fc5002e00587e28ae71f843f1447ba0e6202223bd0730f9d1176839847a883b024c22e436d883a10041a48e290cfa238c732824b18a61eb46668f9b1f62299c4e2902b1cf22e2c7988f47189a3e0c7cb8fad143a404c81390410d0a164400587e30fda16642cf87fb070220542d6836d0ae6427a1b6c36d0a6e11da34cc50f17bd1a0600688cc8bbb004c4b544bf82721a621b3c7a911b10d964688bf6830b0d9c1b24137826a04dc0c2413f827e1a02186c30d1451125e48a8bfa891f0ccc2ee41a7891e069a199c6e90de90a4e1998aee815702ac4348aba83e3167c3fe41ef954e3132055cabb0a5e29d43d280ab1782125c4b9829316fe1c8458188310de22a544818a0111d21eac0f784be81571e9424b872115ea2c0c68d8bb7015629dc53c879703221d8457540ab976e125c5bf87a50e422bd458186f1120606443cd8abb0de22fd424b875b17e60fcc4f880ab16fe07c41ed479b8f56222c2e641f1906229840f884be8eb72f3c5f9449795762fdc29782938f4a125c55d8cab17e908862df879b044107c62f585fd0faa07c456940ab81560a4a2e8ca1b15b617444e6463d94a62cba24bc72b17822c0c68d87610eb62bc45758a7714f223ac31e849698ef0bcc63b4ce597e60fac6c84ccf89ca341265bc9cd01e62fba419ca1b15b60eac4194cb5809225c264fd033206a22ec2328c6e98f7341c2454a6394c61f420cfc48b033e0ba211dc2c91901051622f823b028931b67998a5090571ebc4154c61804600841bc4c5f8032006c1bc4c558bfa15325cccf29185d0a4e1498abb8f5e2e62149c1bd052520ce81990351436248455d86b4905f22442db4293852620bc5f8429390621bc458182928ee3361433e87c51b951d9e3b3877515e5064e81990351176241c6c340ab8c4a02ac3b88bf91066064a3d1c8cd1069064e3d18bb717122db453a882903262d82623cbc1087102ae05587ae92b327b41ec44bf97f21c8458186f11aea311a055cbfb097e2fcc5fb80ab193a256225fc833052e12fc5fc40ab8ee2366a026c0ab0099313e6478b6898971e0c7c1494f9c52253a5cccbb71af91d7e7388b9885271d7c1494c439896212a61acf7b19991cc662687d08327064c398855e92b30bcc5fa44bf96fe17b437884bf036e2562110c2210b7d23665b688d8985f3cc43f24c1393da13825fec60505d52e666258b9897d3312c647479d8d061e0a110c79d0441133e02384ce8fcb1d943f24bdb8d9a333a0f7cbf703de34624adc5cb12b5259600c8cb6916338843f9896511612f363f98bcc97ab25dc5b04bcd9c4236645f88d83125a25944584bc3870e0fac66a4b9b9ce216ec6304985930a404a4f2c5bb13c92e6673c8b698b762e2a4c5ce5d13152d6628284ff180d2d3e5288bf291a30244468419f833e015c03c47579e621d5a169c52f05a50fe61fc83eb0b9d2d16799868288a32fec2268c6d08a12d0e27f8b3b89de13aa590cd8f17e52c6e1368c4304d12bde609822a95c718943054adba0662aec81a4aa797e61b345fa437986f22fca49ac98f1269206e531877690033ca47988bf31f722fd479f8c2708163d1c3e88f83103641cc4004aa18dbe33443e24a81846634ea400d01f10011f963f28a639e7e3d1a1a7c34318be0d3a517c5cb045618246ab49bf937e2ab2255c15504ee09ba1d3c30709560e9a515c28d10620992514c167006d22c636f8c4a8de72fcc37989c88c572fd400b8015116218aa4f8c2f317e51ba63748aef11c62c6c33e42d3853e098a060c2d3018211324f6c2f317e9279e30e848a9317323c2dd8b8a930b28746c38fac93030ee4017894a92f736644968964929f2bbc0d08320929b1f140d086f69287052466e491588520b5c47948f997f6128c22a436f8bfa2e621b5cbf716fe1cd21b2c36506de172a1b2c36506d51b6636c88c290f71c6c4aa431b863627c44f682ea90b314240db8bfc90af19f43e2484b9ce216ec73c842286430c8457788e3163633423f9c0f11b711fbe70686df19c904063f08100820f1c1438d87e312aa041a199c0f106651f967b18ae28fa33d8c5b447779ec61fca3b7cf6116d11dae42587ee8ecb212c7a645998b321fba3abc5991e991cee7488c2e880310047344729880239aa005c40100150d161a28e688e370d147354705868a002a2eec5dd0ed51bde2ee876e8deb177473346e997361d92371cb9b0fa1) (ReplayFast.packedGroup 6 0x314c2348dc10b3e2fdc710897b031a2e2432e8bf8831b33745cc8bf302ba2fd41f5901f031a35f43d98b0314ea2db438b8bf1108614e45f9898914a6189c5418517068e002450c86191706287c24888fd039906367dc8f8f031a411c6138f8320121f8205fce0d19762e6467e8bf91b061b7c7068cbb0e2e2fdc5f9815d17e2210c5fa82f307d63dec80f8bfb16da29d46be8a410a3a195c3d487b3164a309c2af859714860dd47388f830da20cbc33d875b06c2317460f87a119be103c24d90471206180447480be89370bcc1f58b210de22c0c5fd846f10de35d44928be5062631d445c418d85e60fac29981550922099c0c68328839b15dc3bc418f97ea2fdc5fc871702ba2fc4421853916da29d46be8b030de21ecc24d8bf305e60fac0a481cd031a063c194449b9482370c17387610ac209744fb43cb9326262424d42bf8f0e1e2c36c41a183422392158c78b12ee1bc45b885ed17020f2c4538ba5175a0ac415f857c91570bd44554cdd8dbe1d7a65fc1b1077d2b6e72e8ada98171e242c787789803404c3e747238e4629025c0ca7512ee20f251bcf8318661ffa3e7d0270f9e28da5adc9f9006d241e5da8d7c91a33d1c0f748ad9b062fc46cc892d0ded21d643a8bee8fc71f8c5aa479b9f1e1e6a406cbb514ea2d523ffca67081e1f56804843c8f371fec3ff452391ce1fec44e8f97087e227c339843da0261e6c543847b203e1f52016cbf52066248460f843d0cee00b2276cf8f0ede22b209cc7c3027107be7bd8f8f03de40cc81a88bb120e13b213dc27b0a451f8e65f8b5a860b0e1418247e19f2e33f43ad838114ce2f1c40a846511a11f6e0af853319ba300237dc6ad0fb6369a300cc630fc614dc406423794ea15945c4885f0c0e346437d8c0b0fea2fdc11b8600877f14cc1df4333866639e227fc299170210d44fc44ed954e361c6268f83113a3e5c533840f165d0b0e8048bf91f0a1d6c7cb8a670fc228841618ca089d713b427f84ea9997189444a485390a63022650c7a119951d6e650875a99fb3e3c38241fb83f60ee467e83b69b6709dc5cb4b8f971e07e25e6cbf1125a36646c18e6503422f326d6ca5310e936962d786a69b230a3441b8264852b0c1c14a42d387220e4c4af82d2869715341a585b89b1f2fc431288371679337614b8cdc945f0b645174d5789660fac1f14d558f8626445aa4215841608545544523845e148c52d41398f8204e2693c0190036344263bc4b318ed240609682970a120162138c27112010bc65fa82d705e20d0a53cc3070a66168a43fc351079a0a5c2c643c18a6e2ed453c424997ea21fc17440bf9f722882047c08f04920f0405f4c8f9a4e2fd252bca9d14ad242e72e8e0d091e16ec5c541ef921607ba430c8610b45311e72e8c468a8709dc2a14c47991e33da128c2511a190cb619682e882733e3c3648c470e0a22747cb8fb9027134ee364901f06b33ee4366876f0ffa0e0440583589a6f215c65146bd8ae206c435e4d1d868a164268dc5af0f0134664bb83a918810d6623d84431f1e0d62686c40b0b45231604488c50da530460d8843512ae304267fc5fd0b15242e53188ad8e0a202448588ad1139306620283da852b05940b38294920309ec48b43799cba30646308c5f06f2091c48048579c42215a61dcd8319fe2fc25efcd8317e236645ef4901920210ea57bc2990362007c01089ab18762bda683c28d155125ee6c1897b17e134160978d6e9a07300c56fcadf05d51bf613b86fc99ff3664496851a99ef16ec21148579c1a1b7c42b46318c622eec4384a2994523e0a2c0c1b10b0133a64618afa99c329d45464cdd8a66059c2c649fda0763e8c7d283c313fa2fba63dc09f07752f6627a8509070e2f62636c56511a919c680a867098830ddc29a47e7a07e1f9a5efc92d087519c680f8815204e410423b84430ce211725e7c90117dd1f1636f87c4965f288480487e1a0261e6c54384650fc108862df822115f71bb46e143758b7e0a941ba8ac295eb2c0c2b0480d8f9e2032577c3eb07920f641c28c6695b71b7c6274a8d96061c5c5794a87a03e205251bc477207628da1dfc277077d29e67dc880882730e04533813892173e3c3828f970eb62022472c6e31b7104e65e38a21027123663948954827340fc80990270fcd02ae0558139029233723ead027088641043ea47e78f2e242a0accd2d2026409c820847708861174342903b0f6e338428c413991b22fe45b68159150a29e42168bf916da1bc46878b0302b22a1409c825d015629e40df87b5164a113c0d48bab0ec22bca09ccbf9160605645428a790156239414b88d916da10b40df87b50fce098c09c847f10091f9e54281bf0f6a098c23f87e688af102429484568347245c63d81a294f302ac29b82971b5505660ac8a7904f2073253ccbf911b22db453c8a75085929e629b8159052e17da53bca75120528de342845d077511ce82387e2864f11cc1934009970e0022514cc6d17e5145e5da898916f505761648bf90de22db4686415997f22c0c46c8a7502b22dc437885cd05922fcc1f98bf505e624f43848a4f12ee05746208bfb025a12bc28b8a290da222e402c8462945302ac62085371b5505660b0815f11b205645da8bf90f9b29d46be8a87120505665fb88d902be05740ac816117ea325c29b8bf90de22db453a8b031afa))) (q (q (ReplayFast.packedGroup 6 0x2fe45b58977036222242998bf3112a38843648e9b1b061b8c72e83450296314c2dd8e711b322fc449681a11cca39e45c582831c1a22b45de8f330eca3474234876b10363e3c3fd8a550dbe2c0c2018b870d9a407c8048f290f3a298c44e843f17be3e147cb8cdf178e3cfc4738673202619c481387b10fce3ee48199035117620cc5128627157a178427381cd0a0d0c667bc87e50ffa22547108b4f1f0632f417c8fb914ce103c7c78f971442318c33887b10f3e2f7c79442f997e22acc38b8a251092230c6e186ed0dce178421c428397e604dc0308bf912ee06c41df90471d36360c3718e5d068a22240a58c530b7639c46cc8bf1125a06847328e791716250c61d8bbd1e661d9468e84690ed6206c36482f917f201845f98cbf14a2298c7c78bf1080625dc52a8b87170629d4581871715e62c744698aed208e2dac80f900918ba3e143f08fb9144a189c14181cd09cd0be67bc87e50ffa29447c18cbd18ba1e8466f840f0cf219cc7c7879e839b26b467a4137826e2fe20d1ccc70e6904de030813712ee208c3da8bf112ee1bc428a8b0311fe04f64218722826f01844bb88230a2a1ed452a8b87170604dc09e81a28387222c31641a394ea2fc420188430de22c0c54688ff163a06540c88c04826f01844bb8bf1104614543da8136827b01844bb8823037e0efa09bc6f11606272c47f40bf935634a2030cbf9017e3dec5fb8e9b203e2fec5f98d830dc604dc8238a75027a39741a28299036210d42dd81c31c1a2c0c374810103ee39946298717151a186436a876317ea1b6c6e0840b0b3e177c03080bf17e604dc53a81c30e2e1b545818bf50816177c7bd813d1cba360c37183451d363834374810103ee314c6e0859f0d9a2fec79f87630c321b7c5468e65208e2fdc1f5901f17121c4454787e31e522d8c5b387bf0fba1fa454e87ad18fa3ee466683851f1e068c5fb8b23163a2fc421a82990ec22b9c4af82d90aae273c525868b10a5068e710867d189e309c7c181cc80c339c457b8e79191e34a45c58023024a143c5cc822b1f1e0be42818bf30db6323c0928bf508160a6422b871717e21d84573862b00c2370c2208d670a8e151429081a285f3215c5de88971f060be4304840b1412273c06e831885f33ee40e6d0090fc1070e05f813d17ee2fcc1f58bfb184a13fc0e182f9058a2fd461186db15ee122a0e1c13d026e02fc5f98bf5171209dc53a8bf707d60bcc20580310bbe2a3c3f18617037e1ef43df83750a4214a40e18a83160618620e1c3df18ee348c0e681c286eb355c0a78bd0839b0e74611413d94ea02fc5fb8bf307d62fec5f88b6d1afa06fc3d487b3053204f45fa80bf17ee2fcc2058031039a04dc53a8d7d0f6a1ecc5418aab0c31073663b801709fd04f658188430de21c5c2a98bf50daa29042cb855f16421b446594137817e2fcc5fb853317f62fd40c68c10817f07345f98bf5026e3dec3668f3f1b0636645f8892d03421b8c38d8e9b017e397408087f10b3e07dc6298bf9203e04f40e6904717e62fd409b8f8f1f723dec3668f3f1b0636645f8892d03421b8c38d8e9b017e397408087f10b3e07dc6298e6517f2407c4a18e2112f62b6c5cc8346827b242c5cc90471f1e3ee47bd813c868f3dec6138f8320121f820e6cf7b1e7e3a6c6c186e31b322fc449681a10e3602fc72e81f718a62fec5f98bf717ea063465f890b173238345ce86df17f204dc0e68b9b112e3e0c3ad86cd02021fc42cf8cfd1f72299c2078e710b763e3c80f87db1c421e546508c630ce20cdc79441cd839a298453c41cd8e22181c42f8b8916061c5c53a8009119616842d3855f0a6a2a3c3f183250a7a27545b387dd04e6158458e856f16ee370c6e786ed10c504f66138f8320121f8209bcf7b17e62fd43668f3f1b0636645f8892d03421b8c38d8e9b017e397408087f10b3e07dc6298bf914ea399479487ad199a33f42dd81cd208e092c710897b15b6309c7c1875b026e39c461d813d017e09dc5fb8bf517f230945f986cd1ef63cfc74d8d830dc636645f8892d03421c6c72e81f718a63ca43d68ccd1cca29d40e6824b1c4225ec56d8c271f061d6c82381b102021fc42cf8cfd14a60024313898905e60fac36f87171606240c6ca8a9511d2280429a8b9b18ba1e847c7879f113e103c1a38bf117f22c3c5c188d3178a271c7d286730fa90d1e48d861716ee2a0464a8c7f178a308c67289150c120b1417483110da62d6c172413d977a383462e86df0f4219b444f840f1f1e0e2c804843c826f294c0048627131229d442f8607026e2a3c29a86a31b262d8c09e88e90d5e254c402424b94a6250c38b8b03151a240c3b387610ee6370c2b386e70c062a0a0e6c0bf17ea2fe42dd81b11ef62fcc3668f3f1b0636645f8892d03421b8c38d8e9b1cba04043f8859f17ee07dc6298f290f5a333467e8e65203e3e3c0e685330362057c5b241cd9c4225ec56d8c271f061d6c7cb8cbf1c1a1b7c38b8cb918ba1e7c44f840f031e39c41c58c630ce211ac7d18fa513ea27bc4618dc30a8a1bb46c385bf0462341c32b418f8e2e189c52989891712217c6cb86c51b5a33a42aa418d858a0c1205fcbf11b061b8c6cc892d03421c6c2c88f7b1d361b7c0c78e211162092c62984691b82167c05f8bf91ef6360c3718d9917e224b40d0871b031e22c412585911d36) (ReplayFast.packedGroup 6 0x1f7c492874b164a17a440182b0878329bc455437586121b2474d80e51b061b8c6cc8bf1125a068443d8c53020e01845da8fb91ce214dc80483751ef23ca42cc859f07820dd47bc8e9b1b061b8c0728d9917e224b40d0810710f6314c0308ba5175a33041848f290b32167c4bb8b6b20121b245f98bb505e63ee429b901f0bda210c4fb81b1167a0b241df9047128638844bd8cdd1e6230bc1fc8bf317e220cc6578c1f099e0ffc61443f9919a3e0c52843c19cba06c42dd8943077e399461d90471cf21cec5de8f31185e1e743fe8f83070232f45338b2f0f4231721bad00906121b2474d80e51b061b8c6cc8bf1125a068443d8c53020e01845da8fb9198239c45f986cd0a6e3e3c18d8e5d0b76250c65f8e651876411c73c873b177a1dac799876510361fec1c08f290f3a1dbc1618c5c86372c0c5b58bf10a72210c3788d45167a1f7c4d3884d0cea0bac2c486e0861301845fb8f7b1d3603946c186e31b322fc449681a110f6314c08383091c1a2e7466e876b0b3e0c6418d8f7b1d3603946c186e31b322fc449681a110f6314c08383091c1a2e7466e876b0b3e2fdc0308bf3176a0c6436f8e5d17363ccc3f28cfd0b7614dc7c78fb91ce21b3480f8bfb031a40241c08f3f112e3e0c3ad8f9714ce2f1c40a846508ee10dc22e86851e5231746509013204e1edc3ed8e21066d0c6e80481efa08e3dec74d8d830dc636645f8892d034221ec62981071c1a2e7466e876b0b3e1b7c72e8b9b1e661f9467e876500c22ed47dc8537203e3ca434181ee86331c5c5818f8f176a2fcc1f582f31f7233045d68ba50a6e407c5f8815d10861bc428e8c030cae1d2c7948597148616fc3c3878b185e0cbc3fd889d06c2307c18c815d05e60fac1978361183e1bc45b68b03203e126c237886f20123514287892517ca20242ba88f9077a342218cd04720120f02184c06101ca2fc465f90471ef63a6c6c186e31b3224b40d0810710f6314c5f98537176a37042cf8f3f0dbe1b3480f90091e521eb466683090ebe25ec4a18e20861333f47dc8f291e622342072c0e517f10a7e6ae865681cb1c5c18c8b6b171225dc45387bf0f7a06fc5f9837505e6018429b8bfb17e2217c14f83090c4618b444584ff1912102c686869307fe0fe455988c91092190432182eb0df6195c2a380e510f10c265f8831916d62e244bb88a70e2e06fc5f9837505e6018429b8bfb0612102c686891d1566213446184e710321bb46498dc286130a7c38b831916d62e244bb88a700c22eb45d28bfb17e20c2442f86c50c0e364c3df87bd16d625dc5c484b109461dfc32984d30b7209cc17385a70ef61a9c2ac8577055e1f6418d430986322fcc3668bf116d62e244bb88a70f7a1efc79f8a4f1cba360c37183451d360a7c47281010fe207dc62986df1cca38844bd898b19b2339c1ba885f0d8a0bcc7dc8061203e0c244908537201211045729047184e13b227fc88b10be1c5c5d68ba516d625dc29b8bf109fe217c303871717e60bcc4bb8b8917e2168c5778a61116e292429e88cb057e16842bd8dc289ff2acc46089e3057e12a417585a10ef6232c56a89be8953217c38b8b030dda1dfc49384a9130d139e5f8858f167a168437d8d5d01ca151a254c24f000d0a7e5f8831916d62e244bb88a70f7a181c38b81bf17e60dd417980610a6e0a7c254862d1272222c14682771806195c2698861118112a65fd831912ee2dac5c488a710be2fc42578bf305e6366418486c51d36360c3718319149e39741a28bf1125a06840fb8c5316d62e244bb88a70f7a1efc79f8bf30d9a04043f8892100c214dc1ba8fb9203e40242208ae5208e3ca43d68ce709da309c4a1890a853f1c5c5818bf305e62fc4644840b1a1a0a7c2a1891d1aba12a468a44419606272c17388ff155a1bb4669430982de05cc49985e9116e0c243eb8da486eb2ed4030431997f22fdc030853717e60fac18c8bb519110c6674d8d830dc60c6472e83451b322fc449681a103ee314c0808bf717e60fac1798f7b00c214dc80f8bfb174a2eb45da8fb91f1e0dd4706890b0ed6167c42f86df0e2e2e6438283d90792168c4c9838514c20c9446582d90b5e1684110889d14ce103c220895f052e1632220ce210ad2225c7c18f9714422cbc63190470afe0d848048c1f202611943e7443d94c21c5c42f86071712364c33b8d210a762bea1cec85f1326157c1ef85a708190dd60308bb517ee2fcc1f582f30a6e2fc442f83d90792168c577838514c206e44fc88af119616bc340431996da2fdc5f983eb05e6018429b8bb5149a264c1ec42838b4e107a09bcb930a8101865fa8bf300c22fe45b5897717f6222453a81b10da204dc594829912ca07361798b030e2e24ec36d8c8e826f3a6c09b806117f225dc44485bb1ce239746c18d9917e224b40d08e651cf22e2c1418e0d115a2ef479986e3068a052c629876517e607345288a631e7e1b7c8238d1d08d21dac40d86cd0d92402418c8f2918ba38847c28f8f0a450c664bb8bf916d62fec4448a750da20a5c0d8812d00b22fc46da85e917de048c5f982f30d92407c69d8d1118ba0f447c2879a839b3a6c09b8d830dc639741a2806117f225dc444814b18a616ec7388d9917e224b40d08e651cf22e2c1418e0d115a2ef479987651a3a11a43b5881b16d606c4364901f0a661b7c18c8061026e)) (q (ReplayFast.packedGroup 6 0x3ee41c0880b08f6110c22e856b0f8e2c743ba903f10ee2f1c35786b114ce22746668f7b12ee100c2a88a54808b2fcc5f88019003600741b08045033e1acc43b87750de5066e312872b14ea2e243dd8d411a8624d43038277163e0f7c5fa888114c20e7412f8613046d00fe01f8bf4829b25dc1de8f7b146d01760a6853316a500fe5f8806105862fec5f9818d05f6161c0df8533007e102c15484350532255c13786db015a128c6c68d290b96140c51c827101ba151a01fc2c317e200fc7c78061125a07bc6c186e31cba0d140a5805d11ca39944258d1d08d239c473c85bb10ae328c3b586df17f235247068e21203e36642d98f330eca206c0cd82a5183e1fec0d28bf917e2018401f8d490b0e1f0c347885b0c4a20dc53a8c03033906967dc900907023ca43ce8a63113a299c5e387e7204e404c5108c9b18b9066e01f8bf117e601841e58587037e216c3128713106e2fec1f58bf90032006c0cd85870f861a3c42d86250e2620dc6a481a51a8e1e1458a89490b2e04820cdc19b14f210ac0b2896314c219dc58185450c9a29d400484bf0f0e1e2c4618905056622845b38b370595069653a819c807f069413d81bf17e607bc5fd853309560a6c1478c2504ee14cc0d3849105f60fac2b885ef15c2020c27c83c1122e00fa13dc0610b0e2fc2115cb1d134900fe01f89c8834b2fcc24882fb1625066e299830d096d04de42e82e880bb0b0c5fc806117f6066c5f88713052e20dc09684a317e60bec312885b0b0e057c0df85331b66219c1e58b031a92351c02e8a53034a0bac6d68d8d145e2b9a02ec533025a0a9c251818d05f60f2419b827b00ba122421583a680bb12dc09b805c834b0014115895b0c1214f20ceca831b5a272c5fe419b80ae007400d801917e21c4c14b812d054e128c5f982fb0b0e057c0df853310ce0c34581819b034a067413d8545080a21446ab42c397f201845f983cb1a810a7e6a08dc7131e1c7a11fc4e5143e28620f7cbf9157601860308bf4827b210c60540e597ee17b41d68bff09ad01860308bf8815b006457b406180c214dc5f98bf1176a0bcc0568c891476343414c83ff13262fdc5b58ab310920a7c0308537192602b60f786c91d3603946c186e31b322fc449681a110f6314c1848e0d173a337436f823f1cba2e6c7998765020e1dac40d80ad1ef21f943fe8061176a3ee429b900906360e047c18cbd14ce0b0c0308bb51f7207bc3648e9b01ca360c3718d9917e224b40d0887b18a60c247068b9d19ba1b7c11f8e5d17363ccc3b281070ed6206c0568f790fca1ff48048381203e0c6c7c18cbd14ce2f1c40a85bb036214dc09e8e711996388418c8c9b144211948098477204e10dc22e86850f6e1ec47c7879e8587411c5978f8f1f2d02b674d80e51b061b8c6cc8bf1125a068443d8c53061238345ce8cdd0dbe08fc72e8b9b1e661d94083876b103616ec0d881ef0d922fcc0308537176a04f419b82f31f7239c480f8bfb07d60f24551873d1f1e402418d83850ff60e045318d67113a38845338bc706320b0c64d9047144211944ab80a7202602b44e687ce8633360c21d8f28847f2fc41848717160607bc5b5813d1916188c5f98061176a0bcc6608bad174a14dc11f86f1108614741f585a302ba29ec4d3874b0fbe165c1978a610f0e1e2c15f8b5106c61c742a8430983de1b2474d80e51b061b8c6cc8bf1125a068443d8c53020e01845da8fb91ce214dc1848f79063239740d885bb12860efc5e68c3b208e39e439d8bbd0ed62e64799859f0ffa3e3c44e8a67081e2cbc7cb8f830f3a3ca219bc2f307ce306218cc06103de0c245f88537174a2eb45f982f3027a188c31081a392ee2dac5598b030e2e210c0d881a311162df44608649057e1de20d1c8430de21c5c58185ed12ee2dac55986e104ee09940be817b03460afc3d384d2861304f45f98061176a0bcc29b83eb07922a8c1c289f904ee099a11fcb0312ee2dac55985ed10861bc438b851d0e9607643248b7d1372222c592823e83df3a6c0728d830dc636645f8892d034221ec6298107027a2fcc0308bb505e63ee473886cd0a6e2fdc7bd83eb0792168c551873d1f1e10141c281ef00c22ed45fb8bf305e604f41f58aa3070a14dc1e489f904ee099a0f7ce0d173a1b7c66e876b0b3e0c6472e81b10b762e6c6b38f331c421f942038cfd189a3e0c3ad8f9714ce103c80481b10e2e2fdc0308bb51f722eb45d28537203e2fec5f98bf103de2f1c4ab80a708ca16ac0568657139a08841fc413d80c214dc5da8bf305e604f46868bf119120ffc51d899317ee2dac4248ab305320a7c0308537192604f214fc7171186370c376881903620a7a158c4af0ea504f674d80e51b061b8c6cc8bf1125a068443d8c5306ea38345ce8cdd00c23304184813d0dbe39745cd8f330eca2fcc366831b0ede041c3b5881b0b7640243648bb51f7239c429b901f1f1e1fec1c082b1113a38845338bc7102a3cfc3ca8c9b144211948098477204e10dc22e86850f6e0cdc79443f99442300218dc79d1e510ac6030853701ca33045da830906ea04f45f982b103622252158d0471f7240243648e9b1b061b8c6cc8bf1125a068443d8c531c1a2e7466e86df1cba2e6c7998765020e1dac40d8f8f0ff60e04366876f0586317209ec71716062dac5f8813d10861bc45a68d450636) (ReplayFast.packedGroup 6 0x18a21fcc2c305a610da1facba508050fc65da8627144a26d428343e7a0760d3a1e5cf8f05510a86150850508122dba1e0cbe919ed0ef65fb816f02e619dc48e813883c7078c2b48f33080d08fe16e82e3047d0a261fd828914b90ece256829b08ad0eb600685dc874f1fcc078894e86eb410423b4363a08216b21acd04114350d3e8208684869740fc23b4347a07e16b219ed03f14350c6e80a902686133ccc3b242d3a08e1b5a165d04708f50b0e82387c88583339c38242a98eee1c12153c59f0e090a8e67387fa853f339c3fe42958eee1ff213dc7830fa109c63c18f8484df31347c242619ad62fc212fc29d0332346a128c5b5069508de21787a2845706dc5ec41ff87e62562091c52d024507be4a6851a83a7003c340419d97620672004ca5f001107361a78bf4834f2c1c4c2413f827604fa018cbf3005a00c40d38bc317e9069e297802c834b2d8c5c18b60833b2c8c381419b82b634f408b81fe80632fe40168bf703362fd42058bf305e601645f8891d033a00c44218717014501664b98b9e80632fdc02c8bf5033a06945f98bf1005a066c5fd840b05e62474298830317f22fcc179803103a60d9c51d839318cd06960728bf8833f2fdc5bf8798833b066c5fa805917ee00b45fd8bf317e22fe40ce897701ca2ed45b58ba5156606f4644840b05e6247434683f1109213341c8839305a6319c38b88c31b86151437688190cae0a344208d5d03fe07e414e82a302b6024c2a385d30b5e261c3bd419d97f22fdc5f8819d08061c5c01681bd03362fd402c8bf308160bcc48e897714ea2dac55988491186370c2a286ed1032195c14688411b2206944208bf71a2e1efc3888b6b14ea100c5818717136a26944c385d31366190c0cf41a594760a542668a8d03f2261c658419f8b3a0cf20cec02d17ee066c5fc805901ca32120cdc52f005905362b28d16829320dc32b8d47103104e656f8bf68247109c45540e592ee29d45b58bb7136d0166016852f005a01640e58bf50e2e2fe414c8bfb0a122fdc5f98bf1176632cc20582f3000a03941fa8d5d0cae340a072c973173d016602c8bf481472fdc5818b7f01c901665fc805908162fcc1798bf1106e00b45fb8d4907ea300c5fb806196d625dc40c405d9ad2206202cc40b17e60bcc5fd802d00b2142424981b700620a645498b6f1966053c36d80bf09be127c66a83e7045e26a451c844501460b0437e40598a5e00b60308bb7005900fe5b18b8316bd00b65fc803f17ee2dac030897717e22acc0a6885b0c4a1cac4118a550f821f0c0cd8bf103de2fe401f814d17ee25dc03088230f821f0c5b58f8f08723ee40df842517f629d43688bf30daa39c472e8d831b3224b40d08e651cf2189442d85bb0d923de45fa802d14423e5c7c18c27194630ec257812d052e05246cf812300b2088c34b82490c1233ea016cbf100c207bc5fc803f17ee2dac4bb814d10461f043e18f8f0d923de42128d830dc639741a2814b1b3224b40d08e65109634742348dc10b3e1fec5f98bf50d9a3cfc21c8fb91e52067401f814d17ee25dc0f78bf900c22fcc36a8bf110463de45fa86cd1e7e2dac2128d830dc639741a2814b1b3224b40d08e6510963ca43d68ccd1a3a11a46e0859f1ce239e4312885b0d8a16ec80f8bfb092201742518533187623dc8048ca3005a309c7c18138833b1eb48238ccd113a1ffa0cdc8371606300c67889c10b121f2a0a6cbfb007e2fdc4bb8bf9104606fc5b58061084a29d43688b2917e62fd405681cc808b2be4115403f83de2fe4030803f0336360c3718e5d068a1fbc0fb8d1d1cca2fcc53a86d517ea0114205814d109611a46e08e711cf216ec5f88d4917f61b6c60f8f3f0ad612c46a5904707d62bdc0d885df0d2e34a436881250462143c5b58d550fc63dec3e0859f1e522a0c3d682510bf22aa41309009013220044bc8d36833701140308bf303de2fe436a8bfb17ea102c0a68bf50db62bdc612848b05d233920a6c5df1a8101160f78bf9007e29d48238d830dc6397468e834500c22fcc5f88d99125a189442d81a10d8a07dc7328bf51e7e1b34794814d17e62fc403081ef17f200fc5fa86cd1b061b8c72e83451b3224b40d081f71a3a39941f586d50336212c2348dc11e7e3ca43d68ce71ce239e42dd80451876328c7988c2714c633f4312885b0d8a411c80f9009033a2fcc5f8806103de2fe401f8bf507d629d436a819b036209dc7948e5d1b06366449681a11cca39c473c85bb008a30ec6518f310dc60d140fb884b1e7e1eb46138a630d9a34742348dc119ce411c80f83611626308c24c82c91f1e067c01f8bf914ea18645f880610e562a544748904833f3ee41a38b6b07620ecc5c7419d983e0a941ac898914a6067c41189a313f505363f68e0d0fe220dc36f856b0b0e1a3c14f8b9d091e300c6238b1d16461f0c73887c50b7e06743d685bb19463ee46738f8f184e3cc43fd8a63113a05343ff8a211f2e3e0c7c28f7b18ba29542018da317063884469877510ed067e7bd8f831f1e1d6c21f8830808b2fc4030862510b61b1401f81ef17f229d43958bf30daa2fd402282a5183e2fec3668d830dc639741a28d99125a06840fb8d1d1cca0fac0cd884b08d2370479f8f290f5a339c823901f04ee30940d88297194a3e3c80487fb033e26241e88d110466165430b8038833f))))) (q (q (q (ReplayFast.packedGroup 6 0x64c5b6802d17ee25dc559824b0f2600c41018bf30d9a360c371892d1b32068438d807912aa1c9474d8c531e7e3ca43d686c9020e37047bc8ccd053e3ee45fd83b30a5e072c004853905e6407c1c081970c46250c43c83371f1e3884147889d12f6299c3af8bc7117a205461e8f97144222d41ac83f92076273418f81a2832f02245fa819303562fdc125819717e2210c59e424b97e2064c0d5802d17ee25dc10185ed0e4a14bc5b680090a722fcc1798849049628f431181a2849700b45fb897717e60bcc0188bf10bfa1aac4f1858b159e298426a419781123ee45f98bf50d9a360c3718bf1006224b46cc81a10e3601e44aa81930e4a3a6c6298f3f03563ca43d68bf70d92041c6e08f79199a0a7c8048381005a25dc1018b6d156614bc0e5901f0f2624844058879052e3e3c710889d12f6299c3af8bc7117a065a101cb6d15662fdc0048b030e2e210c37883f5027a1d2c561819901461e1c3c585fb0bfa187c2be41ab805a14bc5f982f31939022653a819316da00c45f885390c4e294c5da898903562fc401881930e4a2fd40168bfb17e6022412541ab97ee17b4512843917a621243d9820317aa1ab44e381aa840726245da8b6d13f623ac47486e109a60bac44889ba81130c0429781cb05e613d413b8c5713f21b4c041808910f2081c1018177022e05d4653424b976a294c3138a7516061c5c42186f1151a351409e874b15861d746ac4193805a14bc1258bf317ea2fc40188bf903261b5442d86250d8a00b464e8bf712ee2dac1de8ab305d60e345fb8b6b15662edc395862510b60024581856b106e100c43888c30dda2c743e1874f0b122414493888b049e2304003868684ff2c0c0cc424b97f2064c5f8885b176e1cac53a8b030c62352c54a89a0832701e42dd8e711b062fc4018892d1b32397474d824b0a362ef45f98bf5005a0bcc0c98c9d17ee1b24804901f1e7e01e42dd8e711b062fc4018892d1b32068472e887d1d362e2c61f8bf317ea1b34371871b12aa108c66c87310b2211a43b58295005a0bcc64e8f79187a32f47dc8a67081e2f1c40a8c5d0f42288409f87b11f1e1e7a0c9d00917e62fd436680790b7639c46c18bf1006224b46cc81a11cba21f474d8b8b0dc61c6c4aa84231e7e3364125851b177a30fc3988bf918ba09bc7108bb51e52064c3648cbd0b2211a43b5829516d6294c3138a251312407c21f82c30d922fec1d98bf305e61b3401681b7203e0e1c1f584f506020f8c7c784051f2e337c5e3827f005a13d474d80790b7606dc5fc8e5d1ce22fc4018892d1b32407c5fd8d831c1a1b7c42684790ce622d40bf903b206640d422d8bef08c20a82161cf7905f221243d08cdf178e20540168bf10062189c0db8bf9203e21e414e894712420cf41fc903b116a19cc7c7879e8543296c2ca419397e61b3413780790b7639c46c18bf1006224b46cc81a11cba21f474d8b8b0dc61c6c4aa842319b21cc42c884690ed600b40db8bf917f6407c5fb8f7b09ea0c041e5875b0f42402421f8f8f0f3e227c5e3827f102a383436f838b116a04fc0bf846b032640ea13fcc6710f209dc462424b80f216ec7388d8317e200c44968d990342397443e8e9b17161b8c38d895508463cfc66c8bf317ea0bcc366859108d21dac01681b717f22fec284901f025a0a5c48089431b6a40247068f8f0dbe0e3c5cd8c3f0e620b0413f8a75176a092a13fcfb9070232745fb8f790d9217a461e889d17de3e5c533880b14422f1c0cd417f902a0d640bf426b9e5209ea12acf7b1879066e45a833d20760fe20c7c2c919e905fe16982c3088504fe18d8359058610dc16990090f6d01e6016813f070e2fcc1f5803117f62fc42978bf505e6095426584db17f2327468983e30c0e189c1b38989080a102419282d9031e2adc5e2827f04ee16bc359819b06a6339435e849f193230846a8817f00f109560168bfb027e0e1c29784f51461065e61e83fe827f2fe45fb802d027e14ac5fd842717e62fc40188bf511561c5c5b58a7507e2217c41f81970e2225dc5598b8905f609541c9839112ae1574601865707f509565f88bf716d629d41f883f50e222fd442f8b890c0e0ea45f98a3f0d1a298421e832513aa232c311862d0952168412a4199918635941754197805a14ac5fd842717e62fd44558717037a128c5f88bf716d625dc55982fb02be09ac15084d104c615740cc81971806195c43f88f302720cd448e4347a0761e7c4e287b1068e31ea150cbfb005a14ac15081bd17e6109c2528d7b0912123417d83d9066e2ac45ac8b3a880f2f1c1ffcf97067a288416188b5086e40ec169428d8fee0bac37c87f4827f2fc40188bf716d629d41f8802d12ee2acc0728009037a0a345fa885f075204fc64586230e222c0c38b83f50c5a13fc4458d170c322a344608273130e0afc19288410e861a443ec8780827f2fc45fb8b6b005a25dc559852f17e62fd4179803110be1b141de82eb07fe2fc45fb8b6b005a25dc5598bf50a5e00c442f8bf305e61b141de82eb0c0e364c53a83f11712039400483a90ab6053c397815309be04fc3468a61081a275435185a713c21abc1738953111608f21ffcc0316061c5c63c8c1c851b00b40de8bf117ee2dac4bb8bf317ea2acc5c480e50a5e0bcc42f853f051a09dc601871116061c5c5ff83fb85d6134c1de89330c42) (q (ReplayFast.packedGroup 6 0x2fd422482f9203e02ac70683491b72388446c86df17e63ca41f986cd05e62cd409483db1b3229846688c430b32080c0ae893d07d5080e7948bf3025202ac70683491b72388446c86df1b3233446218599203e39c47c78bf71ef21b2423c850b1d360c64617889d14ce103c5fc8b030de2080c6c28f3f117a30f47cb8a2118c60a7c40a87b105961e7c21b8c5d08ba0eec33d8bcf06790fae0558e0d069236e471088d90dbe33446218f8f0e2e2fe48048abb16061bc474d83191e7e336445e8731055211141c08a67178e2054165843708ba0cf409ecc1f027a0faa1e4c71705f20ffc5fc42f997ea0f2422b82f9037e241c5fc42f985f22fd21e4c1d907f50dae5fc86f11a1d09d613a890c83b33ee45fa830717f62fcc1f987b9166a36641b5815d031a07640e380ef007a0cec197436b9e523cfc0558e0d069236e471088d90dbe334462187ad17e604a45fa86cd0fe2112480f8e711f1e1c5c5fb8f790d922dc423c850b199a3a6c44e831914ce22f42078c3d1f2e2884631829f17f21ec458186f104061e7c6c28c5d0cf61e4413c889113be0dac2db87d31b9907665f987b907e60c1c5fd8717079205740c68957127a28ac5fc847d15762c0c3788a75066a12640ec8b4d17ca23e222bcbf507f72fec1fd8bf307e6109c0e5830707660e1c22b815d09d60f8c46388730482101427885f30ff10fee5fb8b7117e6109c28481cb060e1c5c5fc848f16061bc453a83611a1e2d346a282c9080e0c0c515816502ce255c26f83fa8807189c4fd42f985f22fdc5b88bf307e61124183871717f2123c55d8b030de2241c48d8a7506c2126468787df0a1e2d346a282c9164a101c515847508050be61838bf307e6057449e8bfb031a112438b8bf915762c0c3788b6d123629d4247850f169a351424c840708ca28ac19a816505f11196378840711f228ac23284628933120413c8264891f2fcc1f9871717f22c0c3788d0f059212e44b384751456373223ec15d17f232d4197419b99be1e7c5e38673033511ee4b98b7f15d62fdc2698a0309ae22142f5892288e7299c21f8bc708e50a8622e82a106b10eee6cc8e710dbe38347108c450cf636141dd81a088f31ebc5db896f123229b2146cb890f52181c146447789a616da232c08312ad115e5078caa888b2a9c12a4441853a36aa21eca1510ed10ee61e8aa6886b211467640ed81da22e21d5c6b5075510962f18a88881b2c3427443fb80fe0fea203c92503b20c4c5f283f488071cb447e431f999a0c7a0dbc731079609540db43ff976a1f321fdc46307eb2fec45c88f9024a33ba1f8c83319fe24821f5c519183e02343c4874904f209821ddc8430753192c2a9438f8126199c130438b96161e2c3a4437b97ee2dc45f785190bd6278c646804306c2321c6d0405b80b603ba0c5ce0d154106261e38d30810f0c04023827d07fa053c0a989f9010e2fb20a2c04707fa2c8449e8c2306520ba448b818b031204940a24375808e09f41fe8d6d06ea021e043837b0a4a035a1bac27d008e129c6b6436f8f122faa18cce7106322da21b6c36f11850d8e3758b2c869f3de461788bd05273de437a8292868f334413743338a8a154a18fc3cb187a1d6c0db428d830605bc0a1885f05190c6e14e88d686331fcc7108e0d0dbe334461643098d9232f217cc1671aad0b4e3da89a48587255c1334247848e2ef214ac31b102a0dd414a8442853f205414f42a1a01222d214fc31b06ea10dc14ac45d069e40243db400b8802002a137cbe916d1091e6308c5f048d09ae5d4840284a73e3c1294255913a1d6c364825484a709bc3ad8f9708f907be44e81b683c73cf461f826a81130e0404441b78702299c05141a18d5633fa0cbcb451895064e364829481472f1c3cb82cb067a287204fc2cb144210dc45a835908b9022644e880b14ce0b2c5e3833d10d100ce5fb8b7f156600ca03ccc3d101622740d5403196fe2fe2016c089005a14ac0188bfb005a0224213850918e100ce38b8bf710861bc4083851d0146370c2fe86ab0bd228f4519864904a61e2c30f81930b1500c65fb8bf916d60a7c4bb8031176a0be2018c089005a2fec2138bf7036e14ac2848bf317e23ee45fa83b3006638847c780310c4a3a6c19b81e3206640d422d846114b6099458d816502ce36bc279869480632fcc01680890a562fdc5fa8f8f0066388480486cd1f72407c5fb86c91ef23ca403c82a10b7600c46cc8d8317e224b4738829f1c1a0ccc1c78e5d03de328c79f88bd187a3e5c51088b50dc6068438d89550b22108c234876b185e07c41c08cbd14ce2f1c40a80890dbe2fe42d98c5d0f3e1ec43db834f06da0d8c74d83bb10b6363c0cb809e806700cc0af856283c7407c7bc8bf301120a7c150807917e22fdc5fa86cd006236646c1892d1ce2383419986e303421c6c4aa85bb08460e3c72e81ef19461b7c2d98309199a1b2444e8a6703c630f47cb8a2118c61644234876b03e2103c4059009063222d41a342a197e20a7c5fb897704062fe214fc02d011214ac5fd842717e622ac5fa427790b61eac423424b9a5a22d409f83590f6227f41fc408981122fe20d5cfb914ce3e3c20341a383960a5c67c419797e62fd4179803117f62fc481990351176248460f8abd0d4e19dc1b08c588327297c604410796061c5c59f4089a0122fc45fa80890356) (ReplayFast.packedGroup 6 0x23c41f280810f1206a41ff877c81030bac5f28ac1059e0af45bd89931b8a298462a40338b421b1409e887680632fe4019827d17e60fcc04080b1070e2fdc023809517ea2fec09182f3039614240188391072632b44fc839502c6021c39587af176e067c26c8725001229d40d289af160226340858bf70c76365441589c109c61cca085c3db14c2042c19d83350916044438a410b98460b2439a89df09a6042c4e38b0d0b42224c0e885c481632fd4058888107e62fca058c19d17ee25cc5fc8bfb033a2fdc0408031010e058c3958bf5006609f45f983f3008e0bcc3308123012a02c40cfcbf914ea1c944c680b4833b2fec5fa80811956021c5e08bf90c7600cc5f98123033a23ac4748276833b02045fa808719562f0453a8be282c7216c043413d8d7e2c0205acbf3062a122c61182c9155608f2043c13d016a02045fa8033010e2fda09ec03317ea02040438bf704fa072c134829d0e2e058c6428449033a2fcc1f9804705e6108404a80b117f102d60198bf50102021c0e58b71062a112413e819d17e62fec1f9804705e6069c245807f131a35b451f83e1060502c653a8bb517ee2dc40588a75176a1ecc3da8a83120502c66188903142a28044e08732810f32ac13e8267190a072c5f9808717f502060408abb17f10206058803301560204146827d04ce053c6c481631d362fd47c78e2117e63ca40cf86cd0252366405a87f31f72325c46c8bf71ef2314c2cc8f3f0f5a33343648bf9201222ec80f8088816302ac040828d01622fdc3648b7100663a6c5fa8f8f062a09f47108bf31e520fcc02382f30d9a04a40d3848b131a06d47dc8b351b321fcc46c8c5301623de4019816301022fe480488bb1e7e1fc409e41b5976a0f220d3cc2317f20b2455586ef1a1502c6019827d04ce053c6c484b3016102060408abb17f1067e5fa8bf3166a23ac5da88e9164a35f45fc40b997320222040cf2917e604a474d80ab17ea00cc04083f3016a2cd46cc87f31c4236242d4814f192e2fdc52788d918a616643648f7902c60bfc1ed8a611f721b342248f8f17f2402480f80b9053a36aa05cc19f011233343d68f3e816b23ac5da88e9164a35f45fc40818102069c4c981b517f102065fc8f2917e604a474d80330b52053c6c480b909662fdc52780ab1c422fd405a8b351b321fcc46c8c530b320fcc17983db14c23ee43648f791f1e264c0b180810d9a067c804813c834f1ebc5fa8bf307e6069c5fc413d9e7e407c3d6813c833f29d4019827d17e60fcc0238bf7012a2fd41799033206a0dec55e8313131a0bac4a385a10ca2188c2b385d3033e271c5a840b5806616a43978163016a2fe205cc0330b521cbc0b18bf517e60fcc4408bf9016b2ed453a8b0315d902c65fa8bf307e622045da80330b521cbc0b18bf914ea2c0c576408190b60a745fa8bf305e600cc02383f304fa058c2d48d8910f21cbc0df81c717f229d45b681a713260e1405c80b50162229c41e8bf7127a2c0c197850f17062ed45d280950af22fec1ed84b1163a0cec040885504922774648898c834f241c440419d89ba31a209ecccd0111042e26989c7030d02262858088820f2fe45b68bf305e60fcc3758315030605bc0a1871717f2343c581827f04f20b241b18049131a3202019c033062a060c0b781430e2e2fcc1f98bf505e62fe45818a7504fe09e41b1804906fa263411d409f976a29d42898a768067041c0858bf7013e293c5fa8bf307e60bcc59a842107b60e54530860710be0fcc5fb871717f22c0c378803316fe340426985b513aa0aac5c68b8505d61fdc2ff85eb0d6e1ae413c80cf009237341c584f6820f042c04f810717ee178c529860710be069c4b9819d0e2e2fe43938b030de22dfc21287df0b36237452c84d308f6169c5c885b5163a1aa45c282ab0755042e04f8bf50216027c5fc8366821732ac4ca8a4d16da2fe2083cbf5013e0fec3d4844911aa2db45fc409f97ea11245f98f29017a1b341f9820305fe2fec1d9901f015638341a48db91c4223647388f8f0dbe2fe48048b030de229d45b68d7513ee1c24164825d127a027c1fd81070a12072c5b68a750de22c0c5fa844905fe1c5c5da88eb140228545048d9515e224ec21a8b251646069405f83ab18fe2c643b4876d10ed041e7dc8cab07d217e45fb8f79006636643648d850f22334479f810b18861fc445e834f0a1630f4533843f178e20540d5903308b60dec23088a906260a7c4c6409f84060bfc5fa8bf307e62fe45b68a7513ee0b2449e8d7520123ca405e86cd203e02ac70683491b72388446c8f8f0e2e2aec74d8c530b3207641ff8fb90bf20f6c6cc8a610f220c643ab8107168a1cc4154809f1f1e04f42228472813f0a4c1c08bf71ef2299c3648197178e3e5c40a809e853f012444341079b321bc45818e7101561b7c7068e210cf60eec0838d84827b1bc45818717027907665b68a7516062fd422482030e2e12845728ad903b21ecc169420384062fdc01882f9203e0a7a1e4ca5308050a7e5fa844917ee1b247bc8bf31e5202f436680ab1c1a0d246dc8e2111b239c47c787170dbe2fe4804836b14ee352c4488bb51d363cfc7dc8b3518a61fc46cc80330a161e4418c8d8507020d3c45e867b14ce10ec62e8bc71f2e1e7c40a824a84072fd410182f90e2e32ac5fc8a7512062ed2101c3c91f72))) (q (q (ReplayFast.packedGroup 6 0x6f413e878906de1e045fd84b1025e109c140852f02461e24074805d0b42132409b8781005a01840a1814704fa19fc0eb8b0d1a021d1c10488110fd605940b384df17e60fcc6bc85111b92237209bc0e900ba048c1b7878904fa168400186a103ae0174016803104f206f407484b117f6109c3c0812f09921d242a2841f026d0a0634f811197f614240628110826f243c28480c5026d048e5fa8bfb02462fca13ec02d14c214bc52987b917e509ee46b889310222522074c02d0a5e09da030cbf900ba0184016852f04ee1b1432786250fd6201c38c865680c32fe4297802d04ee03a45fd827b0c4a018413e8bf716d60a2c1ca8b0305020bac6a98058851714bc02e802d04ee2fec13d806104fa2fdc4bb883701d20a2c1c68bf31af20f145dd87c308710a2e31282eb027236b46998bf4850320dc37687851ad21d3c5f3866f0cce173a13ec38710b101865fd8061070e2162030cbf5060e14bc5fb8061147e0e545b58ab280c32fdc0c1806084f709ec17d8bf284f700b43f5816502ce137c5fd885904f6060c01687eb02ca059c26f852f17ee2dac51f8977103109ee01687eb02ca059c403852f00ba03a458181990d5617f45e2850d17e509de14e885b0a0101665fb8bf5077a19dc02c405d805a14bc02e8bf30cc22fd2076c52f09e60fdc14040e98e5e1c4c3f5405d97e613645fd82790a5e2a445fc828b04fa09dc1e983cf04f61c6401881bd04f22c0c5fa80e904fa0e441c9827717ea27e4581825704f60e1c5fb83950a5e185c27984c3082203b45128d4900b903a60fc854500e208ec26f80e9004e3032145c27d07220e4c13b825704f627e41c38bf7072a00c40de82790a5e0c544c18bf90c2e13cc2618bf5082203b45128d49103103b613c8d4d128201d4076427d8a5e2cd45fa427b84ee0e441c9871912ae0e1c5fb81bd0a5e09ec13e8bf916d609fc59a8bf484ff29d45da89b514ed09f62848b2884f709ec1798bf484f70e441c9827712ae14bc04582990a022fe42b586db0962323a13bc52f0dfd08ee1f982790bca373406b42039b5a19dc1ed41d99712330a0e8c9970f862d520e5c0b1194502960b281b90be202945fa419597122d72052cbf317f62fdc25180a5092205943898013001e2fec5378b0312ee2dac53a81630b4a203c2878b090a8a027a052c2f502ca29d45fb8b6b12ee06e40078013032a072c2878b8917f629bc47a8b0902562c0c229851f0a4e1514052858107060b242308b30839716942f8419582ca003c009852d086502965fc85451606173204cc0990149061e5fc8187176a00c413c80911a6a2e2453a8bf3032a06fc69c880d03960bb43888548832b061c53a8bb5006209e40488d351712260c30b898916bd061e0c381d917122fe453a825d123d061e42f818705e62fca0c3c3ef006209e40488d35171209dc29b8bf914ea061c53083df1326284c11d8b5e830f2fe430383ef062a2e240c383ef006209e40488d35062a05cc0e885a717f229d438b87111206157c0f78324830f061c4c78991067229d413d8283032a080a13dc7110abd061e29e818705d509de0ec86071f1e36641f78fb9006209e40488d351cba3a6c00f801b062a2e241d68881132a168c1c28a610a7a27540c382a509a63dec13b81bf18ce09a4706901f2012146414b80b884ef229c30b81b1130509760188279012214dc6df8ba11326284c5e4823b837e3672101cb0315d907be139853483a3181c0f7869e817303c41a287f303ee04046298dc1035202e20c3c60703a2061c44985a10b8a07be465840c83b32e243dd802d0062024413c8bb71ab606c44c141cb8122260c6c088af163e186c35241c7825e1e020dacbf31e521b3405e87f083530c8471086df068d069e5338f97081e28840ce419f80322fd4245804307e6276c2a3419d98c6205416582a1010d0646010801d20121464051418b862603d465b41719cba03c41a287f303ee388470686df19a20f020b1cbb710450576374887d006239720a2c08b01d20342054c09d015104f65fb83ef06c904a6048828b09f607f2088c5cb1add042e2848bfa820f30fc3988c1b04f502c6710818a81571e7c62e409f97e60bcc1f985cd05661c24164893d080d025666f8f8f1f2d023628581ee810f10dc29b8442810330fc0cb8c1b187900c6018852f010225dc5278717010200c42978f3f08f200c4297808116e214cc29b8bf920120dac5c08a77013e0b244458b251f7206540188537010214bc5c081bf012a09f45f98bf505e631440be826d05323664078829d203e2fec7c786c9010e00cc7bc808c812b2fd404080310a5e00244bb871716e214cc29b8bf9020e0dac4b48a7519c229dc58186f1007e22444458b25163a06a40c88789118625c426985eb0bfa211420c83ab0e7102060408bf7010e2fea046cbf30d9a00c429781290fe2142c1c08e9b05e6011c1f98f290a6614dc0558e21127a305460f80a314ce227466687ad18a623643f9817109fa3662043cbf3008e09f41f980310a5e14a429085330a6e1c5c0ae8bf505e630545fc817d15762db453b8d7d06d606fc12e826d164a0a7414781450532169c0ca808d1a3e33ac43b4081806214bc5f9815d0e2e0fcc299853717f22db453a8b030de229dc1b58af31aea1b54384825d163a2fd444c8107127a226c25a841b090a) (ReplayFast.packedGroup 6 0x22dc46182eb17ea0874179825f020901365f9802d006201d40de811b009a14245fd404d8a5e0174016807507e60e4c01887eb00e224dc55f81bd00c2030c4848501053a1c5c1c88d6d04f2137c01280cf17ea35340f9808b004e40245fc80e91ef23e3c3648e9b1cba366407883450fe607dc62981011c1a06a43b5850b0dbe38846c2804d01fe041408180a900ee22e426c4103a03e40243648f8f1e7e2e6444e843f17ea1b3472e8c6f091615a404080951f2e2f1c54381031f720f3c2a38bfa820740241258b891e52239a07fc52f00ba00b40188e5d037a01840618e9b12123884280829d0e2e366407883450fe607dc62980e91b0a01d41c883931ada38340d48f791f1e1b24080876b0a162fe43f5807104f235341f984df004a033c1ca8f3f17ea24dc55f804d20122e6444e843f0116009c36f88b717de03fc0c18315020503fe5fc802d006201d41c8839304f21fac0388d4d01160e54061852f00ba0fcc49b8abf116e2fbc0748f791f1e1b2474d8e5d1b3203c41a289090fe607dc6298101037a35b470681a90ed6142c80480610a020a7438b84df1e7e2e6444e843f17ea009c2a28b031c42334436f80ff0c0e35bc5cd8077010204642458095023a1e5c09981310a8e0f3c80f81aa8237171c266410b98b62afa082cf8f01e20d143f981f718a604040d4876b0a163cfc5cc889d087e2fd436f8e2103060c5445d81038f0a122c2e08bfb203e12c42a3880b04920f3c00e81ab189215a404040ff9a02223a026c08b0a8a2c0c1ca812f1ade340407f812f062a1be408c8225009a047a07fc4d313aa134c07f8891026d03fe586869f0eda2d0467040d18c0e2e4455c89d480eb2fcc01681bd0a5e1fac13c83f3021601d449789d3008e20ec0a9812317f101d65fc802d006214bc1f9810b07b201845fd8b0301fe06f438b87eb018609e40688311085e01c403a85c7040225dc5da8a75098a29dc6b1844b142a2a0c16c8603083a2d1c1a040d1805a00c4484852f07e6042c1ec806117f6040c02e850107c6043c07f80e9037a1c5c3f580c304f20344049808b0246009c01280cf015e29d45eb8bf5096204144b98b0317ea2fec1f98bb516d6132c53b83731402173438485d30592278c49e832f0e7e092419a812508a104164b983f316d62ed453b8a01118e244c27984ef059230aa068cb03040203444a2892b015e038c0b4816d02d6041408d811914e634ba091c02d0a5e0fcc1ec80c305ca2dac53a806117f600b438b80c317ea0c0c1648973122628045018902820714bc01683f302160f641f180ff00c200c40de89090e2e14043f5827900ba0034009830b010a07142888169145a0804017826111f602bc071816d17f2185c2a28b03183a1cb4082860f02060acc586410b85e62fd207fc0ff05e62fd207fd00917f200b41f98d8501d23de474d80311cba01746cc80f1068a24243f981f718a60404030852f0e2e388406183d901fe383436f8b03035233445fd901f0ed62ed453a8bf514ee2a547948b991e7e1b344748757117a3e3c0a68193187a1b2444e8e7117363e5c21f85bb18ba337c3cf8bc70ce62a1c09f88b508d605fc64f903a81ff00b4297850107e60f8c08783d917f2018438b87eb018609e44e98047107627e4249809307e625dc5da8a7517ea056c19785d51556280457640e9805a00c448487eb00c209e455a83ef0122360403880ff005a00c42978501037a2ad42a283ef070e1c5c14e80c300ba03a43138bf317f62fd41808d1303421b141ba8bf916d629d458182b3033103fe066802502ea05a40b5811b023103a6016852f19562fd2061c02d006206f413c8bf7070e13d41f780911b0204f41dc806901920ba406180d700862fca061c02d006209e45fb8d81037a13d41c383ef01220ee4034813d01920ba407d80e901fe0184017805d0d662a140598ab517f2042c5e0862717ea01cc01580c30a8a14bc13b8717178a36fc43b86090da62aac38a89f915e61d746e1410b80ba00b45fb83ef006209e40488d81037a13d41c383b900d204f406482e9005e189c55a854500c214bc3f58501053a1c5c5e288770c121b4c4fc8dc30eba2f5a07fc02d17ee0e1c09e8bf901660fbc27a809107720324030805d0a5e2c5c65583dd05fe03fc20b82d103fe0b3207fc413021e352c28040e997ee06f4297810b13b101860168031037a09e4030819f01d22fec213852f005a14245fa8bf31af225cc1f9830707c610242028bf9037a2dac5a18b030382048c030827914ea03fc0eb82c90a9600bc5fc870717ca0fd20ebc02d04f206f40308bf517e60fcc0e08bfb01d22d0c2978bf916d60c1c1f18405081203fc28485bd04ea0a3c439847501ca279c25c419f97ee0e1c27a83ef198a02446c08a69027a01ac4c040ff97e62fe40458233144e03cc49586cb0b7903a65fa8bfb17e600b401881c107e6128c2138bf9060e03a403081bd04f214bc1c8839312ae1fac47a84890a120f5c5b5827501fe0e441c98957005a1fac5fc80e481ff03fc5fc842716d614245f98489160607041f98307080a17cc11784ef03ad03fe3dc8a530c76082448b83570a8e0b542d7885d01fe067c51382e8841314242138bf916062fcc277823503af2ce41b98a751a1e0e0c1648461127a0fd209bcb9517c1048e01687a50e2e01742d0800301d2)) (q (ReplayFast.packedGroup 6 0xb5418a805105d2066407e891080f3041406788350a5e01740168bf3009a1c5c13b8bf9000e030c31d8811182606cc6018078820b2fd45f982f316d601341f988d70d46134c04a83150116122c19782c9047a29d2081cf8f01861b245f986cd00ba3664078802d006239741a28075029616ec73887f310fa108c79487ad199a22740da850b203e0fcc030852f17f2001c312863b0c6636147dc860f14ce103c4059009035630f445e8ca310ae146c3c88b6b016903b6045861311ae1a7426985af062a01442458c0306a6203c409841d0c1e358a074c07517f614245f980cf000e0174297802d009a184c03b80d500c206f413b8bf90186275c074871717e60bf407f83f301ca024404985d30cca244407e86c10572022c5fd861304f203b431d88270c66201430782730efa2bcc4778b23163a106c5b9882f07c903b634e85af0e1a095c30e8249096215aa074cbf3019e001c02e852f005a0134309807713ae0b645fd80d507e609dc5fc80c304f208ac41a8b6b0b6e0b2444580ed06222ba43518095012603a207fc6130b162b4c41088270c662014307827315e62ba43b6822681cb0fcc13c8945012a18942c540d5819e00b45f9852f00ba013438b827717f2030c00380491606011c01e8c1d01aa024c072861300ee01e44eb82d917f620d409b82c9111603a4076c9ed14d503a6309831105ce207a03cc9df00f10356072802d17e600c402e804700c22fe458181bd0a5e1c5c0248c1d008600f4067804d07e609dc00380c304f2184c03b80d50c76209c408863318263584307811317f6243c6b18509106a04ac19140d591ae1a8c26989d513ae2fd428782d917f620d406a84df0256112c258856a81ab22045a38bc10b0e20a453a8009034a03546ca86c3105903963018bf3005a00f40308bf91606033c297800701862fec5b580e5005a2fcc01e80cf17f620d40218bf9000e01840de812b022212c42b540e593da0b942708bf51a96063c18140cf8a5e01740168bf3009a0fcc030871704ee2fe4003800d00260c2c0428393038a27b427086090c76185430986a30c1e033c030830b17f2001c02e852f005a2fcc0268393038a1824309860f002627b400684e117821c5c4748902819f0b9c5818af10eba025402480470dce1d2204ac279039e033203cc9e309a6230c13d4077818600b4297839512e612f42108311126d01d600380c317f2039202cc39512e62202026c3f30215001e5fc804d1c1a4024003404d8a5e00b40188501037a01343f58279125e054c0bc817b02fa31a40768bf517e60fcc1f1810f0656056c10080850245013603a8bf4800f407c297805d005a00c40de8061018603a402680770d923a6c72e8d9901e20d1448487f303ee314c08081a90ed63de45fa8f3f173207c40038a251f722fcc7948f8f07021b3445e8078800f29d4297802d009a00c4280829d019e025407481bd0e2e2fd403a8059160609e407f80070ba6024c3338669020a0e441c98d6d183a154c0818818820b033c02e802d006214bc280829d009a242472e8d991d3606a404a81bd01d22fd4061807501fe016400385d30cb201dc3648e2119a21b7c148858b0c0e2e6c74d802d0062397402e8d9901e20d1448487f303ee314c080876b01d23de45cc81f1018601842978bf51e7e0204184843f101631743d08f8f0335040e2a28a9e800f030c0268075012a0184581802d037a14bc38b8501053a09e44ef84d303321bb4634810304d62bc44c38007049e0e0a081c02d0a5e10845f940ff818625da067c52f00ba00b401881bd00c2030c074804d00ee1b2474d8e5d1b3203c41a289090fe607dc629810103521dac7108cd11ef2191c32886271f722e640f883811016189c36f8f7917ea3cfc7c7889d035602045cd897716d61c440e185ce812b013401681bd0a5e1c5c280829d0fd601742c786c50f122fd43278627129201d4497815309c22fca03bc7170a020a743f59033206a22ec55e8bf500ee2984529807505222e7c48e8391072604e46b686c50c9e195a03bc8bb206a40cc55e85fb0e2e01dc2d089210bfa06845e2865102720e5444083f317e501de81a9033157a22ec2b386a70bfa193c4908bef0cae05e45d7407585e62fca026c0e91ef23a6c016803100ba36644848061037a14bc38b80c304f2361403a8391072a0e4c6b68e0d17f2402402680770dda033c7bc8f8f0d92397407883450fe607dc629810103521dac28586df1b0a38840a081470f222fd479f901f0ad22e64040889d012a3e5c21f8bc7150e2fcc62e879f0ce622d41ac83f920762fbc2668b38819f134c0678f8f0d92397407883450fe607dc629810103521dac2858f29185e227421f8bf31c421b7c5fa8f3f0d9a22f461e80950f2e407c5e38f9719a21b2472e81ab067a0fe481d88b516d609fc3398e7117361e7c118837880ef01d41c8852f005a06f41c98d6d17f22c0c02e89090e2e140414e8bf307e6042c03b80030b420dbc3c48d010f0212c4097811109b101de0748f7900ea030c74d802d006201746cc8909072214bc0de83931ada01842808bf904f22fcc026807714e9033e81a8a9b206a307c54c86cf172a00ba03bc717072a0fcc0859009160638343648d851cba0e0c26c84cd16d629ec59c8d0f059201dc1f9850f16821b546b18231040a2fd449e832280ef) (ReplayFast.packedGroup 6 0x1345c4899314aa2ed45f98b3517e901361c28bf7132600b41c88133016e2fe406889e113ba2dac09f810b04f2181c5c48001174a2eb44538c6d03621efc4988269089e0a742d38141009a2fca0a0c69f02821be43c787808283277c4f084d307562c740ed413f870a2fdc1c8899311122fe2099c38517ee0e445c489930a6e29545fc410b870a2fdc3dd8b8902162fe2043c133010d04f65308a0b07b504e64ab85f0806300c40164137806200b2099c00708b904c63e185d6824f30f408b412389c6333a08eca530c06185434e829d0ea1046e13c80850199045e7c786c9186504460168bf307fa0bcc639410f991e006400e861082172dac5db8a7517a903465c486cf01a101464c1805082070d4c43b406780061e2417483710a8a019a07bc2ff05b22c9a060ca5319fd026617a84a31b1a323c0c4861080ff123442740698c7603dc0df827916360a6c2f88165000e059c29988730062189c31c81e71422285c5fa830700d22fdc1f780910966176c46f8bf9005e357c093881d0c2e13ec5af8daf17f6143c24e807f00020c14581808105cd01fe0818dbd00fe105410c80c105d2026404e83f5089a11b444140818592084a034cbf917ea0c1c31d80f7037e09e458d829b0be205940b3853310e600c45fd8069012212cc2ed812717e6029c0c68c07020636f41038a2d07620902034c0f7037e18ec5d5803b006234fc6cc81711c1a0d246dc8e210e523a6c72e81010c4e361433e86df04de1dac79f8a1703ce18e40038a1115922e6c61f8cd917ea041c0c98e71103a2dac5af827916360a7429980690be216ec50a8a051ef2042c0408309021e0b9c107811113c6230c3c085a109a60c545f98b0308ea0fcc60e804915fa0482088c00716d6042c7bc901f0d923cfc5fa80311cba09e436f8e0d0d9e174c1c78bf31e5231747c786cd0f42024c020840f18c62c0c14a8c1d0f2211aa087c88b1362270c3a0410b97ee277c32d4105808222d207bc0f717e5040e2998279058503de0038a11142e18d431c80f70c76001c13c853304ce05940b381b10062189c1f98a11142e0244259895d160a357c5ee8bf881ef2fdc2c28bf881271e84562404197ee3de436488e2807700ec66d802c807700ec53a8bf8807700b401886c717ea2fcc1f98bcb008206fc692861717f62eec4c486d102aa2fcc2488bf517f600ec081853311e900ee01686c717ea2fcc1f98bcb17f601043dd81bf007618242e58225024a0ba404584bb02a2128c1438103008e2a2c31d8429088e03fc52983d5020a0d3407e82e480832fec5fa802d17e60fcc5e5803109221b1c0038bbb1312040c0aa8041150a2d5c30b81b11a49010629988f480772a2c02087c10076281c309854880772fe401680410f5e0a1c07b85e7012600ec08b81bf0462171c30b8da9062a1f0c545885b0c762f9c6c58a0113fe184c46b86a30ada20740fa82ad0e8103de016828715162fd442d863b14a61a8c5f9849107e6011c090808b01ee035a01dc041005a1ebc0df828707de2a2c5fa885b0c76040c52986130d4615b401d800117f6054425982e500fe17ba020c0071312042c545863b10b6001c5dd802d036200c40818a530d3a16bc08286a313120fbc0488bf9012a01045fd8151096629c458281fa82172fdc0b18bf8821306fc3dd8b28820b055c0d74103860e2fd207fc0d70d66033201dc03b050e0244675886481fb0f3c1e3807d019a035c30486b30b15007e00c801f00422b72076ca7503b103a60af816114ed039679f8bf51ef62fdc79487ad199a02347d181df074a24f206ac9890e220e72025c0350096035a067d01f0339023e047895081932fdc5b58ab281872c44064858280f32fcc59082c706b60c9a03bc02d17f603d40298daf097501d65fb84f903fa04241dc40698e321c4c1324061846224aa00acdad18c90036006801513d1017614e885b04c5016613c8b9680a30ee401780691295001e5fc8b0300ea01dc3048bfb034601742fe80d50a5e00b45f9804d07e609dc5fc800704f201440a181470b422b8c57e80cd12222fbc0488b0d1ef221dc31b86d517ea3cfc081405197ea030c0168bf307e614bc02c80c317f201dc2fe805105d6224426980d5005a00c413c8a7516d616dc55a854514f501465f98bf505e60c540c18bf900ee17f40168bf301aa0fcc2978717018609e402c80cf01aa00b45f983f317f2001c061805d00a218dc372809516d6022c53a80b480a3014403b860317f2001c030860f100a2f0403c40cf83322bf4066848b065e0b2453a854a80a3014403b860317f2001c568807915060e32028c07500ee18245fd81a30c06033c5f98061005a14bc38b827717f2085c2d785a700a2183c41a8af10366304a03ccbf3005a124c03a8bfb076601dc30481a30a1203541f981bd0a5e1c5c00380c307b6108419b839100f216bc19d832b092a08b41178d05125101e606789f917f603545f98715046e06ca03bcbf916062fec02e852f005a035413b8bf9018603a403c80c301d2277c4f18bfb17e6033c003805d0a5e00b4026861300ee03541f980610e2e09dc5fc827900220bf407280e10122022c7bc8bef17ea3cfc07e808b13be184c5f9871705b203fc0768625104e204431989110c1e1b045868af3130e300c5bc80b481fb273c08188d70d3a1a8c07689c10b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x9840668c1d004a25ac0388113201208546c38381173622745148a671f2e2884067406b94ea2c0c5da8a150c31016e5fb815f14ea2c0c02d8bb5142a186202dc88117e900de09d813502f100365fa802d17ee2fcc023809107fa0a1c06b8bf7005a2fcc0238137050e01b4003803700d601f41fe8075164200340d8805b1146153c459809f0b92189404c8409015e0f7c08a838505ca074c2d7824c81332fcc1fe8047164204dc14385db01322c4c4e485cb0252245a057c10d005a0a1c5d78bbf091600ac1a8409f97e604dc144802d07fa011c59088b30a9e01ac143873d013e27242ed8098806f2fdc0168bf307fa011c03a8b21001a06c4036805b026e0a1c048826d02d2075429480af0a4200dc5fb809117e60ff416283851332039a01bc09f1392125401b854f169100de04884f90392050417280370489027e48b84f91a79020e5fb809117122a3c5ba861712e901d61798bf2801b016c016800703622fdc036809f00d600345f9804717ee04dc04883fd050e035c1798389027e2c8403a805305d203ec041409f826e0a1c5fb809117e60ff402382f307122c846d8807507be035c02980e30812122c17489c901f2026624a8c3680fb02445f983fd05e62c840c0406d81a22fda02dcbf300b60bcc5fa405b805a04dc5fb805b17e613d4143809107fa011c1c383b901ae06f44c18a9700da05dc4e4406b97e6353c01d405b813e00b45fb8bf307fa011c035805b013201f4162832902ee042a04fc9f9005a2fdc5f983fd008e01ac02d809900fa0a1c04881bb01ae014c32f407d805a2fe45fa80d114ea2fcc02383fd00f2054c143809105d224f416289f9115e046c03e80d681332fcc36a407d805a2fe453a8bf3008e0ff45fa80790e5e0a1c58182e9152a2bb4589893d00fa23a40bb82c90c060b9c5a58213085901f645184c71789016e0a78153005a04dc1438bf701222fcc1fe804709661b54210805b07be096c294852100ea01f4016809117e6011c1fe816901c6014c5fa808301a20ba203ec07d05ca0b1419480b717e9020e0488bf3008e0ff40b48b1301f212545a4406b805a2fdc29b8bb502a6053c64b8bf480b72fcc5fb82c701b63392022c61719e900ee5fc8001808a00040168bc114ea2fcc09b803b0e42352c5818a9511d2283434d856d0c2e2f840d88b4b03fa077442d8d9a808b2fe453a802100460074000802d17f62fd45e087211a962c0c4f888eb11d228346b18bf30d360fcc34b83cf018500ee13c802c800302645f9803b0e4200c45fa8bfb094600b45e08bf914ea2c0c13c81b100b62fdc4bf8a550286143c3e087c3101e269446d8b23000200fc2bb864d121e011416b842905e22ccc2454045805a00ec5fc805b17ee050c4078721160629d45e087c30f822694591809911b625fc5fa8bfb17e600fc2bb894900920c1c01887a500d602941f98082800300b401d8bc10e422fe402d8bf70286203c46d87c314ea1f04022897f14aa2c0c04c800100921d1c3c3855080032fe402d8bf70286203c5e0897f14aa143c5b58bf517f600b401d872117e6040c0d88279160629d41f980310002120412b8475013e18742a2890f024100062d78bf517f600b4183803b00622fcc5e0872117f21e9402d806b17ee050c3e187c11506203c4bf8a550a1e2dac0528533160629d41f985f701060004214849710d6027c097873704bd020e1728439023501ae5818a7517822fdc0a187c30e421f044d28b23101e236c541881716d625fc52a81b104f2128c1768167006e00f4077856d11fe16bc476888b0a8a0b6438385b7121e0abc34c82bf038d016e01682790a662fcc1f9809114a6016c0b3803d01de01ac2fb405b80621c845f98bc117ea2fec016810317f22c0c007805b14a626240c68091036209e429984a3060e12cc6ab82e5010604fc07e8609008618542d782490462260c4958b05101e3732035c0ff07a9003e01682790362176c0538bf517f6063404883b30a66128c1838013001e10ac08981651872121c0b68545091217cc11d840501f601ac34b405b84f214cc02d85b10c19040e6a18bf881332fe453a82e105be0b741718bf300622fd45fd84a3060e00b45e0812317ee26245228103178200b401d872102462fdc0488989160629d417082df05ba0b8c5f983f317f6143c0a287c10f862a0c66781890572216c13c80990dca21dc06086050b420bac1308c1c828b2f045fa802d024600c45fb898917e62fec1f984a3060e09e4582818e82072d5448d8161037e1f0430b8ccf056e0ae449f809117ea216c13c8983192a2c9c081409987e604240a2809882470b8416f82dd05b60b8c4bf81430f821f0c091418f81222fd442d8587148e06c46b8802f003e260c3618ae1191e122c16a83530d4101de13c83ae80a301441db406b80d601da0c4c2df05c208fa08dc11b17e1021e04380070695026604c8bf4830f001c0db417f800e0c7a0bec1370bdd05ee4cd8bf082f32e2433540c397c2030a0bacb8914ad05160a28bf082db06c413a416b8a1229920b4c27901ad05865dd81d082bf0fbc01640ed976e03b20abc02d030d0546003819c829b264c6e24143976a2f720a0c031145904fe0dd870e826700c44e84107820e078a085c031199103460188c24816f00c40bb89f904020b140ad832e809b00b41c28bf70722) (ReplayFast.packedGroup 6 0x103c0ce8a211f463e941e189f517de40240bf40519d362e2c45e8c3d04aa3e5c533840f00a228847d18fa513de27d4461804f0dda012a028c007203e0672027c74906e201da025c0611b0d00d60d88bf5015a043c05f850f04b900be5fa82f317e500ae5fa846717ee0034581800714ea00045308bf50056055c5c4802d0062024438b815f005e18646b1827917f600a41ed814d0a52148454781b117e6185c5a58b750d2e15140ad802100de017c02782431672020c047837102d2019c164831d0f1a1304380402b97ee00345818a750002298401280310e2e057c01680351b0a00ac01783df07b633846b181b113262fec530809104f214a4290802900b607f4495861706e20acc3c2875d0eb201ac353403597ee00045308bf5006a00bc1798bf2806b00b400680070002014401885bb1c1a0d2472e8345029639c40ae84230ae611a45fb8b0314ea29846e08bf51f72024438b815f1ef6338430c8d631b7e06c45fd901f16460f7c1ed814d1f1e00fc13c85290a42012c0008bf7160629d45308bf51b7e057c01683db0a4214a430c814d17f600c40d887171ac60244035805501d6151c01a8168809736644968a4b0dee328c5cc802900b607f449583970b8640247d18c1f011900ae5fa82f317e500a613c804b0a8e00ac014816880d70a64056827914c2016c5ba8a390a1e037430e832c80a301445f9405b97ea172c0c2845880a3003400380311c1a0d2472e8345029615cc2dd8e71005a0574211846914c200047dc8bf701221c5c0af8a7516063dec5fa8dc105e600bc67086191ac62fec58e8b2307be05347c78389070a00fc13c81b100ee25746a681130d2e243c2a28d611496016c41c874c805f14dc2d1400194ea2c0c5da8619141200040288a75001a2c0c5da861911d21c5c54a802f0aca06fc016802504f20bfc5fd8bf31ac62bc45fb8031012228344ae80770b963074495814116ea1d2430b850f0f121d743ac82b3017e305a000c051005e06fc0168007004a000413c8a75001a2c0c5da861905fe2fec5fa8bf30e2e358c5fb809102be00740118021000a01e416a835b04921a5c02485d9183a25041e88b0d00d50146003800d005e2fdc0128a7516062ed430c88e90e2e2a542b281bf005a000413c82ff15e22c8c5fd8bf31ac63654018809102be28345048a01161e014400e80230042092434b803f07a2234c035405180e2060c0a3805114ea2c0c5da861914122834016871704f20bfc5fd8bf517e6358c02183610db624f404a80d7059231fc0158a8319ea07343738b3705b201b2028c5cb125601440a0407180e2000c36d81a1033101c613c80910b9624ac5ba83710a1e1e143ae8759017e182a036c1ed0e1501ae1ea8268805f00b4003827914ea00345818bb50c3223a417f8bfb17e61c5c6b18a9515e22fdc018809102be00bc03683710f0a1d743ac875516562c642a4806b19c606c441287e31696143c5048071003a001405f862e80e309e44c181fd00e2026c26388a30c4221da038cadd008605a2036c02d000e2ed4581871714ea2a540178bf317ee024403b800d0e2e2c0c60e8f7b000e2fd45f986cd1e7e3ca401280011d3638341a480311cba0d146c286e903ee314c3d68ccd005a06d453a8af1203e2ed430c8a950dbe1d243c487610eaa3884595867d00d61d7c5cd88bd145231741e5875b0f4216fc129840f033a19cc7c7879e80a3185c159402f84f229d42a286e719c606c45a5402594ea2c0c01285370c3228540068717000e29d458180250a6e2fdc30c82ff005a2fd409b8e0d069239741a28051029615cc2dd8e7119c200bc325864f12921d846dc887d084611a46e08b230ca22c3c03886e703d200fc2bb83170a8a02447c78fb9203e2fec0af8279036204cc2948521021624ac0fc822f046208e4804845b01c900be00380250a6e2fdc53a800d1606186417f802d17ea04dc02885bb1c1a0d2472e8345029639c42b980911f1e3ee480f815f1ef636140ae842308d23704036854504f206c409985290a42042c017892b03f21464118823920120392036c02d0b7629d4581805b104210b413c826100d9016e706802d1b0a057409b8e5d0e2e2c0c80f8ce11d3609e45c58261173230743a482a70f121d842df885700b501460168bf7000e009429b8a75001a2c0c30c82ff0e2e2fd409b809117f6358c0af871102ae07a454782790362185c5f98b4b0a8a01c4017805116720f3434b40718c9e0ea2035cbb511d205e202dcbbd113a28a40d34025801a1c5c0038a75160638340168f7b17ee016c0188e5d012201ac7dc8389070a3e3c0388bf7001a001c016809102be29d45818025176e2084216862504f20984036402585fe2fdc0358f8f1f7200347068349000e00c472e8345005a1c5c36f8b031ef63a6c48f8dab04f2366414b8321035205c471081010ed62e6466882a7004a193c3258bff1806154c2df8545113a08545338b9b18ba103c0678a29194101c66a586190caa3a6c48f8dab175a2fec80f8bf504f206c40708d9905360a3c038864f0c962ffc1108553129215143c381f9201213ec2e880b880e300941798bf280db06c440883331695009672e8e9b001a38341a48345005a247c6cc8321020236ac14b817103521dac7bd80070e2e2e641538e2119a209e41338fb917ee024436f815f1606)) (q (ReplayFast.packedGroup 6 0xb45fa8f3f036a3e3c3668f291d3600c472e82ff0362143c5fd80bf1b3203c41a2814b18a61eb40149009053a0a5c34e88d70fe616bc01288bd0e62018421f801709f204a46d740278976014c0138c7e80c7294c5fd850f06ba0d7c0d8848b062a187414e88d700c600b45fd8125062a143c0d882790062176c22f8bf7089a270407240639b5e13ec50084d680bb2b741b981fd062a02a430e812510ba0244687844d12da06b45fb84d705b2267c2a6403da012146480f80a2804f00b40b489410092011c58186630aa5005e0168bf9183e042c2a283c3203e2fec8048f8f17ea3de445f8f9719be028c56680a501de1c241728a6f17ca1aea00ac0db001a23ac17f802d007609e45fc8017002a2dac000847f0902099a00ac02d17f22c0c5fd813b02d6020c04a81e5007a0b2405985cd0a8a042c01380430656294c00a4027805a2fec18581b1017e017405d80c7025616bc1728027023901760d880bf0b960ba452982c917f206c430e829d11ae2c0c0168bf9036209e401880e3005a04ec0d8827900620254383823d0b9a07940f082b50a8a0bac5548c8c807b00b45fa81b1127a0cc41978c23017e11bc01e800114a60174016803b0046008412486970b5e18f41e8844080bb017418a861d10ba0a742d789c101ca0d0a02ec02d061606c4174810b00e60b9408c82f1023e16bc032863d00c60a744ad4017805a2fd41858bf917f6005c00e802300420b5434b845501be0364197803d00ba05ac062812b05ca0f3c4674017805a00ec1858bf90362039c0168bf917f60c2c5fa8031036209e40218047007a2c0c2e580dd0a1e027405f8add05d2185c189810b14a6180c2a2870901d6005c16b82f102320ac466b806281d70b942fa831b1379039e197832b05922aac0708a53002a2dac5fb8001058a04e2072c2d90a990176016861717c22dac1da4015805a000c55582c9027600ec01881b104f20254383823d0b9a07940f08545056a0bac646809103f20ec40008d3f08e211d402e801481c7185c5f081fc81c300b45fc8031036209e42e580dd013a2b74174861718d6042a04ec02d0a1e2fec0d8827900620c5409289a90452114c2258225053a027416c860914a62aa42a689c117ed037601681b104f200c45ba808f17ed036e53a8bf881a3021c000407f8002147c03f4013805a004c00b81b9027101fe016800117ee09e403f40cb873e00b2008c02d0022005c187896a818300b469285cb1a561d12050d01f178e034202ac05500590056529817302de030400a86b901950156451817a807700b401d806900a9016e36d86890b96028414c84ba800f001c02d4051800e014201dc00700750036003800c814b001c05240d5800e03b2044c0070111034600382948147001c05140cf800e033a01fc007007d033600387e28187001c62040b9800e1f9a05bc00702b102be0038d7e813f001c6bb409b800e350204ac00719c500e60038038811f001c52a408d800e2222043c0071549020e003891a80fb001c4114079800e2d7a03acbc7116a0f9c043402b917a1eb47c7802b00c101c62cc8757006d01be5fb8f79185e012a01ac03517ed01867c7806080db2fcc5fa82f519e5016670683211cba39c42dd805910fa072a035cbf51e7e017a033c3f110660bda030c255154d017e5f98f2917b500ae72e826f117a041c123802a80ab01545fc405b80023e3c364808c80ab001c000803b1042050a027c04f000e1c845fc8a75046600b4045800116060c4c13c81b1125629ec1c18925101e25dc0b1405180022edc53a8b6b032900be66c802e809f001c5f98137009e00b4143800107e6011c4bb8bf902c606fc5d78545000225dc5fc8163104200b4028800117f225dc0b187c30f822c0c47f4051811603fc372404f805a011c14383f311c1012e3648ca8806f3e3c01440359ef2049a017c8bd030d00ae398825480530a8c16086c91869009673889e4800300045fc400d91d200dc0ba4001805600040168bf7001a001c012803101221c5c0af8a7516062fd401780291712055c01a8279005900d601a85370a52148430c8d6317f6012c205814d151e06c45f9807d0c2e2d2c5ba810f009215140ad80211672020c60e80f700ce0b24036404b850603540f78324806b2e8c4ca885f0c0e34842c58c1d00920252014c02d04f2003401885bb1c1a0d2472e8345029639c40178001005a2fdc0488bf300962fd438b815f14ea2c0c1a4802d1b720c840d889391b32358c2058ba317f600a401a404b90fa108c7bd8bf517e61b3479f8f290f5a333401681b5001a16ec0008fb917ee024438b8b0303623e3c15380511e7e3ca43d68bf3001a00c42dd8e71005e2fd40008e5d0e2e2fdc0af8a75160600b45db856b1ac62fec02a88bd1946012c3b080b11b32102c5d186db0069012e006856b16462c745fb8bf517e63e3c0d88f7b0d9a3cfc79487ad199a00b401880910e2e2c0c027871716063e8c7d289f313d620b4601804b0e95013e44e804f0a8a243c5fa802d1e7e06d47bd8bf30d9a3ca43d68ccd17ee00047c782a71f72299c2078007176e407c5fd81b1005e00ac01280310122057c53a854512562d2c0fc8231085a40240c88bb90d12205c072887512b901560038bb7203e2fd40168f3f036a3dec5f986cd199a00047c782a71f7230f412a8f9714ce) (ReplayFast.packedGroup 6 0x3a6c72e8e210802008c6cc83a703ee314c79480bd0d9a01c41c085bb17f20efc009816715ae02c425b836f177a01bc60f8b4514ce00d480f879700e9007e000801501220e840658399003e260c58182ef08c61b72014c02d001a00ac8048e9b0062397400b8e210802008c6cc83a703ee314c7948bf3017a1b340128071070239c47c785bb0362407c0038aaf005205540b38013016212dc5de8f7900de065c5338f97178e205405580b680530034016802b04f206c474d802317e60fcc4408017201200c472e8e21080236641d381f718a63ca405e86cd004a01c41c080010052007c1d08f7900de299c0678117117d0056016802b002e3a6c0008031201239747108401004636641d381f718a63ca45f980bd0d9a009403883811ef201bc53380cf022e22fa003c02d17f229d401880171c42008c6cc83a71d363974012840103ee314c5f985330a420004014808b0216151400a802d01163ca41d98bf3017a166417983f3036209e48048bf9008e035c07a80f3031602647bc8006802b1c5c5818a7b002a370c03b8748805300b401590091d3600c472e80171c4210040118d99074e07dc6298f2917e602f436680250b323e3c28c8f3f005d008e0168bf305e606c45fc8d3f12c2102c48f80010e5e177c29b8a7516d62fec046816b165202b4581893b0d2d0086006802d111a0e244ab4017805a1e945f9802d17f612bc09682f3000225dc13c81b1052e24e4010804f002e007401182d506b62fe40288a7516d601f46b9824906aa208440b85930445005e0168021007a06c413c8939052e2fec09682f307e600044bb8bf900a229d45818b6b17c601f40478d731042205c4ad82230006010c69380170c1229842a580ff0d4500860168bfb036209e449c89310a4200a41d984af025a0bcc00089770046008416a8bf914ea2dac0468d730b0234442268405086100a601681b11262148414b827912720ecc257812d05e60fcc000897717f229d45818b6b0052023c01c895b030a000c02b8d27002e0d0c530823d05b2134c128403f9e52065a01ec041007a2fe401f404197ee0004006840b14f100fe5fd8bb712ee01f453a8b6b02d604245fd804f081615ac4f88bf30962043a01ecbf917f6128c01e847112ee2edc047850f00fa06fc5fd809b005a2fcc594806d00b500f6006802d166a2fca003c02b1732001a01dc02d036204e2015cfb9001b2ed40064029805600b2006cbf9005229d40068b030c3100ae14b80e90ea100a601680291ef23e3c5fb86c900763a6c0188e5d1a7e36640788345036225fc0068a530f4a1fcc0fb8c5302022fe404380250ed6142c53a8bf31ce200fc80480091c420f246c285bb0dbe0efc0348e0d016228645fa8af50cfa1dc479f88bf14463ca43668b1d18ba00ac7cb8ba70082024c21f846b014100a65fa8bf317f2003453a8045005a00ec4c482f517f6128c01e81b114ea0ff458185f100d200a4240847506fe0d7c120897d05920382022cb030c3100f64c4802d007600c40d8827917f2034458d820b1a7e2e245ba80cd14fe29f446e85650b4e2ada006c989007a00342588ce117f100f60068bf509462fea014c02d04f200c40d885db0be214cc0538b1b02ce36bc20280131aad00360068bf2802f00b417f82c91279003601683f3005a407c5fd900917f223ac0068377150623a40618bf51e7e06d479486cd1f1e0bfc01d80311cba06c474d801706c20d6c1ae85cb01ba143c05f8d9901e20d140a58c530f5a00a402286c9013e2dac108820d041e00f4029829d052e0a3c14d87f3013200947bc806f117e10fc7cb8cdf00ba2b34040886c80bb40245fc80a3183e28d42d0843c80a700b4023835b06c206c430e807b0916014c0458168807b00b45fc8b6b17ea3cfc0da8f8f0d9a3ca401d8e9b0062397407883450296314c3d680290a1e0d741ad836117f6402473881b11c1a2c0c19082b3004a22f43988061087e00f40168bf51e7e06d47c786cd1e5200ec74d80311cba03c41a2814b18a61eb401490091c1a0c8401288bd0e62018421f8bf916d62c0c15986c906b60d842e5835d06be407c5fd8e710b762b6402e802d007606c413c80310bb604a46d78b1a80bb3de445f8f9719be2f1c02e829d052e0dbc0588c1f177a02e462e810480bb143c1ad8361036218744ad848b002a170201ec05d005a1b2480f8bfb20123ca47c780310b7639740d882791d360a5c147829b01622ef462e82711f2e337c01e80a302a2007c4e684fb0081017630e807b0916014c04580151b86034c3a44045805a00c41ae835f036209e45fb800100fe176c6d78b1a802f00b45fc800d150623ac4748bf505fe00c40d882791606005c0168bf916060ddc01f8bf5013e2dac108820d04261c2415982c9127a0cbc61180490e92294c15d822d002a118c5608ac70c8a0f941b6401797ee000404880170ae212e419582c90086172c02281fc804f00b41fe85711339005e016803b036211d42f840158626230a006ca15005a0fcc0168bf5006206c413c801506c20d6c2e58bf901c600b406d800d03622fd400a836100620d6c2e58bf901ba143c5fd860314a604ec4758279012a078402e802d0276036c475809503c22fd401d800d05fe06c400a836106b6172c5fc80dd0a1e2fec05f860314a60d741af830b00c6042c0458545004e))) (q (q (ReplayFast.packedGroup 5 0xec40fc4007904202ba002c00d005a004c5f983f3000a1cf417983e9110200c40d8827917f21c5c00f800d005600b40038bb717f22fcc1f980051102264c03e8015001a00b4003880f10422fcc17983f3000a002438b83db14c22e8c42d827917f240cc81a8519183e019c55e8313021600cc57f8c0e802b004c00a8f7910420bcc80f8b6b1e5202f401885bb1cba005c7108401174636641d381f701aa39c443e84230b32216c36681b104f2402479f87ad006e0e04035804b14ce2f1c01082c9017222d408b88bf00b21b1c01185cb011624ac6874023805a2fe45b58a7517e60bcc1f981b104f205f40238be7016a00cc23b4021801a00ac0168bf917e60bcc1f98005000e2edc80f9009006216ec72e80171c4210045d18d99074e07dc440899301aa39c443e8423002600547bc806b0096299c5e386cd1e5202f42cc8f3f0f5a00dc1c0807d101e1c5c53a886d1606016445e8035116a02e48198519012e1514085401f97ee01fc0488011026600840b685f3090616f448b857100922c0c1cd80271256030200ac00d005a2fcc1f9873d05e60fa44408031036209e40488133014e0e8406582410509004e016802b001a00c472e80171c4210045f983f305e600145d18d99074e07dc44080071e5202f436685bb036209e48048bf9000201440278bb7203e39c428c887d08463cfc6e087ad006e0e040518a670096017c3988f79117a032c1d18ca3022202c2002c007002e216c5f982f303622fe429b853304b20004028804f14ea1cac5b5897712d22fec0b588210c3a0ba4245800505aa2c0c49d8c8f06a6176435081eb0d3a18fc4948a35045a0baa003cbf917f6004c29b85330002407c00389770119004e006802d17f6004c16a85cb05ae0b645f982f307e606c41ed8881157e2abc2248335064a005401681b104f22fe401d8475010a0fb425c892b005d0056000801f0029004e0168bf307e62fe40098b89005200b40098279036214dc134820b0436087c00b8031155e3a6c5f983f305e604f4011860710be397471084011b320e9c0fb8c531f1e00245d280250072128c240844a80730034016802b17e60fcc4408f29017a166480480010d92007c80f8f79011201aa014c0290a6600044bb808e805f0b246874029801a00b45c481b104f22fe444082690892013410f821b00522fe401d88f307da2a1403c4029811a0002012cbf9183e20cc641401f805a00c40d8827901220e840fe4013801a00b400b8e21004636641d38e9b17e60bcc1f980311cba06c413c8bf91ce200940148537110229d400f802d001a00ac13c81b10a6e09a414e801700622abc3978bf32012) (ReplayFast.packedGroup 3 0xc42dd80171c42397420080010a66112404d814b007a36641d38e7110fa108c0588ca31ef22e640258a67178e1b247c7800b08d21dac2858381017222d401f8116802317c4007c02d00020c1c0028bf307e60d8402184750655000e0168713000a216c5fc8bf716d600042998449060e000c31280c9029206645658202801b003401680010a6611241838bf900220eb401d809b001a00b400083070a660eb4008803b0e2600141868c9717f200c4581800f17e500260168001000a2fcc1f98bca800300b401881b104f22fe40008b6b14ea00140018bf307e60bcc021893d12ee2c0c164823d0b9a15142698b950b6e)) (q (ReplayFast.packedGroup 2 0x34000800500360064003800317e60da41f9833e800f00b470680010a6611245fc809b1ce200f46cc8005002e00345fb80310036007445286df003238846c28da300162fbc09880130c6e001a009c02d000214cc13c8307000a007400d85fd0d9e2afc2c5805517e5002e016802b17f200345fb901f2012) (ReplayFast.packedGroup 1 0x5fa802d0006000429b81b104f209940074003976e0006016800103620024008802d007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80840008050000000a00080000000000000100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80840008050000000a00080000000000000100840000008a0000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80840008050000000a00080000000000000100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 159, 173, 175, 204, 206, 215, 230, 235, 243] 0x80840008050000000a00080000000000000100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
