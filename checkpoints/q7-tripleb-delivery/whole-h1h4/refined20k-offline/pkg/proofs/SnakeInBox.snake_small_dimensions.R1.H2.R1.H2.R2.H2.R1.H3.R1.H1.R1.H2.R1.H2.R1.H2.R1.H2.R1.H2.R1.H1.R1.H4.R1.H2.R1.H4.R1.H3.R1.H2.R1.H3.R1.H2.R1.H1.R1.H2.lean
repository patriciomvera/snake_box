import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0x1021f42e83d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb5d64234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xed5d3254)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625449883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x107607262)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc658523e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d88a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x13e25c4781f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf4de2258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1ed)) (.fork (leaf 0x117195) (leaf 0x14167b284))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c718c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x101dfc260)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc6250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c678c7)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4b81f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd8daa248)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10a60d418)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc9d8c240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15222414809)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x114e22442)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc2d7e23c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5d03a)) (.fork (leaf 0x1822844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf8dea25a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe95cb252)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x11be3026e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x124818)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10960b414)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc7d8830e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644a889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe2dbe37a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023846f8a1)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4e01c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12d8aa)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba16c2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10b13d) (leaf 0x122814)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe3fa)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161f5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe7dc8250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1378be)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023e470881)) (.fork (leaf 0x17e2844f81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12589a)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45582d) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1338b6)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1368bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc4581300)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfadee25c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63d479873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x145683286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb836e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c456831) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a432)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x123816)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1422741081d)) (.fork (leaf 0x1111a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeb5cf252)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x11de34270)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb6d66234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee5d5254)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x150870))) (.fork (.fork (leaf 0xea19431825) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc758723e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644b889) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe25bd24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf5de4258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10d18f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xced96242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c7250)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x118e2a26c)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c871) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd9dac248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcad8e240)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c629c51883) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c1380)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x115623444)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc357f2fc)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7506a)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12e82c)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdf5b736c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xd259d338)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1318b2)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e4748d9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea5cd252)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x138840)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd7da8248)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x109e0c416)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x120810)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x148689510))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe35bf37c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114621440)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846c8a1)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e80c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf7de825a)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12681c)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda1ac32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1171a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x129822)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb0d5a2b2)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x20220438841) (leaf 0x126645274))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf3de0258)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3345686d)) (.fork (leaf 0x10e195) (leaf 0x1428d4))) (.fork (.fork (leaf 0x102145) (leaf 0xdbdb024a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea39452865)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x130830)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762744d893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da394668c5)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11762726c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11f80e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfb5ef3dc)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63cc71873)) (.fork (leaf 0x111197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b9370)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c728a9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd45a1246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x106605262)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x101153) (leaf 0x12a8a4)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x11ee36270)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xeddd4254)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x1328b4)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x19626c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc6d8623e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744c821) (leaf 0x160eba572))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12789e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x10e1b1) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13583a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbf57723a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf55e3258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1181ed)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x101147) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10d613424)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c718a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd260)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc638a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c668cb)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11862926c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2844f88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1101e9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10ae0e264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xca58d240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19222424809)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe45c124e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11562326a)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc357f23c)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b724c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe9dcc252)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x11c63126e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x124898)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x109e0c264)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc8589310)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe35bf24e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023846e8d9)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc157b2f4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf75e725a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1181f5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc838e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbd5732e4)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c470881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c8a8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x142854))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdb5af24a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20230440841)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10c611266)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1005f93f0)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe5dc4250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc4d82302)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x110197) (leaf 0x145683504))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe05b924c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x123896)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04406)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x12a824)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x11e635270)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3785f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13a2644a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd65a5348)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10960b264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc758730c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe2dbe24e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x116a2b)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc05792f0)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x154878))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c71867)) (.fork (leaf 0x11218f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10213d) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x102dfe260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1f5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13783e)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c861) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f470881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12581a)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x133836)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c62ac51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf825e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13683c)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc3d802fe)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12e8ac)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdfdb824c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeadce252)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1388c0)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2844f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d264)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120890)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1322240c809)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe3dc024e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e88c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf85e925a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12689c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1348b8)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619431843) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1298a2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb155b2b4)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11d80a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x20238460881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf45e1258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x115195) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10c145) (leaf 0xdbdb035e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1308b0)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11762744c)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e639c71863)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11f88e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e899) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c72869)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd4da2246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x106e06262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xecdd2254)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb5563234)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x11f637270)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2421145578236047421045558ede1dcc20f455392661e941e987a68aa314f42a7c2ef05d6107229ec2b5090114ee6e48dd888f711ec607452988f63032290c47b1815146623d8c088a2b11ec603443988722c92288c439164513b621c8b2089d710e458f44e788722c72220c441162d138e2208b1489a7110458944d188822c42267c441161d119e2338af8899b119c57b44cb88ce2bd2264c46715e5131e2338af0898b002c57444c388e62a4a260c473152112fe2398a8e897b11cc54644bb888629c2235c46b14c112e62358a5e88db11b4529447588da294221fca4308ea10fc51a44a188ea28c224dc9230ad51266491849a88c7249c23142a1924a0a82241c6c710d112061a3833488ff14ec29e894288f7300c0008c0488f31da43b5894286a71f941a9833888df06b4496446994d229ac042c499010a24ca233caed08522bba220cb0b161a15d221ecafb12fe2bf221dcb27165205ee0bd892c88732c642168b1a886f138c061893082072b6456b8aad12f103e607c8ac28017002c5698ac303ca002c238847315a6040c5418a93154a002c239844315a6040c56a8abb157a2ab45508a9108f22a020f2ca9712ea2a62081cac314f225a453d400b88f6040c2398a9508e22a1c2378a7708d6299c0f28439087610f422084370016375c6ea89f68017002c5024437886e284a220c467143910f62208a2a887710f451d44398872292a0f2c46914b1040e2398471088611ac2368aa915562a5c54c8a9315062a1453c8a7314c2294c081843f087628cc51a8a2f1446079451041039486040c51e447b88e611c42218abf15822ab423b8aa515262a1423cca7114d2258c5354477955a2a5c4b88a9888eb11d450f8425144111d621d8a2288e72a242158a8a88e3110c2378a74888711c42398443087e10ec5228a47147e28cc51a8a2f1446078c510447388da2952238c46b14c511be237846d08d2295a237c46b14c911b65268003149d11ae52d842714b911a621c8443149110e621e8439147110f6220843d1451110623384411435119e23384691baa374c4fa44698016280a233c4371421110e21c843f146d10e621e8439144d10f6220843d1431110622084431ba637444f9444380162802220c437141d10fe21c843b144910e621e8439142d10f621e843f1ba2373c4f8443f801627fa21ec437141910ee21c8a15087610f46e68dcb13d910f600589fa887710dc5044439887210ec6e78dcd13dd10ee00589fc8873282c21bc925140d002e49089f8801300244db800a886b00244da800a886700244d9800a886300244d8800a885f00244d5800a800f00244cd800a800b00144a98006885b00144a88006885700144a78006800700144a68006800300044a58002885300044a48002884f00044a38002884b00044a280028847249c491893e88432494490893c883f248c493893a883b248449289388837002c48f80088833002c48e8008882f002c48a8008882b243c0054413921a002a208c9090015103e47a800a881b23c4005440b91de002a203c8b100151016457800a880322ac00543f7905a002a1fac82900150fb636e800687d71b6c00343d78db2001a1eac6d7000d0f4e36a800687a31b4c00343cf8da2001a1e5c6cf000d0ede3668006871b1a8c001437b8d2e002a1bcc69300150db6348800a86cf163400343598b16001a19fc589000d0cbe2c38006860b161400342f98b06001a17bc581000d0bd62bf800685e715f400342ed8af6001a16ec55300050b6e2a7800285b3134400342af899e001a156c4cd000d0aae26580068553132400342a7898e001a152c4c5000d0a2e2618006851313040034287897e001a142c47f00050a0623d800684f311e4003425588ee001a11ac475000d088e2388006844311bc003421588da001a109c46b000d0846220800283db10fc00141eb887a000a0f4c43b0005079621c800283c710dc00141e1800e10d400241dd800e10cc00241d7800e10c400241d5800e10bc00241c7800e10b400241a1800e10ac0024185800610a4000415d8006109c000415b8006109400041598006108c00041578006107c00041558012107400541538012106c005415180121064005414f8012105c005414d8012105400541358012104c00541338012104400541318012103c00541278012103400541198012102c005410588020022080c3ed001103fe1f5800881fb0d9c00440fb855e001207bc2ad000903c6154800481df0a9c00240ed854a0012075c28b000103a6144800081cf0a1c00040e3850a0002069c2810011032e0ae8004816f056400240b582ae001204ec1550009026e0a98004813305440024097829e001204ac1350001024e0998000812304c4000408f81360012046c0990009020e04b800480fb0254002406f81260012036c091000901ae047800480d301bc000406780da0002032c06b0001018e034800080c3019c000405f80ca000202ec0630001016e0308004809b017c002404980ba001201fc05b000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xab62b8860082970454495840d02961bf438182ed0b121a4449682ad0d120a1420f85910d1b24c4137877e8d131e2c40f86d08067009c0128049096a042c08a802b005e00cc018892b006a000c014868d0dea19c433d89310482090c2f186890e891fd62b986988e8b009c0128049096a042c08a80030056109425987448deb162434886f50f1612cc40f87ba8d1b1624206868d0d211bae35784228d1b1bd43c586eb138e0a1c34687be8dd7207c375476d8f7e271c3dc410b821624da346c76d08450ab634688a910310aa615682a909fd170e1208930821700c44958029005624b4085889d0fee24d41d583c90b8615c424145c3925a00c4495810b126a00ac014889d07560f243fb8003084a170a256c69d1046271430244a7894e12b421185790d7a1d4c2c6c8690dc216323d9c39d1281170e3638483104221cc2b987f50dfd042e3d9804d006200a40248027004a00d425a892d000610942e1893102161a2a411c5710c120d9c34c46f7925a06dc4c285808d3321b44f08870821724c449586990cf6042c1214699896624b434c82ed060a180c30282750bc608fa34cc8230d310c16182892a8d3312cc49586f70d121a64414869705b70b7416d4829879e1eec3da84230d820b6434e86068d1709cc08b45c38f66176c0268029004a170c34084b30c0215d408581b68b871ecc2ed8031125619c449684b50066012401a8003005600940138425022e09f41398799126a0d94414882d07860f242e1868b0d8e1bd4418468b805e24b40248025096a009c08b827d0bb600c4495867104e61e641b28935006600d400180290056109434583c310311a2e36385c309fe1a2c418c8070f7d20b6014802b103120ae2b98482905324ac17683050c1120762c8881b8ac21562403c4830ae61a5a2e1c6c70df2170c3c488070f7d206640c89348fcb143428e85028ecf1d9c3f24819935a0eaa40bc7d3128520366c284311b0d201e3f988728ff723fc489440d8ce219ec2068931132e09023fbc36912691fd634b87bf0fe70a9432547b380520094026814b125a09dc3d947e99aa2354c445888d08451f96299882e8dd3225444d86e8829724b40a581b3078624d23dec277022d1ece0db85830aea120a3d5c4230d5e1eaa3d8c96702211e9e412894310361df649b83330f1a24cc3be88cd0f27230c4ec88c88f1b0cdc4d483328f07325c65647458f261e32380cd0d085e343a36bcda30e8912d625a89368d1b1b0c43744b5926a12d40268031005201240138025084a000c01581090d1a24ac40f8782896b10940018027004a00ac014804d009200c4084868d096a1b5c49a44b5896a009c0158109084a000c01280490062207c34646d7925a09d436b44b5926a10940018027004a00ac014804d009200c4084868d125624b425a878d0dae09bc38046e98eee14cc298873d0dd11a36496892b022212dc4b3827304fa24c42ed86710d1a1e9c481865f0b221ebe2ed87ad8d2e22fa3d3c5db0f251a36496892b04e624c4338827d12ce176c25b87a71206197c2c886970d191e9e496827d12ce12dc3c6479992621384480865c8f27180440a89df0c0e0ccc19b82f50f1226a43dc855d12651e36346878b8f021e2419946a18d4236b23a2c6a11b551ba639887448d0f1ba449942758d0e09d4498478387f21c021f5c3d507d61c3a3bfc9310486265411f47778ce21364281476d876e0f2c387476b8ae221a23b4c7390e4e1c4a3a2c67109b21cf428182a70a6214cc21189430d7a2214439473d91fe1a1448947319286221c438471b8d7a21a2381c92b0b4e0be42d246fd8dfa24aa37ac2ab0de90c1619f83050b451bd637a842285db0bb449546998d32177c3004701896a1b5c498867109b21a1c35885910dff1a5c36844d589aa121237ec359065e168a37cc80b0ff20cd2084c109009a00a401286f7926a1b5a37ac6dd07ae1c3a375c7bb079e0aac21146e9861a267c18746dd8556194236dc92d078e16021cacd51072a354a36ccd9907ce366a36bc92d0dab06dc2c083c90aea1b4e1e184828da31b1c3da46cf8e22278c38746cd8fae250a350cda7086636a2346c68d0f760f3c35046998d2e1a62176c2ed05e6168a365c3f912691ace2f385e5083d1a5e3c386968d63196c4ec86608d471d6444a87128d431a74300860705ea1a7e16c84228d3b17842ef841e8d3318043da85e10bbe1b0420f46938ce2136428042db85b616922e0c5890d2619c42e046978f0a107a0dbc1b712591a563ab875912851a4e4988243022219ec348c501139213fa150c6cb05411a3636087b48b13202c3fc8336881b24c433d858887ef24dc3db83f712861034463468b855e15e421183d30e1d19461e984228c970fb421145c38d8e170a318c74b13c61d22313c2431261154e2a98932847f08fc49845e98bb624da1f7c43307dd173e2ed86008493092449845c3900a202c4998577066917062e08111066e136440585008b831fe427085008b53108c2bc86bb0ea1166e496814b078611ba1e7c7b5079e1eea2cbc4290ba6157c2ac458d8ae6107a2c5c5b10b6e15722c4c1cf0491161e36287b48b0b1dc43da4583915216060d8892c8aff189c2bc457d8e9a27843a8457b91b6237c18445798eb61d54211457785e21ed22b5c4550eb61c522aec7c50ab9154e2a987a70abb) (ReplayFast.packedGroup 6 0x197449846598cb224c23d4c7a9126511f6001847c915f10bc4174307860e24ca185c30b12650c36186893286230c44499430f861e24ca2c7c42d0b1d00b6212802c836706cc496415f885a057a1e6c431079906be0d7892c832f065c49548ad833a24aa0cfc19f12550eae1d589348ab310a42ac4283800e0a0a2d1c5a3125516ae2d5892a8b4b169449548ab886a242a44ec8c3126d22464638936910322fc49b465f8cbe24c2424c8c9126d198646289368cb709144984247848e24c2265c427090912fe330893088db196c498445b8cae24c2204c0090811010e021845b125502a626580a915c2040c56b8ad915c614d45618ac7156611b40f2ca97086e2a62054c849097e2b0c0f28849015211b455a8a9b097a20d423484b908ea21042508a2d12ae28ba0f2caad1566079423640a9952e02a454c487f839e09c6138824a90df33142538cc6805324c433880288333066449542bd857a0b0c20e4867926e218e2ed87a690c302fc05d841c8b0b1b1c2c2485f925a05d40a3846e8eef115c3bb485d925a05140dd81b690b309dc028810c90ab0dc420e48419082290225fc4bf159504260848d9e90a304246ce4849897e2b32234c46914d920d641a8a7c908b03140ed81ac83fb07e44c081fc835b109c17781ac8c2b2eb430a8bae908733143e58cc68ffb2eb430d8bae8ebb153c1a5833a89e3001421044c597d209f45f344bb97762eb45d7899888ef31cc3ae8c7488e70ccc4b7833c88e319ac32c4467852e0c22222c5790ffa108a0dac1b51259110e46a88cf1285110619c89a1066510f63e387c3128510ee259860084fb09f44964439863a1f2c49940f9884a1112074c09501d2107207ac5710c1e1812005c43d108610e4220846b1612119c25d843b0016110c238847315d22b5c5758a9708ee03d454c8ad914d613c207aca71150a03e454b8ad701ea29e207cca9315022a445538abb01f22b3a21dc43b154213140818ab68977131408184bb15762b440058aea908705c4599443d968e2d144218b35087a2cda421c46b160a138c28884cd82e22cc2235c4cd108612fc568846b09762af2421cae7097e2b2c5618ae515b225ec56b44bf88d62ae455b847708db10fc54e446b887e10ec551443f897e210c422846b08da210421f484588d229ba421c83514fd210651e8059147d20fe5fa800717ed20f66178005186120ee61e86e7187d20e667f83651a0116566b883b51ae504260848936898736e421a8dba898337040048dc2897710ec55384c3106a11c4541443b898210ec23484ba887720d45404171964e05c4593843b12621654594417192562ca40b889348d9330843648c22906f24b40df804b0b0108c65d68231175d20d653c84b714f520ce56b8ad90a92150c211483198da3204641872198e631d463389a718bd06c6394872110e506b603c8070813324b40d68099036120b62158420905311442d647fd8d5e1c623afc8030ffa250a317c75f0c5d208e24885f28fab35441cb8d528c5f1d8c21146298c5618a434a462b8c5618bc2bc47a7926e22fc4f388c68b4f169c495417b82f6165449847a58a5e108a3ccc1d103a610723bec8d711911d1606083f9066d1cc649581650e3724ac09d81bb033d1bd60e9807080b3016449640af815602bc20e46e98f4a24ca36cc7bf0fe61ed2356c21b08411a362a2854712851a2643e887910ee21ec211853f0a82250a310cd5110fe354a0fdc1f712be07ea1dac3b51269178e08b8423000a155a2e0c93306420f6414c83068b1b152c2a68942896b123428042418b7616dc4a140318b7216fc4a14029926216442f28658804f24dc49a8027005200c449583f9126219c412041099b32366c36c88dd126501262bc84230d4e1c5a013c027004a012408484b502290426014893507f200c44958109126219c426c80291206042e49886810bb61972084c425004e00940248031125600a4084892d021512b63388658894f1f6c3ea8422881b1ab41e4c3e506110c164968583079209d64c181b28483136448186810bb61b2c32e421f8c42250a0a5c881110a250a085c1170d1609f449886710bb6240c32f80358b221eb2014c029126d00ce2bc8712805f2d8c5bc402b975a087c5d74029804e009402484b502160454018892b009a00d40178003005200ac2128033113a1fdc49a83ab1152052c120857110d221c43618367095909060158029006224ac01987f7084a009c0128003096a042c0248115125a24d444e83ab078e22a41208275050e0a1425384230af226fc35e858d0e9d09d6012802b0216009c02484b50d120452120c425004e00940158029000600bc01a804d006212d40858049022a00cc0a5892d1256170413a85890d2624c4348867b0482178c3a2414b925a24ac2c4814b060a143c34443058b1224b40a5852d112a226c3fb8935113a0eac45483c50a6214cc182892d0d7a1c6c4398575110a06dc4a1826f104a1cf4498430588461034182826f12621e9c49885890d2224d444e83ab078a1fdc454889b112a1ba439e82f7128621cc3be86c30d661e62182c1b70aea1cc4412873d0efd052e3bb868c8067013401880290092009c012802f006a12d4212802b021600cc0a58115096624b4495882305da0c1437a860304ea1bda411c6710cf624c4121c27304851bd62b886fd0d31))) (q (q (ReplayFast.packedGroup 6 0x3274652499f98220a64609499d98221adc609499b89561eec16c8606932f1efc15287b48c5b2eb43168bae932b156c2ac497b8c1a25ea4c5c423088a1abc4c3c9bd0e2d25fe25b897e930b183c49d498388c215f24c0c559083d25fe139810c92f7184c4a14979997a334a4baccd319cd08fe0bc823e80ab015448949718d761efc1eb875292d325a42ae87ba92df15e421186bb0ea525a6255894a92cf0d2c19a456b913215aa4b1cd3512bf35246ad447386c211ca4aec4390841256645a88390d42214426686d70a21255e308842292a70ce44d1833492a32e2c5d0494f8e26276c38a448f891e132a4a6c6110956181a4a5c55d08461aec3df427988a61c4c11a82791293270428347ab8916132a2a9c36705ee182224ac9330aa6157424a87aa928f114c2978506928b157421186af0f5124fe4028457092e19e4280423584f208d4281420384060824237493d815a02c420e493b8ae21822420c8a9075518762bc861d108124e622d89d10cb924be22580f8925305a420e440d881a24ca493c26f049524962c98591083d248e22680f88efb16443be491f884615e435e8752923b1aac352491b82f20594495866b02f612fa48cc87b10fa108a48bc17902ca24ac0bd84ac84eb24b413a8580922b0ad405888b090ab0dbc42a4913806e02c40b1802c922304f40cf49078cfe199432e490592560efc0a081971312066245ec1bb037e1082233c08106110f9e49983e71266153c1a3846691670974127810a916300e40be802c91270b14163841c90831a5430b8578907f1b0435244c5898a32ea41ecca1197520ee6508cb4906b31e464744b98972318a417cc4f18c5209e6278c688a2b145441d481d97662f1a40dcbb3179920362738b9c8ff72e1c5ce47e3970e2e8a267c4cf16f105c60b88b548fc32cec5aa46c982e22d3a268cb3b169d131626288b31945131626288b119211316262883f18f5131625c883d18c912e636484b909a2131460c46c98d92314225cc767097221045ef47678d1e20d45e4468f8b2a20bc5da459589ce206c5cf44e789ce20345c444e7899e1fec5bd44cf88e2139c5b2447182e2133c5a84171898e05c459e41e782f224c40b2817f08e224aa055c801085e1d9a038c427015601dc0f3807089ab1e1c24584270baa12bc26a456d8852179440e453b8d1e15b224fc827093d1276483889287ff241c3f0427f920a1272134c27f04d10a761ff829c84cf0ffc133443f887e22f223ac43f158e11d43f18ade898f10fc263853b159104262ca81089173165445c48b5916a22e2487cd4f1ac124366a68d609217353c6af49099a9a357a481cd271a7523f66938d3891f333ac29048f79986336247accc119b123ce6618cd691e3330466b48ef992e32ba476cc99195923ae6378c8491c731c464248e198de321a46fcc71190d23762768c5a88f72f4c23d48c997aa11ea463cbab177d23165d48bbe91872eac5e048c197022e4a005c00b16e122fe0058b6e917b2b1c263443f917a10fc54f48bd95362ad2260cdb1098114466d784c089c736c46da44cd9b5e36d2054c0a916b112860548b56801702a40058b5a88d7128459f40a9917a133428884e3015211ac58348bd89422d0a45dc4a1168113066d984c08d43369435041099b2e042245ccd95021121466c888508b2b35bc2ca48b59ada1652294cd6b0a5120e66b485288a4333f4290451999f61462380ccf90e0220e468347018e023452459cc8d116331dc41fcc61107b1b2462644ed983e13b2275cc1d09d5134e60d84d29077305c26846c9898a20ec41e8c150d92309241ec83d186520ee41d8c4088f72f9423d44c997c6132225ecbe1097914565ee84b8898b210428a883f17b613145f5483f907e2fe2420cbc5106b2ec4417cb9b10372e14406cb770ff72d84273cb4d099f05c459c44c795ba11d20b8c7e302e2139c2678aff15b6131a0b8c17116551f8e562853b95362ac2234ca2f08d1130e5168468898314ec26084c31b7d13062608dc68a7714ec3f184c31b791f8e2608dc48b2b1f8c6c185951af11f8e4068d8c8a5314a46c085951aed14a64068d8a8a43148441c8d0a8a431c0468c45198a3220e468445198e02345a276c4ed0a321b246164519907a30ea276c83b189113ae27584ed0d9230aa276c83d187113ae41d8c4689a7134c27586c9185113ae41e8c3689a720ec62244d189a2134c3648c2689a720f461a44d19076310a23dc47b09a213145f944d1907e3002264c529099213145f844c9907e2ffa25ec521097a13145f744bd907e2ff225cc519097213145f644b9907e2fea250c4a109da02a458184d2894305c4597447588ea13ac26884c9160111d60b88b2c88d312f441a8469097211d425088408fbb35ec4548d7c8deb158c2e985588bc712cc25b84ab0bc51226213808b0de91216213848909090d961b287e30671028621380a1011601c2227c44f0dca1c5a3bec42910351a363be89368d1321dc43c868d0d111ec621787dd105d002600487fa896b137425a473d86d2120a02dc0090e7900fe02d803f022d091628189c30a11067649885c3131609120cdc92b033625f40ce42db85b624aa36fc7b102291ac63588930813f10ac04f469b800e1a6a2d6c5ad12550c2618489328d4b00043524433886623e221ac0050dbd100e21a84028cbb) (ReplayFast.packedGroup 6 0x2e944cc8b96854f140c153850091fb10dc32c45218a42240a269c52111f912f625e84d2894312845b540a981522db2481ca1d120513b650e8d3689d713ac4ce84ed18b929562758c588cf713ac62b451999d21462247c0c514a9097612e892b0cf5056e0ad848e94530fe412880b302f2249a1f3c8db07cd119e49983e508cd285e1398a289223244449549ff84b227fa4f8c0a313e126ae37089aa829305d40a44907942e24da206c6a9081922c64838930907f1e1441f42b9857222c2472c3e911c929460288a5094630e845184a13942624b249cc939126117362e6855f14d316442ac4499810a12622dcc5b916bd1f8634787e094cf02240894a6590422054060833886ef236c330437586ea0ddc20e40c7818e0cd2531c4530e2d298646b893694bf07cc52ec1411255296e49b8771142d2966673851894af1dc43dd4a55818e1072529c771126d1a2e05980f28ac7158c2ac40bd80a21a2a05cc0b9017a10724adc11312b6045245dc8bb11f92946051816313dd293652688431265287e6678701943e338c38041cd96ba07345af49b98a0a26e42834a4f8bb2175c20f49a38042007c00c86ad134529366628323198d292e56c812915ad023603e808c88db11b44eb865892eb32f44ba8518934f31cc4d38c74811b02340fb47ab926219f4334865c818724c40b980c30fc917261a3893288b724c422d89cb0cbd15562e484b10f55123e2aa848e949324ac22b867b0b4914e66628539198d291e5cb8615148b2e845db4a039256115c5014963943a258a0d1c03d037e068a4d1c55713451ab610c86ac948724c4059819c8bc312c42f0860094832eb45d787fd0c4a250a4edc3af13b512ee5de84bb172e2e82224c44901f128fe4e2862308451ece6a88d530faa1eca34fc2f50c0e1a7c3dc4a31873e10844458a30947b339c6a485191467287469a4169925605a4519496b878e11ba087c10d12d6043a51dc4b70f692586499831112c20c2a256c931124a12b251ac15902ae28d44984a398d02180251bc66d092e1402519c92b077628ca51ac66b124a1962519c041033104e609c81f49463000c21146c58d8a1a92517c92d0366256c0da4a2d826e28ae12c81f484c309840fa4a29926209f42ed8938944f249432f4a2580fe0c32036c11100da04324fdc47718f91e9629687a48af70a5c2bd40b783ea02dc0fc411f823e04844a049cf811a01f40f9416b807605ac0cc49598a9e259a491c4e90b2611844914809900220244a147dd853227dc35244c38fba273a235c4c3169624b44958b37136e11ac5a98b6691f31f744ac48bb93f623e2380c9fb0e011a3e26188ba8a2b267428a44d3933a134a234c4c308d21a3c5e644eb933a13aa46ec99d11b9128626184a09447130c235417188d2130c0b840a9898602a225cc4690986267425c480d898611a44064595898611a42ca46c988d2130c3644767898611a43b34a2188d2130c3478bc6899f130c23484ce88e3130c2348470898f130c23484c68207130c234810289cf130c23484e71745230600588c0898b130c4ce8469098922d63ee88b482131f7408448b98fba22e2294c7dd0a5120e63ee88389207346c48148fd9a3623f228cc9fb0a3114864fd8ced0a41287e68d8d22943b346c6924a1b89ba137c20f46b7901222aa14cc6b7053224ca026c199009a067a0b9c17302ee107250cc931126a0fe42e180c5018e21524bbc931048e25dc12449ab8d8626aa3bdc7790ef6107a0a4c3c3029211ba50bc8d7113928560538112942706bc4c681b6920b24ac0208259120928465d6822f175d0ace15982b70839283e499808107ca0c1a506c9371417176c4404a0989561ee20cec93104a2067229acad90a6a2b5a503c9190d3127461fc853c8caf24c42ed893102161a044e88656940b24c40bc826f048d280e33c85a4940311a42618b4b099d1bbe37787f1902a1fc24ffc14100820efc0d145b996ba26dc2dc892a93fb1f746a589c9121e22e441c89f98d42214436b89f893ef1b84372841e917f208440a878c8017130c45f89fd1692267c4fb800a93fb1284005499f936e2cd2261cafb02862bf2234c46908b2130a4cec99d133e24ca4fdccf119de202a4fccdb7098127de23580a8928b25144994037925600dc1d989f5828206624f9c0b312cd24460dd89108d731a9c35c86a487a30f4443849f180a627ba1dbc3d3076e1efa1e5c3d707961efa4f7c0370059251e2978453128e27064e085028a6714c42998942808f009c023802c93db1c5c38c8459076a06624f5c6c710e9252649881790fcb09cc3bf450d8a1a14744a487e493d300ec016453981f60c8c21043d187a221a229bc5390a6e250a4c5c5791315261e4c3871893c312cc30549db875a250211fc93104de08fa4b8c7b512e21efc152842293a712cc3da49cf9a96243c4ac89c99ab635741ca8d3d1a89072e5ae81cb16bd271e2ba8608938b2eb430f8bae88eb2d2c26843df87be100a21fcca51972333a081c43f020611d24e1cc5318cd26fe5ae85b516bd26de5ae81c316bd26d6257841e93671f2425487ba924334c46a2429b92661adc490829a9363133428849af97062e2a311cbad0c462eba17ac60705ea18024d5c6a90d490aee16082bb083926a60ec81db0839268e044809e8e9b1d344ef874e86cf0bd41b3886a9343)) (q (ReplayFast.packedGroup 6 0x2eda599c34f05a12cc65618102965f2b640958ad68deb15cc37a412f8d5e1d5438b412d95ae04b4097481d903a1452416cd511aa61fa41d0839f105921ee43d86bd10e52bf613b810c887f10fc38045dd9a9217744878d311a52188457e4b2d89da3522595c7b304da01b2231c05908c52076587881c965322345184b1b966e24ac4968b4b136e2c6a4fdc9fb15bd2c9e63384a2964b26a41254b23958e00ac5db4ac19256010456041e983d2107a590cbcf15452c7e2e2866d0cb9293e527868108b52c765b38ada894731f456f44858946121258bcbb7162d0b8e1718216963713440174043808601043884b19994a32e215cc80505712c5e6338bcb097a314a58ac7e51aa52c4652c8af9999e2c424beca5915f107e60fb897d03f12c4e0178b8c96231c042614b0f805e1fea586c571111a1a62585cc5518cd2c2665c8b0798fa2b7c6524b0595ca001451f4ac7971a2b1a581c005106505ae0b5892a807700ec0cc4ac7972e291c5d08ac6960332e450f4aff979612f257ecd5b107227e2097c12f12811d9e3b3851495f7134c28c8af9921228cc4afc95f11f11f961cf83a10841111649880c10fc90ae62bc84448147014405182b88c57139420f846101f115fe315857e95ef0d442014af5905e20d2579c6a90d89033e6588843019d2bc6228852f04892bbe1a5893e9367207c4d946bf8d7e1db2576c5650b5928263e48a088bb317645734aeb97862ad21a1c35d06860cda574c2d90af12b9e2588a748a53097412784be819f23c429488bb1211033606780cc940b24c40e78a04819b03340cc452998be31544188c6715aa27ec654852895cb2eb41158bae95c7246443986990d7a15c42114529997a2b7c6698ca50a512b862b88698888b253c2298444951310ac2114a019372141c22c8198808b009c02249fd88a6085427f49b1910622244a148ed88c224ba428c6c7103e12cc4f24529997229646678a330e0235246988d5b1a8a22e46ab86a10a5226c436bc8510dad1dd63ba8da111d9130e6d084c28b8736842e1447b8eea368423d45dd9b4227f20f2c5dd03ca280247ccda111f120d63ba883488d307942ee846891df1dd447747838eea1e0a0b8c1e502e112e60f285dd097120360f285dd101916560f285dd0b291b260f286c88ecf07942ee8766944307942ee8a20899f07942ee84ce88e30794238410383ca040a017c5dd005d139e2ee81e509cd23062ee88c0801717740058b81172913163ba85dd03ca2a2426246a19b421a8236bcda10dad2b7e3ba8c9295bb17745bf4adb8bba2df256ac77519292b4e12b81bd033d2b4640284590a012b3e2bc874c8c531b1c439457f8c5215fc34a4045808a00b24b9c33512e60cf2566c03b153d2b2e430833293f3368445c89f8959300ac5cb4ac797722e0c3fd4ac591ae02044994227844e250240dc81b09792b061df81988f8b05043e249a7934e317a3bacc89158232243ba8c8a958324cc1788c8a957f2e9c25d4abd8a0a26ec2844abb886e08be1b0878c845708bc11584208bbb2dcc5ba81df83be24c42ee4ab981660d3c19a4aa7900a2a9a55bca331a9124a60b78928956b207428a4ab38676269419c423f92620fe411f4ab186c2029c19b4aaf86c2029c19d45c98f121e043b885c90675131e26381e4955719ec6354aa98696029c19c4535828229f2263c4c7020614d45614aa788961c5a552c3bb075529c61ad8345066d26661a189988c2f12f45db8bca8b1f185c2c749d58aea21aa4bbc9d5110113260e7897681070c240418310897b2a2425e447b9512230c5d3847b177623745e788eb09921e0c33d88f118d622ec6408909192a29c447c451595121452551ca890991232654488c895432a2423d44b9951212e24eac9d51091130e69e84ed1a92130c4878d3111f234a43108d5a953f02fc028802c841b083c106846e953b093c4934a9b900a115c2804a99926e2a5e46d8a958ee22272549c2bf12c70f1c40c48ed98a631b441888df192a23b465488f1197a22ec669890914b2258c47c49af926e24043c0888092db2eec25d8615135d1f161f281f4847f24c4502896d047d16f65ae85bd16bd1aee35d87c50f7d1d96639876518e926f66a88d53111a2a122d5c5ad137a16aa4a2c1d503ba25124d9c9b31295199e333867312852a46002842280f701ec07949a380f6268a10bc21d042e25022eac5751301174e2e985d5083d15662b98558951f24dc3c48880951b0fa44484a8b8a7e15143f44a8997b209745eb40a981522a1e5a58b52950b35445188d529507137c497487f849e03040b6887e95030fa446b830c81a707d406981f694ff0a541c74a7d810209640fa8a7b932607ca53cc27d0efe1a024f8c16f13e113a6496816508dd139627284e9083d29de0e081bd128129d624684ca93cb1ed44f287b68fdb1fb4373833494e70fe40bc824a94e332a4537cd5b14db32f46a48cd314b228ca4abc5cb130a255c3044927839e249a535c4d90cc5161e3c28586943b1e2429e45c399b60cdc3c683431266326c3d9883d1212335452c8a331a92356c45c86a113621b5c42885291aae351469887011086333a057c93104a202bc2e146cd8f9e1b324cec55d08461afc3df4999869a25024b2c931120703044a448c7975a08ac5d7430f92660c3c4b283109187231c4618bad175e) (ReplayFast.packedGroup 6 0xb7e18d8312854309f4116429d828a275a146c6810bb60a82134c795086906963c188f0821f059445e81b881cf19cc07340fd927a0cd206cc9bf0b7a108a069c67d087902de13b885e80c70c0407580b7155a131c34780a9001619c449b87891ac6240466d89d911fe23ec6c782bf025a034c1e38cb11086296c694829d113a2a64549836906e226b41f488cd170605f40bc8165019634f42a78b8f17862cd4033806300d2326c461847517162e9c25d8b2109d60a34561805706c21b1c08a8337021a03f413b826d04f606945ae8b4b09a200bc5638aff14aa036444a858d15b2232462a883118da2b7446f8cbd0f0623dc66988bb14b228cc2618d490e02243c66788f91972356c65287b3104e0d3462540d99412115c38185a504d2050c3df838f011a28c439f40b7926e0c043c48d631202336c4ec82bf025a0f1c075885100ae0d840538ab10f1a29c41a783511936312c1b48d3d152626b40bc8165019632c45e18b3500c601a402f810f022a2a6444e827704da09ec0d2811b023a03641f487b3016e07d41bb842107020b7c1e6438394462c74543426184ba09821bbca230152002c561810308ea2e4446186a11086363c49b8b9713ea2e9444e8b8312da235c5c58b211a522e8433d877515fe2edc113827b01ba0442180c937120204b415f836106660bf605f80bb10a90bee46d849484d31f1c13442d78aba1afc21140d3857e034a164c3f907550a8e40284570d9d0a863388a6a853f286c25640d3926e0f1c3b880d3141a0a7609685ba838b0714210428d851a24da14dc9bf0b7a2672073c80301cd0a3622b88050ce21dc43bb86911726145c28787950f7509a63e1855d08aa1812133c8610675099649b85d106ed098653d8260820b24f419d40ed926e1dc434640e791f6234c45540d3926e176c4d789370bb62a6449b8771172a034c5cc40e3845207ca069c3c706c2015c07680d3051a0da41b8838307122184476833710322a941a782c9069a05e406582d700be01a413340d3878e0d8402b80ed01ce0dc41c1838910c223b4071878d066e206414d817902ca032c14f805f00d209a40fa80d3020a0992133c2a103ea034c151826704c9038e1e3836100ae03b449b877108e6029c55880e306020a6c14e82fd05f601d4031806912b6155c06c80b6972b24dc3b88b95173304b45064b958d0224dc1e3881902f22e4e33884d90d61166e13b859a8b7705ec40c40cb82fa16ea04ec09d019628ba116c57508dd08a6116822908412d1e6b1883893af0714509473f8e861cfc43946058482169a301c6030c0a275a239c2bf08e52b2e3d18c9a86bf0d7c19b4aa582ca2a92522cb8b148a2bfa23ac7e108ea2b6a076c0ed01de0b5a140c219050126562b7899494cf2d1c6a848ed86c22b2a2ddc17508390a0609f81fa84ab16ec1208255050210f447649cd8ba219ac47048fd8236299a470c659139a197a11ec23d11f91d8662f88eb11c231cc63a876518d61d8433d8a3f17132edc551412d87f624d2095cad915ae04ac0964b4982062b0c59d412d94962d240964b5b8cf62d6a5c3c4530a5e140a51bc4df146d2e1633e8608970312cc3034b7f9482185a5bec4530a052dee4d48a7296f33204477469d8d3a0b7421d4b779192203430a8ab496eb2cc426843d18c020f443044b7398be11dc57a43d185160f425b8c34f12e518be2a7862e95ef176c44e49f5926e172c54c487184b227d21e8c87107a2154c21140af935202ba337ca3f00062b92271c8fb0cde197a1f0c3e115ed130627184c096df1eec4ef87b8825b04b456c4b3380822cca28ccccf0a311326498826f09911216242841e96db27144194b6b94aa31aa5b4c03d03351ea624987a88a232b642c68ad6899b13342884b67891e28825b2cc53148f291c57f4a37900a112c51b4b6393be28225b0c10309a12d6e6358b5999022b725abccb1107518be1a3897285cf18bc1734afb997e20f457d4b559896209a591cb8317161f8c5914ad5997e334a476c75f115d209e41389fa91932e0c28ac595156a2b2428a42e78a8e22ba171c21705ce0b8a2ecc4dd0bb1089e5d68baf0462089a26bc6e509ae23b2275c8c909d52a8655084ea91bb232446e46a195422372271c6a109c5133635084cc91df2b544774b1f95aa32aa56ecad5195112862508adc815302a456e4aa397a22a8a56dcb6915b5174e2e98936949f293c4984ae7963e24c2569c77315cd2aee2708aba928b2b4c49541e183c2251243fc3f910fd2a4e549893482b7055c0ad47dd82ba06143ee4a29839e28a2132c25d04c92cee59d893092471b944914149829224b22ebc5d70ae61df224dc14309350e6e1cc839b0aad2d460df882c9623329465f8cd3107a2c4250ac11f14292bee6698ccf15f52d3e2b98a38814301d40504b4d81fe0e3a4d8c9b11aa528e62598a38959b334c54eccb11979228e15b8acc8a7714ec451448980f21222510c161153914565108514959b058c5664b4987360e642104b15962a35425a3c8831aa52d165db881a85c70b8c35644bd996232e2234c4690979171e2b985c70c0925f6669897c899324c412784c8968707b420f4b4186b221aa4afc90912bd1ea63e487a8967f00bc3f14b3d99a62c422e9c5d3153125560cf8955115911ae2358ada95bf31fc56f4b3b89b21a0458f4b398c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x336c6b188ff11f6002c4618aad0c3220142638b1b16462a8c27588eb103e2b0c430802f14aa31ac64088ef00be312c6298c6709462c7c07f88051b1e235c69488db1ac624d4480812d08b20b3c046850281ff06641278bc311922dcc421880f11e6250c45d88a5162218a464d84050f3e1e343738718817b03fc495893502ca0ecc1b787f711b6050446683e911fe23ec32a824f03320b2c0678ad1100a1164042850303ea14cc2c689a9047202f4080c4b707bd03fe5e180ff120a0ad442088050d8e120c3148631132e1efc17b879513fa252a07fc92b125a24d40b28a930fee0dbc66d8d63059a11dc62f8b37144602a4495892d136e2d2c5a98b1d1722236c5c18b8b174e12ec00588c3189623744758b210cf631ac64088ef1a7a235c69489e7119a0fa40b5847718be2cdc51180a9125624b44db8b4b16a62c745c88b8317162e9c25d800b118623744758b210cf631ac64088ef076605940a089451a5211a412c825f006e038401e819f03ea07cc3cc8b9703d2040c58d8b230ff62bfc6298c67094607e408c814f046203fc11481010f662ad41c78cc516e60a5465381ca82d72ab42638b1b16462bfc6298c67094605ac23b8c5f144602a45a98b1d17222e0c5c58ba709762c8433d8c6b19022c7c54e416b86f605ac2c2437b88ee317c63384a3163e23dc45d8c4b16e6210c3638b1119360dea166c92b125a24d40b283b30fee2a4c4db8b3714462d2c5a98b1d11b605041f48d63059a2bfc5918b1b098e2ab4053846904b200dc07080e503ea0ce40348854859b11dc62f8c4b18a6319c25188d708ee317c6258b37144602a4495892d136e2d2c5a98b1d1722236c5c18b8b174e12ec590867b18d6320458f800b1186237447588ef1a52336c42188f311760b3436389e706f71e5c3df42cd9936329465f8cd314b2130c3808ccf09790b2e495893502ca0dbc01b89a9060201d442a426980ea0c020e5cc9b039507e61b1835d14ed07a64288ac282d71b1c495892d136e2d2c59b85d909662b0c4648ad915ae16343ac88a5105627dc3a940d5920224d4096837100bd033e40289e7135624d449583b306de236c0a083e90caa093c0cc845915a212d4042879d03ea26a4212816b083e1b3c20287f4811b19545e1405f926a0ecc1b7886102820ad455288a308820cdc1e083c5083a01a402f82cb13322d340fc405d925a208449a812d1202235c4f3836f11b6363c69488cd07d2276447f88fb01aa0234495892d126a0594096890111ae2a4c46d804301aa201441089e707661fdc4d5836f0282363c69488cd07d2358c4ec88ff11f6116425a80cf0832276447f88fb010a140427f8691086e286c320837b0b1a256c21484b700ba181c20e80510dbd033e0f4845908ee317c59b8a23015224ac49689b716962d4c58e8b9117062e2c5d384bb0016230c55684c716362c8c55184eb11d6201420c88211a7a059466d8269049e2f0c57f8a5518d6320447782cf06f60de4298858d15162b0c56b82cd11921e8c64d80ce859b140421b8a1b12b610a429f42699256067c0e1880507d207d40f989930cfa186c303869b0c120a242a285730ae2286c21185010d7a222c357826883d30e3c14c82cd089e1c5c20f87330e5a21a42b9408d811a106449a837b06f214c42c683710c09023630c881f15b224ac496893502ca2a4c23b8c5f166e288c05489b716962d4c58e8b9117062e2c5d384bb0016230c55684c716362c8c55184eb11d605041d98199049e2f0c57f8a5518d63204477825b033606fc402841b08321fdc4d58d3d06de251466d8d631586232462a8c6709462c7c43081e90ce6127454981d3011606b40468c9b162a033a24ecb97148212e441a8ca7197e23dc45d84c5056a2a941e285c283d3256c25b849d0cfa173c2b98a1b0a0614a453a81e8898b317c63384a3163e12e441a8ca7197e312c2628843167919ce20e8893153d18661b889348c0b21844ad853f896e181c24ec6df0116014420e42cf88b22014556847718be336c56c850309fe10dc26c87a30f2a2b0c64d8cc711922b7462a88f318ce22ec2518b1116e6312c15a82cf066d0356495893502ca24041d9836f00c311a401b88db04b220840a083e906e2215449e807503ea01a40308ab301aa207c4ad4353806e24ac12c83b302820e3c1b88855053224f403a81f500d20ccc1a986e713d9010e410892b126a059409688d707660dbc3fb88db0282279c46683e911fe23ec4f187550eb21a54391871d10d221cc17b85790856010c49581bf009a22b412c8805092614fc22c84fe80871f94447838f06e2127414c88a1113e18142348259006e24f4021885506a601d403481f48c0b0a64215892b100a124c29f84ff08b2066c3d48295117912d640284b48b2b186430e452398962dca28bc8b913f21b5c09684cc894b129426542e185c20f320e5cadd11e62bea0e2cb5d16be24b40e581c48a1f12dc291810c816b09743388a5e812f025c05a8a2e892b24c40ed819c88e7077c0ce446990e224aa01bc92b04b200da21ac1bf009e09d21efc585126d0ef61de83de87c30ecc49a43af857e2aea017c4c70d1e2d4c58e84d1005e2c8c5c183818b2a11a4564881a86ef10dc05986b086a324944e6434d900a115c27f42c982f20b2212fc3af07e2097c1f0406380c6219a180c1411455) (ReplayFast.packedGroup 6 0x1e945184a5f8bb622424a5c3e9158a0c221c8c391129529461e382b10edd28ee454839110e50e4e2ba839310d928e6109891892bb117c4ae497792ee24da518c66d13e516962d2892a9457209c652422384461d4a17ac68109660bd24d0c8431341278634089e08b6b070c2da892a944b331418c8cc694130164454846e8ac715a42d7422d845a158a502c441198d2806229849c93fb24ac0a08ac093f31b0c3ee49f389222af24f8c92b124a22642b48a0290bf016442f493b949626fc58181c4809f24b40df804e8d5f176c51c461f9256164435745a588ae16922f9c61f127506665688a9b03310cfe36388a710e50be617c833f0be527764ee871293db15a448741478aea051c20e8427124a107c2cb49e78562258a300cb4916350d461a88930807724ac1dd8855028200ea2cdc92d02fa01442cd426387e2098a145c609051618024f1c93502f22a4a4ebc6c710d527364df8a8903890e6e1cd811e937721bc00187769363201c496471d8e3a24da4d5c94d0af101161638044933b0b1c52843cd856a2ae2077c0ef079926664ee87169327093c5924991858e153a4c4c3c1078a25024b6c35d06822aca4aec75b0af9201e1278655126e283413983b307f210dc0b6824b09be0dbc4d482c706d221044034163925a058c13b805110b923e614a8439060d19263298649112103e622e80f88977329465f88f71176242425d88f88b6f16dc23e495583be22024a5c39308dd251e2b285b50b59240e3808b5719a113be27786ef926224d41fc892d120513be48084ef0f021bbc3fc492f89561f243b88b6314ad244654580ce921f24ac49285a4824b08940924825926a1dbc031892a81f703c407d838e80b7229c02d4719856a1dba02dc82500b518163028718827b24ac09e81bb00bd2416023841c82f7196432e892d04fa015c237817b02ce24aa470c6e5125d14b626c8493100a14b4455c4570ce2142a169c82105a618c204bc09d012e0e3a250c4a116ba02a45118b37166a26445af489f876a227a12ac5b704a90a0e05982828fcb0d8441084cf8d8e18c2114c4cf045119ce06586728833133c20c47a98ce21f922cac8150f51105e20b859491431794534459b8b3624b21abc357125902d633680b485930b2449a40b7816e24b214ec29d12591e4e5c989308edf2a9449a44e389c624c2287c76f15e50b363c9893684c7098c1664231846224aa236c27d0a1d039e44d80e6858311b449840558582015211ec12d04791de647089308ee71de44d540a183a60282161c2c313e117663b985d886cb202c1b247778eee3312447c159030a1eb449b4883803a00640e248718046007c0e245058a0a097450044a5917a017a243c48709490ede1db8422885b10b44374835891a12b2408c933052e0f22055c7cd102202aa029c36100a514ce15f853290630c7c53b481b80f2074c0fa48038296108a3f2c25d14091f163ad847c8f830b745a147bb86920d0453b47a99042029c559479d8fca29fc210461982820f9453d87c48437086c30c4777998e29344ae477588720712399c16512551cb61fc89f28e47174438ec8d911211afe499829708cd013e02785808d5f24ac2af8a028d230d8402b806c88070fc4201468d92660d2c03b83088c37251c211461980fe07ca302c9bb0e29170e49983dd063e28922c2c4ab0f6d0a0e1288b7a824b09b4092828284cf0d841334197925609640a084691312065a29fc2a1035f26240d7453386962aba298c93712021e0450645298ba2146e46c889c8a2f20543638781132d131657b8936898732fc47b88bb121222d426086d7107212ee6ad8d491466296425cc4bd19a9127612285090a0602144058308889f09f413989310bb6116a01fc0990b0200fc21044418fa21f644a1443596ee2db455a441b9086327220cc22915fd0fd651d811687bf334438043db810a0c22174c69910d2102c172c8a512850b8e10c82e2813724b421088bd013628ba171c21b05c60b94174842086f72da42104145932e15e2087c145021d08c60b2823086af06ec0a281b486a724b40b283c708690b3e49683c700ae02da166c35707790b2e5c58ba712d908c61d9891080a71074430805300d9038e1ed80e28453131c3478b53163a2e342738b39005d072e41c851682d70fec3d3414f86de24d208cc861091103fe22b88990b5d03563ad8a62819f26c46a840438086276454a40bd903e12a43e0406181162bf202fc9551255017606b80db0331010e495892d126a059448088ff11f604b44f38d8f07662a4c3fb80bd125624b449a8165025a240446b8a9308ee0ecc3fb8c5f06de2cdc51180a9136e2d2c5a98b1d1722236c5c18b8b174e12ec0a089451b1e34a446683e919b6358c47f88fb0016230c410804300ba017c1fa8943114a01844528821125624b446d88d707d205944828353011b220c3144061955a20142638b1b16462a8c27588eb019e2f0c57f8a5518d63204477851b158603546258c531086120c3148c6702960bdc2028883094620cc1c78b1f11920dc414c88f316e6218438c88bb16221b9c45f8c9a80bf24b4495893502ca24041d9836f00c22b6402e892d00862084495893502ca04b448088d7152611dc1d987f718be0dbc59b8a23015226dc5a58b53163a2e4446d8b8317162e9c25d8141128a363c69488cd07d2)) (q (ReplayFast.packedGroup 6 0x2f5e18e88bc8a1326fc41942138442084c5eb850897c72c4c5234bd398a62f4a5f0c47b12772c4c49d87e097bf34f423d4bdd808e10825edc2210426169a5eccb13167d142e33682150426142c41445b38b661872284c2150a1120961e388248a4f149c5614bd78bde16b25eac523111a222c4198b76964f317c5934bd38cf62b72285c48b0a1529ae4028a6a8987363c64e8ca509861c746944149926a0f0c0a48bd1912620625e5cd511aa6299c5e5888910112f3e03e86868977327425d4829844224ac4928828979b1c0c0194bcb819e1fa42488541115516962d2892a979317ec43445a58ad216925e3c215042629aa2a1c543146103fe2b480fe978b31d462f8b5a96fb08545be450984261422591cb2312652a2e044811b022d1aae37086aa8fe31e043f849299256107449480368a8f2a2c3f48547019d2f06015861692c32e0c5cf430b862225841858085101619b428042fb85f624ca130c66b04c104f649583b302792efe52581c494e319c45384bbd969a2e0c1654a6b8cda29aa0d1c25902820ecc0b281a294fb29f44994bbb80e60c94185808f12b51b0e36187851773207c4e94033957600ca3fcc6e108ae2aec24e821500911fc63fc87f0931f32f447b88ba907f1a0c573465b96ee148a121c931014a090a124c9310492263c32d46ab8d5620fa0bfc17f1259013649583b300992ede15a8b708f5f24dc3d74bb5926e1e1450649c7925a20dc0df827d138e28ba18bc93314ee1eec18b830c976702b44ac4bb196c22c3a5d5c9dd04d12b765ac8add0e412ea60b6824f04952e9e30382a10c05169649588990b492b6e12e82590a01278e49a83f913c5131e2638adb174b2d2c26841af835e24b25d1cab5038a2c3a5cfcb3f173b185c57f8b9b80562e6a2eeccbd11ee22ec25c8cb9098629646a88d530bba2234380c7011376333a53ec34b08cd27b658e899f0205177627685dc8faf1a5c4bb44c9961e267c3fd416182c21322226c3e514f90f5e495889908990f4e1e983d70e2910ce21987d70fa6108a226c44d13d92e6e5cb8b0e8b1f21f42d8858e923b27dc48e4b9597422e225c9c41f05ba24b4369871897231744096871c8207040c56d8b4b16c12e3e59a8b6091831f845898ab916691f2646087c896db1f8c5bd88c3169a2db20b8cb6302e12b766418adc963f320c58f48ef990623ba52acc81163d19ee52a8c6c8a5719ec2954b8d8cf631b2551cbb915452bfe5dc8afe894312845c74b8589422e42005c4a1001502a60548b8e96f702a45c847e38152002a0f2c1e50fc51fee0f287fa8fc307945c644c7898e1f82347c4c70d1d040e08187e096af058420148f9904228121c0c8f9126508a6114838095432a844984b3990022ce246fc8df1259111e223892c92c7258c49a47238e4624da4a5c8d71295279e4f389348e331c6449a4b438a5224da2efc5df0ab1122605d84889593056456442d591520b52022c0bf00890b4e45482d28fe31b8c3f84aa189be28d24f6c92b0cd627b2300cb4b094211ac5a18bc315422c843008b5696e7157c0e185ae8aab1e1c2aa47c991861f225b6cb2115411f263e48aa096d300e40bb82b7153d2d8e081868e86ab24cc2a7835496af2e445c68abe969b2e5c30a8a88969317142c8855f0ab12d0e0058b9111852cf636387be8e67018c3994b398eae1504457448985de1222598c3f9025a116a2d5c5ab12551b4e45486d295fb0afc55845eb86c22bf217bc3690e7a0bdc314408d914a02322e3c5c70bd61562592c695128622943a9453f925a09f42ba853e96470a5407d830a96370d3c15a833692e3088c4b843f5822220841fa4b118286156257ec05700c128b646389ba8a1f109c363841f0d2e143c3ee868c89e30204516427b94962cbc278883284db09b413d89da88130f14204498b937e16f44c546378c6e010a57dc3c310d12bde096826495e7018c4994adf86460c1a33bc6770d351dbe49a83c30edd2b4649b877105992b260c286970d890d7e15f83f306bd2b1e06084370d612b0649880a512911d262b889d68447088c3a44abb88ae0a9a55cc9b712592abe4968a7702ca28ba552c789126d1206009800d0a9e1202417c4a315be269c41746bf910616f4582435592660d5435f4027804e1072530c9370f0e283223acb3108e9281625987b6879324cc03c83c893bb0fa416649c185de2984499440384e6264a10fc21f170a1a5208cc2c50232224a1f1c31b062a29da12dc3e304b60d24201496382ca258a223c0570db503e622380f88a0f2704283496b925605640ab8899089a243a1fec4cd07fa13024b2c9370ee209920d7c1af08dd03ce22f82f70db100f608e803d01e50a0e139828291c724c41fc896480f7046c03d47c985962c8205ec7c90179237e0b2896a85ab016416a863081a7182434180d28ceb19a433a8942885b10b43bb461d940a331207ec34b01f914ae46f88e3134e31aa268c4c709a1105e259881f0a55087e3ac8757082e087c30e40d581aa1d6c22989dc953b2d4c58e4a9586fe3542155c2ab09310a061f2828090970bcc1ac86988e7f1cfc4258604848f077c2ed8246942b268c210426b84d62852544cba517752a1e5978b0494ff317c53ac477164d0a36492828c939b16f44e64a7188ae1272535c4970a1529a633a88fb0d6d2946528893494c7) (ReplayFast.packedGroup 6 0x59402c8a930d8e0ecc5f482af126a1ce439e85fa855f0abc0b2837107660f66420848911250abe17b873d0a7e0e9445f82fb0446247c1a582af14610de65cb86150cfa1a0c2aa8ba1171213ac475878306f201641b48d630d8e327469e8d8f06e20ecc0b2827d115222944208a0901321c6441b82c711260e4c62587770a9e2c9c4788cbd1176334c52c8a3312be354454a882d06fa22243468be686f30bdc39e853f0ae60e944fb8525117e0bec34b8223123e202c1a581e3054d0d6664e8b588567005c00a82b30c5d0c3e14c82970c09056e01a815b08ba24d40b28059042a2fa433686c7029e2a4c1b88861061e0dc4430816504fa016437387390e7a15d40c38673153e0bbc5d986f916f90c3e18786c7076622a4420853f058e224c2cb854f084e1a5c20f89dd0fba0be2187c73d044614fc1d288be85f3143c538415b88ae2fa401a827d0cda016449a81650766056c44a889b0b421fdc0a78a930d8e0be449a803502ca056c363889b112a09f402c83b308ae0dc417b8a99132a22a420a87410e4e1ce44208a0909aa1c6416388930726153c05d8887091203d433e84b708da20244a18117064a1c5c2a68299115e1f4418742f986e22184108837906b20e940d7853f07261cf420a87410e4e19f42c288010e2e0f5417c43598d8e210445f848a85f3108c3e78b3884231b1c10887390e6a21cc36c86970bbd056e01a893502ca115c5f4827d0cda01640ad87f705f20d64363805904fa05940ad82110e721cd439e88730aea1b645098b730d2d0d66019837107660594363814f00b209f422b815b10c20bec16383a50a9e06bc29f858115660e4c39e81bd038607040c7818b06c60d7439380ff077a1c544a0829907b20e741c742fb952614943c4897285f300d41d98165029e016413e82b5068e21041b8873d0aea061c2c382ef0ce5056e2b285af03860d6417986f70b0222a44eb403584fa01644958457006a24cc17c863b127e29ac28980a70246045c08884b71042056c49286c113c90be601a89371266201424b892b08ae19b446d87710dd21aa417c82fb04422f1c2d5855f14350be6495856505f216b201ac0350c820f4e26f892b06db24dc4bb83d28293128c58f4035926e24ac0a4863d03da00d20f3c9471255052633685a51a5224dc495814906da101c2aa8b4903ce0854110845d0b56107c34b889d159217bc38288aa83cf1a0c33e84071256226c44a83b5126e1b1c49a88ed00b2079c3c482eb05de032c292832b066211b42bb87b9101e110c4bd84331285079e495889b0d0619f45e588950c3a1854336845711da24d449b8be9080e0de462586c71b1e2d2c2938b3516c22d8c5a989ed170a002c13e80590c560b1c0f389351696002c2938b6316a627b45c2892b166a2d8447689371b1e1b1c203866d08ae2fa444a837918961854341889b0cfa18745e5862b058a05e40ba8bc310c219fc328832986d234f20f3c7f71a7a1a145e5893717d219b4410880f0cfe2aa4194893f193a079a342c48b0b0a19443938a0910022f0c42a83930e2e191454c83d505322a34211868d157510ce20784328cff208440783651552110c4bd89431576200c219465191362f2c44a861d0c2a312c49b8d630d8e2fa466d8d8f18be115c23b8cb10916161439388010e2e194414c8771193a11ec49d8a7d155918ae1da8d6317d2336c62f8477196225cc1b7837106d20d2c57788611a7a2ab464e88bf1276122c23d88a905922f0a292c6c710820dc44b8850b90c222fa109c92b044216ac2af845d084e107c16689dd13f21a3410944918d0a19fc292851f0f6e1b343e6842289171d4c4b786fb092222ac157c2af05121eda1bcc3b5126e1b1c02c82b5029e1c2c1a3837112e61e24177854f151e2274065891508262104281897106f21c7a203c92b126e1b1c49a82110e721cd4378836910e6101c370892b042a142c455855f0915101e36c83d38d2e2d221b6c92b0d8e19b449a845704fa01642b285ad0b6a0d641c98a12829324ac49b8d630d8e19b42d28d2917d2363c49a88ed18be2d2c2938b3516c2115c23b8cb116c62d4c4f68b85001609f402c861f17b6169c381836d10de280c62586150d0615544fb80330c56327439286b717961614410874103ce1e2417582ef0196052469e8745066211b43dc83d308461b342df840713aa284a3a2c82119b622fc3a280a717862ab45f041e79042185443789371ac62fa466d8d8f18be2d2c5b0847719622d8c5a989ed170a002c4b982c5129e05d40f3886111f62acc4108584929f29942ca8ab317862ab405d893b02922f7a35bc66d11f6235435b472590021d5c38944d58a4a1352315c94f0ee21c94315403390160d2c0194a038cda24ac22b85a706da280c0a189370b4a24d402c83b1056a0a5c1a3837106d2161c3c48a8f0a9e0b344ee8413122a233c2f7838f0a020234404458797d225ca26ac51f0b0e1352245c48b13ed1c7e40784428ca31b1c3158b3d132e194438b462b8e3e051226ac4d50c5516163638b25119e184c219814b081e16142114be989c22fa2476c92b126e24d415f806312662a4c0ba817d0a9e0ebc5f4836f11d92fa648087f097cf20245be4be584f62dda40bc3f90ef11f363e68816978b023c3434b278e4e1d1c5e241b798ea2c9a0c3c191030e06da2d9c5b310dd))) (q (q (ReplayFast.packedGroup 6 0xfa0f3c64f05e5072e495884b15d906ce49b8035126624d420986c70cda246c0e58985129a079c1d9814f042612fc0f68371060a24d433680351266104c48d81cb126e26144a681e7042612fc32e88fb11fe0dc45cb86151696002c4628bc3076626dc6c786c708ee317c6b18d2907a6336c6588c9d1a7a22a445288410e320b1c4498c4b0a9e1a84475878305f21ce4454803500b2115c108859d03661c942ba826e85f32cdc2358a2316f62d345908b27197a23dc45d83db0006117c1878ac309762d8417c81b6860b1cf42b987c113ee1a5c3ee89dd0d72149421182c711260854229854f0a1e127217ccb1316c909be4bd86088427079c01a81cb130a24cc49a8413129a15e436380590182084c49a80351236079c060814f076621041638b5684271cf42ba857313ee1d4c45f827306c9079e49b8035039625344c28935123624cc20986c70cda24ac5a489f706de0dc44d6826f12562d244fb8035130a25342bc891b0d8e24cc02c80c1085e09cc17c89370cda00d433188ff135a0dc44958b4908ae26144a6857912361b1c49988a51082282415a82c7112615d40f3854f0426255a17cc73d0ea615d445f83a508dd09be25f81ed124a1a5c3ee89dd0d72108c2928215058e224c2a782f883cf15d41c98609110a0f5430688090e2d072e01a8935123624dc49984130cda01640f383b3029e09bc18584bf091619b401a83d3126a358c499841318be24dc6c781e7029e0c2c25f8b4b00162f0c1b883b3136e246c36384771a52336c6588c9d1a7a0164454830510821c640df81bb058e224c62587770a9e084459b846b14462dec1878615040611ec24b8b13015a072a24bc0590359122e39e85750f821b843c282770a4a0d961d284e8861f354454a882d06fa1a3410a8a00835b24cc10681ac86170dc45b342fb80b215d4509426f926a079c1d989b7006a246c49b8d8f1266104c363847718be358c69483d319b632c464e8d3d0cda01640e381d70c5a1fa413780c1144109be5e184bf1696002c1b882f711520c144208719037e0b1c625842d0a9e084459b846b14462dec23d85710c1e182c2598b751625084639c87270e8224cc22b859d124a1da41878785101627743df808317ae0c2a0f3c035126a246c49b893308261b1c33680591256115c108836512660f4c49b82111256115c01a891b08261b1c3368059018209bc0f3836f135a0bec4d68371006a246c1ecc93307b10bee39e857508de0e9445f82fb04460d1c245803286cb12fc32e81ed124a164447d88ff00022b243c287dd13ba227446783651256115c36380590aca212c2d183b5112a1c141b882f70e82210437f82c71126153c287850d093a163413b886107e90d9613b8371135a218429282b5058e0e94449854f08de143c1c9849d0ff208541b286d8842724dc22e8697042510be32982f3924a223a0f3c92b126e016417983050ae2079c2e681ed0ca61f5a179c92b0aca1b1c17985ab03da194c11642f385e62d02108c92b0dc227dc2178925132a157c1084433965626f2217c92b0cda1b844fb855f1051105647b8ca5097622ec25c8cb9137a29645268af888270ebc203c91b15250f6e69e886f0fd225f21e9c9af02cd0de645483c70ea50ba609683f90cb90b7651d83aa855f06fc3ce423d904a24d20dbc7270e8e06da0e5caad09a1043e0878420806b00d40b3c5d1126d01f6499870b068e0a5c1ed850080db21842f5841c806b2d2c2938b6316a627b45c2827d00b232c423b8035025a24dc6c78be919b624d41fc83f107e62f0c03681ed02fe25944998c9d00fa26dc33e86831ac62e4436a8d29037606f40df87f70eee34f4116836d114a1d1c59b86011122110c62f8b61085e23ac58987b30f062afc4788b21117624240e58d5b1a9228cc52c8cd3197a2d645938b6b1896291c451808f8912215203ec935126e01b401a812d03da18ec1fc892b00521eb2036c035025a24d41f983f107f224dc13e866d00b208f440b865909be2e4433e868312ca023c0b283b30daa1fdc0df81bb126624dc36389770fae1e244488a8d0ab21fd42b988d505d2050c217879d14ee01b4039831f064e171c34384b700fa045a047c035025a24d41fc866d0cb20f4a039c08900da045c193808f179d00d63fb80730c7a09f402c803502ce24d449b8965193a24cc5f48cdb1b1e18fc5e181ed136e11dc6588b4b0a4e2d8c5a989ed170a34f43918d290766358c5498c5f06e222043eb888f0f0e164416e8b93045a2cdc30086d3189621045b088eb0132224c5898783157e2c8459385dd194a128c6338c530912291a116c93712ee120c16e869680e701cc0adc933153101ce49b803504fa01640ad843709b2137c3208a8d126a05945478a9912ee1c7434b86c700e6078e369857280e70dc41d981af1032026441b8b110726224c3ce806d010e01cc1928bc5022d056e5f4803504fa19b402c893502ca0ecc1b7837106d22a64363815b070e0e2c3918b43082623ec3c482af0f121b1c336805911522104504822d11260e4c34b868d0d12078c24e42af8e7a21cc29f8689074a03f45188a390939056e6948035126a059402c8a9318be1b1c54c8c9d06e20dbc1d98b4b0a4e2d8c5a989ed170a26dc0ad8b3716c22c4c55f8be919b611dc658800b118619b44308379126a0dbc1b88861006a) (ReplayFast.packedGroup 6 0x2d244fb89710ed508b6495822d10a919e649a82c706961654332c2ef10a9161637386c70b8a1d4c11187570a7e19f42178585110e1d221d4c5c507522a62331c5a309990426084865d921a17b432cc3951a79194650f88391a6227221d4c93502ea05f4053893307522562179c6c70b8a1f643e88b250cfa261429f84a70afa090410a82f28bbb34c42ee464798be18fe23b88ea8c7b1b044e9463b98960b2c5c58b21093a171c2d988bb194a242453f85ad18a613040c485a3110621c441c877714dd14a662585288b67171c65c88bb0b6618d64848a590b5a2adc316c4c11ab61802315cb210f061274478860d92f2182e45d8a5912122adc304c5ad1ab61334300c8390b4517c63cd87a1130d13b6276890a8bdf13b46a545ed9466242a2eeca331a95173665f8cd48b8f32f447a45b3997a33522d8c7e3118916be3f188c28017002c46145ad9b1e22d22d2cd8f1171168e6c786d68b3b240449b4033868e00ca2c6c3a3074a0b4c3c641e78c8e079a24bc925092d05760ae891c8acf004c5d944e78fae24da1edc3db12610f5e081893a81ff19e407f415782ae0f5a224c58d09cd0f6626f844882c3058449843b98ace0f620f2c58d03c9096e1dc825a8b1f04b43f6458d898e1f822c3c2ef0d1915fe18284188acb028442a456393761ddc30789c68a1f1a0426c850e8097012c1fa45598f7a256c02c87e482cf059c49a417182e22c722a3c78311e511ee43785b10b650fee625847a82cf059c1fd8722861f207c318421f903e1d420b3c167126e174452d416782ce267449b8b430f120c3a0b3c167125615a4335896b12660d2c053821f126e2d0c4d781cb0f120cd421481188a8315f45048752861f0c3c42a421f843e1c8a298c6e70dc625ca10fc5c514b6029c29883fb0b8a24cc1a58afd0d8e0da40168937168623fc47d87890fda16543a886310eb61d5c29f821f0cfa1a642b885848a7f26144d5426f8b8a09ba294cc530a4f29fc652421f90f2219410f452589621ed2289c12d0e45143e22f852f082d14365cb86151729141e48885410a8d0d26229834889d3030429e44e397121852224c5930891135603b8686897714dc3d844b992ea12766258c5f08ee2d6a24bc6350085122e0168a8288f7314c53f446d972e2072217c6830d29105609687188827273420c43db91fe20fa1ecc5710b1d0c164df85bd0609021e26c81d7010d0f5652a8721163d0ef656c854915ad0e1e62f836596d60c2a1a4c5490a0d0aee15d8904864f315453a43258eca2bd2187c38b070e1a32185c47716b10c1654881c481eb261423680f4847b24d4158823c85f319ac44c856285e7199433e860d0d3508b61638912844324ac59a89bf1761084649a8733152500b649b85d1005a2a620f6c3710231072e49b86970a5106fe15f878c83132cfc5e0407382fe05942d2402d806a19b402c802d025a24dc2e88723126a2cc417481ed02fe10dc26c84dd151a25dc0f3822d0f121e1434b8891125622a43e084290d320dbc0e583b307e60fc4499827504ee06fc0dd8073117a1e7414a83e303120c44339832700c1072e2f68608805b00b426e89370aa902de5a989ec805b00d401686c7126e174446c82cd11221e1447d88ff039600b449b88d9059a1e144f8866d006a174449a87890d8e24cc10883b302ca01644548841016e0462108c8690f822b1c51084bf0407286c2b941cb929a080c01a85d1129a24d44f881650cda22a439c871903961a643fa85750f8228241398a1b097d080e4348ae30ae6117434b41cb914a219448c860901aa20044bd41b78c9e26020d9c847109e18120d6c82b13ed00b6016816680fb1c3403e408783ba298a016cd2907a6336c6588c9d126634f401a89351ac6104c62f8477126e363c0d984d915862d8c04381b309b22b0c5b187e3126e137c21b8d8f006a24cc49a841308ee317c6b18d2907a6336c6588c9d1a7a016413b81cb136e05940a789b117860dc401683710766059402c82f71152210444981ad040500b601683710766059413b893300b2084439e8575030e1224339402d966e040c5bd88c3005a0dc41d9816507b100b639e857505f613a45a5885d037a06fc1e283a516c226ec3c68b1306ba2afc59084eb11d61e0c47888bb005a228c317402d98962aac5ac8cbd19a62964519895f1aa22a5458a87b306fa0d241de8083031a00b42a74087930a253430a8221136e05941d9814f13622f0c0438b490ae62cdc235873d0da62d2c5b08b7b16da1c645898b4d11d6312c5238b210f06314c5e981b7197a1052043c37109b22b0c5b187e309be10dc363847718be358c6948cb1193a24cc4fb8a1b0d2e14943ee89dd0d720ad416383a5112620cc2118c4b0a9e000c3468b4b012e2ab45a989bb0d922c745898b7b08f62c540438bbb0105088649b894d130a137c336892b08ae079c5a489f714361a5c44e86b9084608842f885ac839706cc26c8277126e137c21b8035126624d420986c70cda01644958457039606cc495821389be19541b641cb839624cc0be808e8397079c22d84e3039623fc1b78371135a084439e857508de0e9445f8213125627dc5a442138a4a0de445b86970af215fc2af8822842309dc363893300b222a43a08a09108215d416388930b9a153c0a3808b00c21a5c3ee832513ba1efc1888083063a)) (q (ReplayFast.packedGroup 6 0x336c317860b19360cc2252cca512f232e42524327864e329210cca670a0e033c21e87ff0ec6203c457415f8432057a2b2c3bd150d134e5cf85850c2e1b2400e83bd1609042652c8d2911e6287c2698108886b10d40ea85648ca30fec52a42a38d6a226415146358c021b22304ca1f0c1118b65c18317145a287a304cb2d0c42051a300cb2f077a10b22f7c3271631062e276818a8b6707740d086970956266c4ef869e8b5720cc3fd43fd819e141c4008502821334a469885ef139220e42d1810907f900ee40d803a8b2f24cc17783c88a9b1b1c1b882f70c52224c45f86d8829715340a54585973e185c364856f965e2b922b2cb83156a2a1c28a4563993a0e122afccb10b8e32e42e6860a8a4f296429084ed165a16b46ad860107f9135626a89368a3f12cc40f85730dfe1b944c1451d87f62c6226ac7710cc112be4bc8c9b093912a655b82ae894b28f4157417382e6111223fc5a307f90f7e5f183fa870b317c6588384855f24340a385ad1aa2354c26683a1055e168a0dac2d503690e16629838718ce16cc65289fa82e316b40b8435188fe108a03bc077098d0ce65878bbf09910cc61c38978863711dc52a4315862a0c6c4a04317993a24cc50f83df198a331c526883b063a2e8c29142f38bfa1ed2023c04707a50abe4dd8650853b32c42d9426391e62b542698634831716b431641718c02130209ec8f315aa182a079c6c7177101de4cf8a9c80e3040c4cf8170808f011c49b85d1152d011e49a8933069624dc2e88071057e01dc0388935126624dc2e88047027a0bac17780cb152603ca03bc92b02ca0ecc4b1805504c60fcc096837106de21545478a8d020a01dc346835b0d0e0a541c4805f106222f209ec0711266011c49b85d101e624d41a58a9312a605f4056885481e7278c096888f11021e1c1a84071808e24cc038892b103e1b1c49b85d1027a03cc49a816505de2a3c096881910aa0b5448940f3808e207c3638a05126a01c44958165006e03ca09ec935058e24cc3328935058e0b1449986c706960dc449e8ab311f203ce499834b10aa01dc343892b07660594079831d06460e1425240f392560ecc0b289330696215403b868d0d0e0e041c48323094901c60388047103e1b1c49a8933126e174409e82f105d60bbc54780cb025a206445483c30da60c3c0798872827b01c40238935126624dc396818b0f0e1e141a8813c831724d4038893312ee04f60968967015a02c442a4071926a04f4023818b066201c20c5c935027a011c0c582c7134a24cc1a583390cc9062e1958071926624dc373881f12ba248c33586c70ba20d2c0c587870f0a1a5c49284290b2e15bc04088930d0e129c3db84b7095201c42d4851f0a3a12fa0c5c6e7103e25740c589f914f9062e40f86c70f6a12bc3b6892312660d2c0b389250852165c2b78893094e13520b3c81f136a1bfa023c9370ba2011c54c4147921a1822023c9351266011c495899d0cca011c49a892b133a159409e4047926624d4023899d0cca029c179893312ce04b449b85d1126a1cb4023829d0f0a0fcc1a5833b02ce0ecc0b287f70d8e04f413b8a8d031624d44998263133a05941a585d1027a09dc454883706ae0dbc42a80770d1a1a1c14a8aa10842051c18f8317145d062e3f2862910d2016417d8a8b10ba062c157429d814e0bcc2b1404792660d2c17989370ba2029c293893512660bcc3638047065a0bac17780cb10320f0c169802c808f19ac49a893305e624dc09e8277014e16143c38785124a159453e842502fa014402382950d2e2a2c210855f053a16aa2c2c0a705e624cc2b1c967025a24dc2e888808a4f0cdc19d812d151d0bce49b85d1153204f44998935058e023a09ec935027a0fe40968b3b126a04f4096896512660bcc29985c5151d0f9e2f08a2685e724d409e812d12ca32c456185c51ac6336c0b382f3126a04f409683f907510bce4958b37136e1fdc4ce8d3d05e624d409e812d12ca24cc2e283e685e70fe45e18b6302062dec5a68b21193a12746258c5f16da11dc4758783025a34a45a5885516c22a345478b130d1a291c54a82f287cf24dc1b88855112201dc1f3448b89ba15521d4c5c506fb0db45504309994a16ca09ec5c5126a04f4340830904220afc549893302fa05d448d843712b10c2609e84b30b8a24d4363881f029e0df42e2813d0d8e2d3c34086e70a7e087c230830886fb0dc454c893d126615dc4b34309903e12cc37f8936827b04f44b2813d014e1714499837d126a04f42e282c7061224cc4958263076605941a58855151a2a3c03b868d15521a1c1c4829500be22f418f81f886fb259c5474309926a2d24373813d06d2139c2c9848a85e7314c29385b2845b21bc3f489790c6904f62e28a9907522a4c36380a7126a24cc116816707522a4c49b88fb11fe24cc658834b193a317c5cb861515862d8c2d885c51ac624d466d8d29056a0b1c6258477027a0ea45498937169224d416386e711f623fc499834b0d8e0dc41b488550a9e109c03b85950d0e0bcc3df87850d2e2494245413d92562cdc09e89b70fee19e40818d3d0b0a2dec4548b4d0ac62d2c1b8885511ba2d842a7807711d62c4c3c1850d11e2127445d897914b22adc48685ad099a168c41c8d5b1aa22a541be8308845b20644b388bf05de0bc42bb84b105aa08b41e188a90d8e) (ReplayFast.packedGroup 6 0x492184c45908ae114c5a888ac827b11dc62f8aad0d1e2e0c2a58c4b0d4223ac3c1892d172e0b84590849d158634f4694813d194a0fec5a5807717162e8426942a582ca03041398993058e1e32084c92d11c6240466d8d6311f623fc0968ac31a7a312c6948aad0d1e2e0c2a580a9166a131c16588dd02122f0c590852b06122004402880b126632743c182a512e60afc0f6849d172e0c441fd8ca50abe35446a98a67111a052c52087fb156a148c41e85cd14b22adc658898f055d0a966258aad0d1e2e0c2a580a9166a131c16588dd164214ac3c18d63158634f44968d2905d60bbc65880cb15260a92184cc4b155a1a3c5c1854b01522cd426382cb11ba04245e18b210a5624b4471892b0ce2115c4808cdb1ac6276447d88ff025a2b0c69e84771a5211943b98063096a317c4928aab16f211ec0978cb10ee2210c4788b4b1176123450d8995113a20cc05a83fb063625e452c860b156e141c157834d061232e2246caad09a211dc625868f1706152c05484c705962374590852b15562de44788b8b08ae34f46948503054e141c4c5860b173e1a1c4bc447b925a0424232847718962ab43478b830a9602a459a84c7059623745e18b210a56238c495806318be2aac5bc87730ce2115c25a89251202336c6b189d911f623fc0968ac31a7a34a437389f7132a32c43b8884311e2227445d848d086e11c464d849d12f229643058ab71aa60abc0a5847b1971123669e8d290a02140c3d18507095d11ee05a852888e31dc43cb88bf167911966258aad0d1e2e0c2a580a9166a131c16588dd02122f0c590852b125a238c4808cdb1ac623ec47f812d158634f46948933193a1e0c65882a5037e0bf2152c49d0b8e0a9445d8d511aa622340a583a1016a118e4dd83b587f61292152c5c715862ab433483fb0c161a3405a4109925a238c495867108ae240466d8d6313b223ec47f812d13c61914329817901820a941da8801100a24cc64e8cb10d8e04241b884891126206445f86f911520de417889710df61c0a084c47718962ab43478b830a9602a459a84c70596237462f88eb0f062e2c49688e3125619c45618d3d172e15945d0849d0b8e118c6a88d5314ce22241d085530a2229044dd87fb12f22d1428e810888c711dc6258aad0d1e2e0c2a580a9166a131c16588dd18be23ac3c18565093a171c363892b08ae34f469484650c161d64452889512f21d3c2d38bdb08f50ed6152847718962ab43478b830a9602a459a84c70596237449688e313c6317c4758655171624ac33884571202336c6b189d911f623fc0968d3d1a52140428182a70a0e32c41da898b0ee2210c5a584d1064a2aac5bc88f10c1625e424e8c9b0f4622721dac92b125a238c33886530caa0a9423183b50d8e32c447d88ff08ae140c28382a70d4611dc6258aad0d1e2e0c2a580a9166a131c16588dd13c6317c47580c102f2240466d8d63025a34f46948933193a1e0c23283710912224c45f884104460bdc4b7446597062ab42638b8b15862e5c2b28ba1093a171c334860b07f625e4300861d0ff61ff45a244639256115c5e642a5925a238c13980c102f2194c495867108ae23ec47f812d0dce206445481e3100220142c486f90de224cc41087e505e2169c38186d1167a1cbc5ed82a50fe6108c43587d300620bea0f1c92d025a238c0bc86e710321b9432a892b0ce2115c2808463091a27dc0f144639256115c32a8671054e140c280812d103222a4060890112661e3445f87e504ff0854363846308ca09fc24c87870a490b865618aad0d1e2e0c05482cb151215bc03889c5160507260e482e086132b2c65240b597062cd42638b8b1256079423880b482e334a42e388bb1a7a0c246528979197205c2115cd29004600843bb860c816b185c5088b83173e185c311830480f324cc1f2814106de0ecc26c86af0bb61a04459810b141a12cc2b98a8f009a1a5c3038425083a01e405a8b2304551b0649a891715251a166588d3d1972173434242bd926a0f1c0bc82bc88f32eb45d787fd147e189423c456f8d1e2e0c05482cb151215bc038402f961e00ba2b2cb831586040c5c58b9717422ab434780a905962e2455185650ff50c465c18ac302062e2c5d08aad0622185c57f800515ca2cbc3fd469f8ae60f42192cb83167e19aa188c10317162ab45d0861715fe27142d5426384c624ca037cca500dd04560968963057e24d2035c9cf00d60452131c0fb052a0c42037cd2911e622ec69e82630d3e0c94416406b80de01ac0f941bf825a24041b081be82bf0e840af402f95862ab45a28565005d1ade3b888488d6b24cc14b83470b2e21522a5c0a90b5d052e56c8ad71066152c0a5419f84ba19c40cf403b87ca0974338803a83332b6c0cc46a9993a34a414e8d53111a0e844dd88f311761a7e6948ad5107a05c652c8a1f156e34c448689c902e11a1e6258c530d0e0f52346c60112f11a1e6258c5314e90c2669e8d29198a331c52688430fb626f464e8308845f0afc11742bd857a2062084c685149a0422342cd2914b22adc45d860b055e075c4de422f818208ba33fc3d50cd119e61b088610f1919a62e3860b0abe26844bc416d82da093c50c42458cd2091210cc2190fd1183658a860c886b2e0c55684d1161e10d2335cb8917362a8a257c4af0c15198646b8ad0827b04f409682628663))))) (q (q (q (ReplayFast.packedGroup 6 0x12240478053008a043c01186c70f3a0e4c46f404f805624b4499816502120f840a08b97024a04bc09283f911c6176c1b083c700ae0dbc0b283e102820f9450b89390b02026402782a106e2063c34c886100d61e72097cb37128a0fe45e183f3025324cc015836f125a0afc1b888611ac632741708b2118960c445e98c53155a1a3c5c1854b11ba14ac3c1810911c6176c547836104b626dc5618d3d1a522fa466d833b06822d2c3d9843514560a72092c8e3057e28341b0836f06e221843c5402b925a238c5f48cdb1962312c556868f1706152c0548b35098e0b2c46e892b1ac624cc64e8109158634f423b8d290bb604bc1b88489112600ac26f88810d2e2d2c3fa857309a21b4c09288e3086e09dc02b8361075e04341d3820c824b317c4758783024a0fe41f983f117862c8431d849d04323542092c81902fa2152015c92d025e0dc449984891126238c2ed8be919b632c46258aad0d1e2e0c2a580a9166a131c16588dd1256358c64e8109158634f423b8d29122e2d2c268802b04ee015c1e38361041a0434044c0bf10a900ae62f88eb0f0600ac1fc83f307e22f0c590863b093a354410c8d528057336c3638d63125619c464e8933103222a40158abb0956202c4b982eb0a1615da015c47718962ab43478b830a9602a459a84c70596237462f88eb0f061344015892b158634f469481e5093a171c0b8812508ee312c556868f1706152c0548b35098e0b2c46e8c5f11d61e0c4958ac3125a171c0b883fb037a292c0948089016a15640608bc2824b22ec1fd8ad9045226fc09242198faa05c41cf812b1116104c1fd41e58d1e2e0c0548b35098e0b2c5c5892b064a2e241828a4b03c906f65618d3d1a522ab418289bd04521a34305412f925a238c2ed8be919b61b1c6588c4b155a1a3c5c1854b01522cd426382cb11ba24ac6b18c9d126604245cb85650a561e0c09784df09ba22045a587890d2e079c3fa85730bbe265424188a7114a06f422784370bb62fa4338845700ae0d841d787430e761d1c394810d15662cc425b880b0cfa1edc301871307da0aa444d859f08460fdc23e41bd893a05c41fd831100422f0c321828a825f32746258aad0d1e2e0c2a580a9166a131c16588dd0aca14ac3c18b97125a238c5f48cdb1962358c0848d3d169604bc084892d11c624ac33889e3027b00a416085930f5d04be24e85c702e20fec188802f00422f0c441842b07f208ac0e241258b7a08b2010cb35155a13445c184c717162e844958ac3005e220c2de8305160a008419c8b44805f2ab42688b83098e2e2c5d0802e821304944218cb10ee624b44718109022a317c09683b302ca05044808cdb1ac623ec47f8d3d08ee312c6948aad0d1e2e0c2a580a9125e176424b8b4b00ee0b2c46e88eb025e1dcc2ec849702ca276447d812d143618dc3fa85730bbe265436981bd05722062097c2ff043204bc163887f011e2f0c64d862a825f2e5c23b892d11c6042408a8c5f18962ab43478b830a9602a409285d9169601dc16588dd11d61dcc24b892f108632c4096814f076605944db81411202336c6b188fb11fe34f469482ff0dce0b1c13f8bc316422aac5bc88f1043204f43058c9b12f204bc3284245900a141c10c84930a0908662838309048a086217fc77310821cf417b85730af227dc20f8aa701f21baa15cc6e7057106f619784050b42126c29d889e827b240466d8d63027904be5e18805125a2e0c556868f06222cdc22b8671153604bc5a585f100ee11e45224125925a238c084811518be04b40a783b302ca240466d8d6311f623fc5618d3d08ee312c6948aad0d1e2e0c2a58933193a0494400880b196206f4163808f172e0b8446e88eb0f0609fc5e18b21093a171c45d80fb1a7a2ab46a88d5314ce141c1d0888d14822b644dd807112f22e2c52c8ba1156e185c28e82ae837b1b1c49983e5029e0ecc0b2814111c6210416e897306e20bc41778861059a153445f840b11ca06840ea87bf11ce0ffc3ef832305fe2ca41c740fb8b8e2f0c1f2892d136e05045618d2917062ab4305866912f20fec662860101f601c45c58ba1037909fe060840284af327409e41bd96961612092cc9d126624b44718109022a317c09689b71202336c6b188fb11fe2b0c69e8477189634a4556868f1706152c6588257100e2f0c350812511d61b9c1638783011e2e5c1708b4b164201dc24e8b8b0b8e06f45d088bb1aa2354c1cf83a1161a16142314257996224b40848933193a238c08a8c5f025a0ecc0b281411202336c6b188fb11fe34f423b8c4b1a522ab43478b830a96095c3638933125a238c096814f02ca240431c80c104e6264c1528425058e2a7c410881908b216342808503054e09fa12bcbc30d4223ac3c181250dce0b1c0478b9705c22c8424e85c7117606f46a88d530a0e0e8444689bb12f229641848ab70a060abc3388cb9166e329418883fa837b171c561892d1a522e0c556860b0cd225e41fd8cc5198e180418887d100e22cdc5c584570d462e845bf4125993a11dc49688e30212045462f8aad0d1e2e0c2a58c4b0d4223ac3c186c7196224cc12d812d029e0ecc0b289b71202336c6b188fb11fe2b0c69e8d290152206442082dd078a0dc417b886102961e34038835d17160b2c5a58b210d922aac24e8b9f0b8e314c1fd867f194a1ecc34281bd04ae) (q (ReplayFast.packedGroup 6 0xe1c3c185c7066209141014045926a0112092c2e305a10116496802b0dde04945f4892b0ce2115c0af8045096a1dcc492804f09be0b02022c92d00561bbc0928be902be0ad44998297068e165c1b7837110aa21840658425008a01440bf83a302861e24506414382e224cc14b83e5076224ac5da80830ce21acc492841f0cbe025c15084211142050c131417f8d8e0ec454988bf0a7a21043c48a8f05ee17942f389f712e105c62f387871101057e36382b5076203040bc89e307f2210417b837102be274431788bf0f122a3c21289710dc21aca0afc93310cd0496556868f170602a459a84c705961bbc4958ac308ee00ac4968d29025a240447f88fb13b2053c49a8d6319b60dc44308369056a34f409280630ee2317c0af802b0dde24d415a892d06e204b40a78861125604943b88063100a26b44ec867108ae05e432a81e31082140415386c705ee22744b885790f2a20843a68b6f00b225fa0afcbc30f922c844758cb1108622745a5847109a2326c05a8783070e23c44bc88bb0c1629646a88d53156e222c1cf888d02960abc4e688c90bdd049649686ef005624d41b482b506e204b40a78861135a276447d89010ce2115c499853d024a1544240878d0f1205f441086c7059a1b4440c88410f7e21cc2c6854d081e088c10a88e50de613fc4748285093e0aaa05acaad016904f642c8854825f238c49a4129881a1b1207dc4db0fe100ae0158934816b02d452580fa80570da401540fb97062ab459a84c7171624ac5cf80fb03ba0c12092c3af037e1b02084c02103ba188c5a28b35155a08842d540fb97062ab459a84c7171624ac05a8509173d0266297805280f334a465885c71176312c6298d3d025a04541fd8ca50cfe1a1465c8d511aa629342e68519111a12a2029c45f0f89013626c867112462a6c3598834805724dc015804d0f1203ca026c935126e24b447185db00561a0426c8d3d189634a4556868f1706152c0548d6301e621443618be90a1e1e1c4998c9d19b60f945a5807717160b2c46e8053025a0fe44d283f305d2245c1468bc304ba24ac59b8b21046205044db83b306de1344295804d033e0dc45cf8783105a01e41c286190436099c18184210f760e641c7405390a224cc0798787125a238c28784b317d21b0c2ed868101320dc408c89731016014c40f86c709661edc07987870a1e1b0c2ed84d90ce2248c4928abb083e1fd44ca864a80a724ac1d980528133207c36387b705ea2d3c303816713ee0b6423084d70b5205fc549402b926e00ac49a4085828206ec0af404f8d661e9a015c92d11c604240158862805f19f4217402b821224b4471847718962ab43478b830a9602a44998c9d07ca00ac0a089b707c205941b7802f086e201c2708bc319b61a84027827706e21224047867300a2011465886c71ac6021462f88eb0f0603ec36381650322160c241857505f616340dc408584ee05941e38691021e008c3ce806f872611ba027cc9d155a1a3c5c1854b189600ac49688e3005e201c5e186a1172e0b84590852b0f06137c26e81090bb622442708cdb139605941f089b7028224cc1f28ac30f5e2ed46b18b4b0fea15cc03b840b09061b4c5c588a7114a01bc49688e3005e137c08487af0ae6120c21485db009e0fcc4d28a8f172e00ac4038bc309c20dbc0b283e10282099c39d87291016021422b88a10b421c4a042cb37128a04a2037cc5f093a026459b845703ce22841f3844f132a168433e883710121b3c1f5829910660e3c04b86c90a720e7c5878b9f0cde2ad41fd806e809f3274015892d11c600bc4038bc3172e0b845908933075e127408484df0bb622442708cdb139605941f089b70f5e2ed46b180990fea15cc59b840b11420f9c24186d308ae168413e86830cfa2294420883710121b9c389875b085a20b412b402f926600ac1b7892d02ca04244db8c9d11c634f423b8c4b155a1a3c5c1854b0152013c62f802f10fe0dc4244808f17862184339842500a201143508cb111d62fa4363878319b6358c07d8be919b611dc62f8aad0d1e2e0c2a58c4b17861a844758783125a09dc0a083e51a5202a43388029032a1a5c30c821b07ea021458a8abd0a9210b447888bb121216b426085a31072356c55b8a5912f2127459082cb169601da07dcb37098e2e2c1658b21093a05c41fd8ba50311014e0b2836f011e01141b884890ce6224c430827702820f94420878d090618a43f282fb0376063410d879c805f32740278053166e159424e892d11c62e5c0848be919b600bc1fc80fa805f24b44718be919b632740278053166e159424e8b97021203ec49688e317d2336c59b85650056050408483e102ca251464e847718be312c556868f1706152c5cb82e111ba23ac3c1893306de096c4db8d3d1a520a941ae836316961ecc0178d63070903ee5e18d630133327418883fb08ee317c6258aad0d1e2e0c2a5892d05c22374475878300d732c40b84053925a0424471867100a60fe409e4053925a238c5f48cdb172e2e0c556868f02122d2c03b8b8b1742358c50b8c9d08ee013c62f8c4b0a960b8446e88eb0f0624cc015836f07c226dc5618d3d1962014c0b280c113260b1c54f80511082061c2ba873c80a72f0c590849d01f605c46a88d5307f60e7c2c2404f926600ac1b7892d02ca0f840a083e500ae0f1c027827706e2) (ReplayFast.packedGroup 6 0x2f0c4058a4702220fec0a3886f087d02160c58c5f18962ab43478021166e131c5bd85af125624b44db8b4b09a22c4c55f88dd08ee23ac37787f7046a32743c18d63126e05fc69e8cdb064a12741158cb1046a327424e8d6302fe34f449689b702ca336c0a18489178606d44b088a907f6051c2418629194a15d465c80850e0108ae5cb816d0456093c5e1425d846a24ca12bc55502fe120c31485730d1227dc5188ace849f03041398ba883cb24dc3b881e504c90916590850d10fe2f0a0f6c16503da206211ac9370cc1062e010892b02af24b415f8962825f24dc0b884ac80432ab4347892d169601dc5bd80211786336c377893706d234f409789b70bb6175c52d8c9d02ae1aac0bf8a1b1ac608d449b86ef00420da409786ab0bae286c0c588fb11fe04b42ed8a5b126619c40dd88a9091206d211acb97177a05b4590849d045608c601681b884572b0c64e8aad0d1e2dec2d78c4b0d42317c23b88eb0f0632c45c18b8b1742057c1fd8147194a32e43168635143d06ee36384570c52120c5e4887710f21a242fc86b10a06166433b8808836b24b40b281b482af24dc2ed8a5b1266175c4968165057e0f1c0ab81bb00022ed409683ab0cf2064c0488a2e837724b41e381650ce224dc50d818b025a0eac0c98447145e09f42ba86b10bc224920abc92d04ee059449b82bf00ae111c36388df032615d42b68869126e1aac4208747143604b40b881ba825f2d2c5568b3509a20da469e8cb10d1e24b403b8b7b0b5e312c0108bc30d422264377867108ae336c49b847705461aac1158c9d02ae358c5618b83016a0b2c6298b210cf604bc2958b790366051c1fd8ca5045f32e408441b3926e1aac2eb8a1b0bb6115c33881990d8e22640d98787090e131429285790e6e1cfa116c85b0d9d06ce35588990ce2115c4878561143606ec4fb87470e5606cc314422b91321aac067c923019d08a62b485db0d5624b433884570aaa249417c86b1038600d451781c591c217520c7c9370bb61c720c5c9370bb629842564147993a0fec6528189030e29642908146821332745568a1f031a33146638a4d0c02148c21c81c50a29033e35980ce804324b4060827314e6093c49b86ef125a062c3fb8d630c4234f41518933031e2b0c3558cb1193a11dc62f8aad0d1e2d2c03b8b7b0b5e2264338845719b6312c59a819909a20f5c55f88dd11d61e0c0ab8b8300421bbc49680c104e629cc2448223115218a4429884d0c922922010cb970aca2e8424e8109030e00841fd8527194a32e40c68a1f0a4618044dd8871118e1d9a0abc61f02ae072a111c17907f206d61b88bd0833f122c0cf410997062b0c5a58109125900865a5892d12f206246628cc7194a1f6c01083fa831f24dc49686ab018209cc5398179113219c422b8923103e1acc36381670efa0b6c2ba818f036a284a0c5c3f9045e2bca0a3c621165a051c096818a84431e1434e86968437171c55686690c162d544bc8ab5198a331c52686010eea203210ccaab16b2061c334860b094625e46338a4d0afe314a10accdb030e22ec0c4855f14b235446a98ab7111a0abc25e4203943e106c0c641e58cda24fc02141e38b8a183c2b889e083bb171430884ab00ae2e9a0dec0870c3506ee49288e1083d06e62aa8b490357249420f89f71505067e35589f0833324ac0eb81c7140e226417641958eaa15e43d289f28133114c04c41918d922302037c92d04ee015c363806e8223114c13c82351331001600285c5022203d42a183490845063641e8902831312f42e641879962171a0bfc87d15c105b640f84b30d8e1edc34085db0d5e0ab45c08ae90a3d057e5618b83155a134a0a1c24f018209c2067c16705b61df201dc03b126d001e3d98007019d04be5c68adc817324c405c8948811b208459e404d8b1610f2022c7910d4900ee015804d077e050401d8045125a24d40b2808d09b204bc4028773103e1dc459e804f09ae112c35b87a70f2a18cc0cc412f925a00ac02680fb926a228c35a408d926a24c41fc816c80e3207c3c2863c809b0134495803b008a00ac49a83f91262136401487f71256248c34b881f0ce2136422b81670d8e2cf43708ac90e0e1c243498b870dba0bb437e886c809b00ec022802b125a03ec495812f09b219c4491804d126a1b1c40f82b50762278c16488a914760bdc318845f0db21dc43c484e9126501360388773009900ee015892d025a01140a1871911521fdc49a837102ca053c52883bf0282207c36382f70e7a18a431882d508c2117c0af890111f6276436c87710f121e143c3869712661f045a783e5052e14f401d838f158e0234248416d926a0dc40b28719029e24c40af824f091e06ac313415f926a0ad4498816d091e27a44d44143808a00ac49686ef1256248c33889d909b2115c09680710a5a1dc43b98af1096a0b5c0b38497132901f6471892c80e324d4363881f056a0ec40a7892b08ae24cc1f28297068e165c06589e710820b7417b873d0c62117c36c87890d2e01f416d4045926a24b4015804511461ad43778867125a00ac02288a3077e26dc0a086ef158611dc6948aad0d1e2e0c054812d120223fc47d8415022a053c49a8d630fee0dc4454898d074a317c35a8d3d0c5e09fc65887730d8e28ec64d8bc310860bdc39e814b169601c43648b8b05961f24192896111d6))) (q (q (ReplayFast.packedGroup 6 0xd423b8c5f126e1bbc010802b0ba2336c6258aad0d1e24b45a5807716f616bc0bd89b702c6136426e880715862f0c35088eb0322190454c8c9d0f060124496817b0dde0084015893703221fdc2e88a9912661b1c016812d011101265de894d130a2c84555849d00f2291c58984d10d922cdc56c83bd08ae2d24279804880f31fdc64e8d6300f10866432880f04dd012650d89f70091064601a847718be2ab4347892d169601dc5bd85af189605ec3778163100e2f0c35088eb004200ac4b28c9d0f0626dc26f836d166e13445898abf1642127449b87af0ae6174444888cf11aa358c26c8ac319b60da43fa84830802229c288806a82c724b40bd89b700422ab43478b4b00ee2dec2d7802b0dde00d423b8c5f1a52336c49b8c4b0fee079464e8163025a23fc47d8d6304322ef446e88eb0f0606444968163025a08aa0c8cbc316422aac24e82230dde24b449b81e5193a2ab43478b4b00ee2dec5de8b21093a11dc62f8c4b0b5e237447587830d8e00b469e81b900861e1437086b90abe0b341078ca5119e2b0c1fd81ed0322291a111cb3709a22c4c5238078843f24dc22b81b90f0a1b8435c82cd0e9a15f421188cf114a203c120847d0a8a250a10cc6ef02c604b410c4163804200ac377892d126e1fdc0f28c9d126600b469e817b136e2ab43478b4b00ee2dec2d7803508ee317c2e8866d1a52336c6258d63041a2cdc2688b13157e237412288eb093a1e0c10f83f907e60fc41748bc316762b0c0b1847718be312c556868f00ee2dec2d789b70dde00ac016820d166e13445898abf11ba23ac3c18d631aa21f54095806b88320fec0354163853a32941fd841914962cbc52383e502820ecc2fd808f02c61e7434c421f8dde0084015892d0fee079464e803508ee317c6258aad0d1e2d2c03b8b7b0b5e05ec4db802d041a2cdc2688b13157e237447587830c2a091424e8d631a7a34a466d821f172e2e84111892d0457093c0bd422397862cec30b8ac307f632942b18d511aa62f54354421f8dde0866010802b125a1fdc0f2817b005a24cc363808989120222106c93706da05640dc408982ca02241b8858d17a105ee010802b0dde24dc2e8892b02f604b41fc837c82f72d2c5568b3509a224ac347892d00ee2dec2d7802100561bbc01a847718be24dc6948cdb18960da43638b491ac6083426c84dd09be286c56189f706da1a5c3b98ac90d4e0f5c47f88fb0caa131464e8abf1786233c46e8b2103da23ac3c189370ee6327424e8187117634f459a892b08ee317c6258aad196205ec6a88d53073e2c341d089cd137610641da420d926e1bbc01a892b06d2358c010802b169224b4363802d1a7a18545a58aad166a1344347807716f616bc23b8c5f0cda34a466d8c4b0aaa24fc0dc89f7193a05643c28ac90d4e0db426288ff11f6233c0218087157e2374475878303da08341078ac30892138c24e821912560084015893f193a00d424e892d0dde0da40168937037205641b688ff11f6010c6b18d3d169611dc62f8d2919b6312c10f892b004200ac49f893306d234f4377892d005a24dc0dc815906da23fc47d80431ac6336c69481870c1609dc0608a73196225e46628cc7144a0c84244824d04a62624111421f978605ea10cc55f172e32944068b4507f5083e363866d03c606560ca821e841b2d745af85b901b216fc4048aba83db144441988a50ed5021e55683d716262b0c04380d882f724dc6588071158602ee0c3860b166a24ac5568979198a331c30087db0431010e22b866d1aa2354c28383fd111a222c51885790b6e108a01ac361057e24dc3778021005617443368cdb18962ab4347892d1696010c1e38057036a01dc4998c9d15862dec08885af17861a8401a8165022a26dc4b183f307e2001421b84df1ac61fdc69e86c706da224454787af166e23544b6857309a221b44348b13157e2c84295878302f62e5c0ee80f5148e10cc6298bd30986052c5aa4035925a0afc1b086ef004200ac3368043126604441e389370ba224ac0f6812d037e0ebc2dd8a93017612fc0658035000206e20f6c6ef004200ac3368043057e0d844998111036f24ac1d4414b96ee229c0a5417b925a09dc106810c800b24b449b811502ca0afc1b0866d008624cc08881b500ae0f1c2e88ae702f609f436d837106de2a3c4308ab30d22043440588bd041e00120dac4d90cda24dc2e8868105d2101a021c937125a018c3b8804304c900a649b85d1025a00a20c5c937005300a451a84e6828709cc539411187f203043c6410991a2225c5344085996229fc33f40218dde0214096872318962ab43478021166e131c5bd892b125a26dc5a584d116262afc04283f917862c8408889370dde04b45068771193a12742d788dd0a561e0c6b18cb119b62e0c4b083fb194a32e43fb8d3d028e05fc0848a1f1586143c4374111810a24dc377812d0fee176c3638891109a216c42b887303621cec30240858dde24dc04284dd09be176c3558a1b0fee1fd42b9884d10a606dc44840858dde09740c58c5f18962ab43478021166e131c5bd85af125624b44db8b4b09a22c4c55f88dd08ee23ac0b286ef126e1fdc69e823502fe358c64e8783010a00b45a18723048a1e2447f88fb093a095c454811103da24b2088c14f10320dc41c586e7058e224c377866d193a32c466d827f0b2e) (ReplayFast.packedGroup 6 0x2b0c0f7871b17c900ce6948214806324d43778009125a1fdc01686c7005e24ac1d9893717d200840a781d903b60a9444982d3059100be002847718be312c0048615155a1a3c5cb85b1125a2d2c03b8b7b177a237447589370dde00840ef8935005e2cd40cf8d2900662f0c5908aab16f200c426e806511fe23ec32083691a7a00b43638b490a7e01bc4fb8d5314ce1d3410c87508063001423b8c5f1896002430a8aad0d1e2e5c2d8892d169601dc5bd8bbd11ba23ac0198bc316422aac5bc86ef126e24d4017819f1a522cd42688be919b607941ed8d63193a127403288fb0062291c1fd8ca50fee34f401680430abd01be0028009155a134437784d915860f5c5238c4b18a6358c49b8be919b60212018c6ef001200840ef8aad16260f5c0438b5d16be2b0c05580310d02184c5c040658dde002401081df06f900ce3778009042624b449b86ef000a002401081df006500be017892d136e001423b8c5f1896002430a8aad0d1e2e5c2d88b4b00ee2dec5de88dd11d61bbc49b8be919b600840ef806517862c845558b7900de136426e84df15862d241b68a1b13ee1a5c3208a990d72261464e8833093a1b245f1807880df001423b8c5f1896002430a8aad0d1e2e5c2d8892d169601dc5bd8bbd11ba23ac0328bc316422aac5bc802f1a5226dc377893717d2336c2aa81e507b6358c3fb8c9d1a7a00b424e86c7169206e410689f70f0a23ec10786b9098a010c56188cf0abe07b465286c907bd019649689370dde0014004802103be201c019c7f7005a2d240dc820d02b2191447f88fb0b66261429f821e805f24dc00486ef00421aac2b4802f0ad219b44968937126a01cc35581df0466201c2aa892501fe070c118892d07861bdc5178059038900be0c788ff005e193c2ef8a1a805f1bbc0028935021224b4004802f11520f0c0168256805f19b4496893500e608a2002c0050053002401081df1531001649a8009006624c401081df125a0f1c002802f12560194096806f06c2015c13b8029086e043410283a708dd01be49884d90315019649680f9057e24cc0108a9301260dbc33c402f800a24b41e380f9057e24cc01081df06a6059408a815707e60fc45478a8d012a0dbc02b827700de099c13a88df0f76081c0ff839d07de0f8c18f810e800b00cc0048931005e04b40db802f07e20fcc49b812d193a00cc5e18c4b155a1a3c4968b4b00ee2dec2d786a1177a2c842958783126200240da805706c22b0c5cb83c701f2336c499802103be05944db800503ba10dc26f8d630fee34f454787af11221b1c07a836d12da15cc46a8b37086621a443684d11626291c6298bd30986052c413402f993a00cc5e18c4b155a1a3c4968b4b00ee2dec2d786a1177a2c842958783126200bc00481b506c22b0c30a8b970cda03e466d8d29057e24dc499802103be0ebc4b1878d07b624ac59a80651ac62a4c360845709a2246c06588fb07ae19f41b58a47196234f46298bd307fa086a07cc93717d202d6498803393c624b2017c92d001200bc01981150e4500ce0cf8936805f278c49840098042077c00486ef135d002649a86ef001224dc01d86ab0042077c3fb802f025a298444888cb10ae216c42687f50c520cfc50d87af13ee22943d5844b10121c42017c0f908ee317c556868f1706152c625800917861a8447580a90dde24b45a5807705962c845558b7900761fdc11a8c9d093a061c6b18d3d005e26dc5c58cdb016a00245e18aad0d1e2e0c05486ef01f224b45a5807705962c8401d87f7046a327424e893702fe358c69e802f136e11dc62f854b18961a844758aab16f22e2c355810919b600840ef84570ce222642eb8a1b025e23fc01989370966207c49186fe80672b0c01986ef126e00840ef803b0d5600243fb85d7143604bc47f8671125a00bc0b2810903a608240e881bb112622a44208193145d00ce5cb8ba102be0fec65280350a4600cc454887b0c5220cc43b88790d121b242648503156a1ff440440339266059440c809507161b9c16380e90066153c1e440b5966e13444b083fb194a062452c8521016a05fc6b18d3d0a1e21bc30484bc816b2b0c083402f81f2317c556868f1706312c0048bc301521bbc4968b4b00ee0b2c5908aab007624ac59a82a309a2358c64e830b0fee34f40178ac3016a041e64e80f907f6329423b8c5f155a1a3c5c1854b189600245e186a111d602a4496807705962c845558b7919b600ec658822f028d03e6377803b0042077c3fb80f9025a2984448885b109a215c3fa81b113ee181207cc03b0dde1fdc49a82bf01f2258c49640f9836624aa067c7f71a7900be49b86ab1256115c3388899019d002601081d903b624d4449803b0dde058c49689370d56042411d8239020e08d4363817f1266044445f818d0f121e1c37c817b11520b4c24186290f8215cc43b887914361a5c4fb844b01f20de44b78757005e0a9c0048674831b008401d86ef047208ec0ec81db126a224c0838235126622fc496817f0d8e265c292857902f622a40d6837882f71bbc010823703b224d40ed889304762062083c0210dde00ec0ec81db126a224c11a8933125a0304139817907f21e341c88051020e21141ba416383b608ec0ec82bd1259022642682dc8043008449a4049815606f201acc9d031a051a010c6ef004200ae5f489368043)) (q (ReplayFast.packedGroup 6 0x283423940af8d8e145c4cb8821022100560068015015d020e5ec80828137297c49b40218042002200fc023003e006c12c813b02ca026c0f940b9935204e420e40b5977a2c8204ec933051e29f204cc12d12022b02041cb8317121afc335404398be010a03dc5b10b5e18545c180a8808f029c03d4043989623ac0ac403b96c20264561403392560ecc234402d801200ea010c163008e24c2004c009126627d2004c93506d2008449a800501720ad400483f90052012401980c3125900260028009052e24d41d88937068e008421b82b51262174454c8033025a010c4bb8891151e17242bd8083104224b401680b51152165c0f88263071e0e9c04e8854816b02d4267409d813a2f72004c937004210dc49a8005001224dc0108437017224d40028b430a262872004c9310011008605f89f48013002401040bf925a02e405f8931000a24d41fc82b5021224ca05fc9370ba22a5c3fb8935017e04b41fc80ff126e174451a836c81ff24ac002892d01f502fe4998033925a001449a83b101720d1c15a897305de0bc402480b50d8e00b40ad80cb017e210401988bf0e96051205cc0ff0d960f4c496893506e20dbc05c40ff92620f4a05ac0b5126e17444d780ff126e001449a82b106c206444bb85c905f906460028935056204b402483710cf103fe49b800512661dc457b823d125902ee04980ff0175063e1b289a716b106360b18931008e24b20c5c4cd025a13020c3cbaf162d05fe3c0817e830b208440a8b1a82b3270c23b81a5093a25e40ac417f8f12259a055cb89097202aa0b1c163125905ee4e2886e82e714dc1a8417196c20432055c935117602aa0b1c93507f205e4023844482bf11dc64e8b09062d05762bb89d082b7215449a40ab956e17b40554027804e19ca087c0cf021d056652c8b0702b1052e0428cb912f222ec50f85190bba052a055c093015611fa0a5c15702961962087cb2d121a023c08784c082b332e450f852102ad052e276814a82af2cb4486808f099a043e2d180930176043c490414b811e024c33141478c2e1afc086412f94da024a095ca59156e024a087c6211a51002e250800a821b2f645ce4109809200a40b940f592f2062442180f4820f265c1db40f998be2c2c07c40c7856e031a039c84300e503fe1ca8d3d124103e623b814881eb327458340c5801a159a05bc92d16c602da05dcd5d168d02ae6ad85a48127356c5a3408f9ac616b2043cb790b8d02163c185c680f32de4478407796f223ca039c8ef11e501be4178ca6809f013c49b406b82e224da032c18502b9012600882b2808704b4546403589d6191a018c7c90c8d00be3e1880f0ffe0b9a014c0c50901008649b85cb0a3500263c4878113a100163778009125a1fdc0168005025a2594010823b03be00bc0188277126624d436382090416078c1be892b125a023c05f805110b20b4c0d7400580523274002847718be312c556868f125a2d2c03b8b7b0b5e00c401a892b137e2cd42688b13157e2374475802f0042073c5e18b2115562de43778937001219b43fb8457033234a469e8d63038e075c3f48be919b612740f18ac3196202ea01ac92d004200bc0188935076605940a78033058e1e62019c84105ed00c649b80090dde00c44998a370ee6174a018c6ef001200840ef8935006608ec0968035000a11dc62f8aad0d1e24b45a5807716f616bc62586ef0042077c49a803304762f0c35088eb001204b44b28c9d0f06144c017827717d2336c4db81650fee00b401886e51ac60e8c44883570086002446786ef025a008411d80050d8e077c26c805b061e22c445288090092110a021cac304f61b244608abf164212741b6804280631bbc004892d0042001401789350066144c09682770fee00b40b289b708ee317c556868f169601dc5bd85af189608ec5e186a111d6259464e878317d2336c0188ac31ac60e8c1ab827b0d92230455f8b21093a010c1ec836c80872cdc035403592560df2019c02f004200cc16382c50f3100ce3778009125a0da401686ef17d21b1c0178021012a0dbc430858d103205f43cc4031800a1b1c00486ef0cda13640ca402f801200840ef815b126a00143778937005e0fc41f98aad0d1e24b45a5807716f62ef4010823b17862c84004812d12ca327424e847718be312c30a8b970b622374475878316762b0c5f48cdb0752358c4958b37136e1fdc2688d3d1626144c5238d2907f6329414e8d510faa1aa4095865a805f24d4002847718be312c0048615155a1a3c5cb85b1125a2d2c03b8b7b177a2374475802f166e134449589b7162614345558b7900622f0c52383fb18a60f540c386ef126e2fa466d802103be00cc26c84df1ac62b0c54c8c9d194a062452c8521006a24dc39181cb0c9e1bd201acd290fee34f42af8d511aa60e84586827b0952196c41e4033800a11dc62f8c4b00121854556868f172e16c44968b4b00ee2dec5de88dd11d600bc59b84d1125626dc589850d15562de40188bc3148e0fec62983d50dde24dc5f481e51ac6327465287f71a7a00cc3778005001224b40108031005e24ac3fb802d1a7a0ecc5a58aad166e13443478077136e2c4c5e18a4707f624dc0f28c9d194a358c1ed81651896317c5bd8bbd0a1a2aac62983d508ee18545cb85b111ba23ac5bc8be919b6042401a825702fe148c42086e7041e) (ReplayFast.packedGroup 6 0x5b407c816b030a2b0c3208bb702c605142f982cb12a21f244b485791642010c22a870f0c2e225452040f982a224da00ecd511aa62c541d0801c80ef336c07c8077117624240478093156e296456641f194a6277205dcd290bba197405d808e83df210c56641ed996201e2025c14104b229ec180401d803a09dc053855700950756421854682bb326c0ae41a3834600b20e3c9350387031442a41b79972080a043c14901e901e603c808710860d62097c909025d021664e8cb10109062e5c18ae50d5a11b204ec93305d602720b9c7c90c7d05a620b84f88027185c5a28bc300262c3a09bc92b04b204dc0b4412f825e023a095c8bb121204aa09ac1490616270c64e806318bd04ae095808e8263024c04740c9826a04c4064402f838e0684017408f8316023a014c0291255018605680608173002405c40ed836e03b449b407d84a21a2a027c2c700f901163638a530386013c42486ed0089014e40f86c703aa117c22a80c10c62014c452817281072e0c04140c184aa203c120406780ce029c016406780ce030449882eb04b9019e053802d03da003c033815a83db123c49885e903d9062e2d1818a83db2a94483893305d621820f2c8210fce0cda0b1cb4b125a00845c184a08013058c004418d831a0022005c00b126d030e061893682ff05fc49b41e3844224da0b6c16d126d06fe0df893680e301c449b41dd892e24da0ebc7f1126d074635589368397252c49b41c5925e24da02dc05b126d070e2778936837b177c49b40e781ce24da0ddc793126d06e63b98936836f2b1449b41b58bc224da0d9c657126d042e085893683631a5c49b41af8d6224da0cfc5cf126d06763c289368333233449b41958f0e24da0c9c8d3126d064647d8936830b23fc49b4177969605c20b7ca2301520b2c079847482cf029c0c2415d960e05620aac797011a1d72084c43d1679002e3b88a0b015604b449a892d02f2002c45488190211002e5a5892d02ba002a055c2350059002e4808935145218e4329864506ee09440108b8302f223ec47f812d04e629cc0ed81d90fee224c40c83c1078a002c49a82510c72194c322837704e629cc0ed8b6910a9002e6258d3d046a34a4363877110862e5c250800b196205b456180b70596254446e876102aa24d412f8cdb1042203c45f833719360d140d28007044e02aa0aac52502a9057649a80631259056665888431601054659e87c30f8e24c4073892502a2055606981ac82a324c445288a70cce250c33e86b081a72cf436385db0ea625c43ac857106ce034a0a2cb4b016d04ee363876c81fb003c00882c701f904e62c8859302cd03fe07f85e9126210dc07f81df07f20674496411b941e10e43df41118d6624da07fc7eb0fde2202078c54f013903a614c879f08cd011602287be8187240427780c2819305540a8826a81871dcc02740af8282113203ec16f016227ba01ec0a7007900a612c81650e620dea00ac93717d201f2009c92d01e202bc014812d0026032449b80af0166030c5ae8b5f136e24ac2de85b5005204b43228a791486125408d89a901d203ac19988210029004e00981df0c9a290a009c0ff015e02cc014812d16ba044452180130efe07640d38bd11269044649b8029025a032406189b712562d742dc811111f623fc09c81a702762b4209cc0af005204b412880b3136e24ac2de80c3126e03244918b5d16be16d412581390ef626ca09dcb5d16be16fc46689430ebe1a5440c881309761b9c4c54139926a07640ed8893005204b405782510166249c4db892b0b7a20643fb88a90d3d032649b80af04a200a40968273019203fe09c89348193090c322824704e624dc05780b3018626dc49585bd04a200a40968b5d124e092c064893503b2076c529889310321fdc42a88a9035210941e8857301fe1dcc24240c3936e24ac2de8b5f16ba16d40578251005204b44388933126a05e40598a29126e03c409d8273048629cc32281d903b6224c45f817f12b2266c02880c301b104ee05780b3005204b4326847281e303c449a40158966157452b4013815e00a40968013002904e60bc892c8223044449a411b82ee24b2088c11112562ae2088c0af005204b42de89bf125a044408d80f11259046e1e680b3163620845b489370f1207642a789691265044649680af04a202cc0a140f1815e00a404cc099126d02be0578935125a05e40028029025a279a057c92d04e602bc0788517126d03c655c892b0b7a00b448c80d9015e20543638935125a05e407886e7126e1e041c983cb0a8103c655c892b000a24d449681790b7a00b448c86c7005204b408840af8d8e2ae44958005005224d4016892d02f216f409682b5023624b41398937000a24d415a8ab9125624b40bc802d005204b406480f105120a1c4dc88e30182202c11a833512661e2405740f1805224d44968005056a1b1c016812d11c6030411a80f11265046e48c811187620b72078c8bf02b90326096865501921dfa014c029125903b654080f1129500a6014893480c3018419580a0817f0a5418a8312805303b40148937126602cc1fc80bf02fe042616382c50505031e3c08936805303b4499810905e200141fc82b5068e24dc3c08029018e056a084c8e3141903b60768a5301660fe405f40ed805a03b207fc30501b2046c35e83f48187178c1e740bf9102)))) (q (q (q (ReplayFast.packedGroup 6 0x4b42f480f9000a24c42f481d1113206ac22b8a1b0962065426584c509f608b207ccd29017603e464e81b90356286c56940f988ee06345c18cb1126200ac66d8bc3160e32e40ac814b02f60c5a048c0050d8e04b41a581e50afa05fc29289f6800300145e1808915862d8c498802b014e06fc0c68b8301522d2c05b8bbd164200c45cb8951125a1b1c0408c5f0696336c0328c4b1556000423b80031386024404b87f70fd2281c69e8d29010d033e3638cc5198e21bc3e887d910fa15c41dc82e510e902ae002834b0b2a264445f4095812a001204bc0050956180c16c80958f721edc5528594812300140448ac312620d2c05381bf031a2e0c040812d16962e5c05b89510002000c496806517862d8c0548bbd164200c43e4857110de0ca401fc477196200ac66d85e9007e010c3f481c51939000e00280b71786185c0a38b0516c22cd412c803c800300144988089125a06345c18ac3169602dc5e1845d0b7a06c40018001012204345b08b35133a2152048c005011224c401580a7037e11743b281a118be2f0c5618b63031a2e0c0548b4b016e2ef4590892d00ca312c555803119b6270c0488a4d137a1fdc69e80871a521314426885b0c521ce42b54091800a1d94498808900ca029c0df8bc315862d8c0c68b83015202dc5de8b210f9204b40678cb10056336c0218c9d012a025c1664001800a24c401580a7025a117400181a1002e000413e8059025a24b4065892d0da6206423780911125025e258879716dd019600280a3015500fe62f8b6b1962312c02189c3193a021c52d8d28802f00140088017058a2562001c00503620204096802b0696109c06282ef083e1b9c094400180b224c4044892d0d8e067c0da84b701f2000c22e81b1083e1b4c00082cd13ee27e403286c501f600141f4892d01020d2c05387970b0e0c1c03f85c101960c7418c8421007e09b404b40fb8f7e1d043fb848281f324c42f480f90aa60da434c40f9926206d42f4842301f2164c0f584bf0ce103e636381b1083e03e439a86b881f3041c36c86a50e7227aa044c9310bd22d3c07d80051262022407c893500560afc1a5812d156103ee0d9888f09c903e60b6893081570014096802b056a070a04ac5730372107a044c93310a1021e65881ed010e04aa024c579132900b6002809509e1001649a892d11c602ac002802d125603ea016c935125a238c024812d005a2ed42f4806b07f2175c14f4049926a24b44718005056a02ac4998347002a25cc55282cd00920bbc06586c70111005649a801481eb0524039407f926601fc56f4089805a24d400283b1011103be09c893681bf11c449b40dd916e24da03bcaab196201da037caf500dd030e0ae8932813f32c404f407380e6021204fc47701e901be03781b6809b317c625804c805324ac45e802880ef2e0c086804d938611dc0434045969602dc4958b37125a2d2c4db8170803f02ac54c89dd0095004e52980ab125a22a40c686c702a605340998127126a01a44ee80dd155e012c1c98397031a1f5423b8431046a34a449a8a5301562e5c2f480131152229c4968b4b039a0da4034889d135e34f40c98045075a054c0a68133028229dc00f80c3071d01164958b3500162f0c06f4013925a06345c18ac316c602a449a8235028a0b2c5cb89510d8e02ac091843114a60114077812d032206140268cdb039a24d41e08b9715862d8c0c68b83015216bc62f83ad0faa11dc2188d29108602ac410880f02ce29046258b89006a2aac0f688bb0026336c6588c5f126a05940bc817d02ea24ac5e18617026a270c4bc8a59017605645838c9b0a9e2aa2009c7f70756053c04f8d3d058e0a0c587801315d601da026c6d1167a04243e387c30cfa03e40b2892b0cce013434d85f70e7903e649a83c1075a0eac17b86e712e103be5298a0c81bb24d4496804514a60b340c983691a7a06344ee8069015608d46948b8315862d8c0548b4b016e0b2c0e688a70faa11dc218892b166a002c5b08bc3010603bc49681cd031a2e0c5618b4b016e2d845ec8b9d16c602a43e4893506d234f41b783710156294c42183ad08ee04cc09385e9141a26bc0968cdb01ae037406d867303a6122465881f503fa326c1c48043056a0492077cb9701bf06345c18ac316c602a405b82cb164200c44a88c5f023a210c5b08b0f173a2dac03b8ab5160a00bc5204045902a167402240c381de155a04fc153029a04cc561873d0aea2d2c5578b8e80d302ac03a893506e20dbc4d688551252032c2128063018606e4449893d02221e9c0b583ab078a2a7c06f81e5066e0d7449a800b1786039c0c68b8314a61b4425b8b3d0f861f2c62f86c7132e32c411a80ab04be030c66d8d2910860da416689dd1a7a1e5c64d809f14a62774363899705360e0c59a80691259027e04f8a5313ba002c5e186c7132e0a6c0c68b83021a03cc561892d169601a45c7409f925a01a459a8a23015205cc0d288bb05962c841b2897914b203e455b80a30cba21540478075013e024a07cccb1046a34a45298843093a25e452c8ab70cba023c0498007030a283204fcd510faa1ecc4de839b044a027a034ca53167a0b343cb8c9b0f221e3c49a83691a7a002c5e180e7031a2e0c3e186c7132e32c405580c319b606e423b884304b205044ce8855084e01d4134804b03e6077c4aa8069172e) (ReplayFast.packedGroup 6 0xa40008002805324c4017825d000a24c449a8033025a00a4000892b125a00b437286e100560d2c02e80a70a6226744ac8aa50852107c3638524806700a40008033008e24b2019c02d0dca24c42f48881071a00cc34081e3149d00ce0028c5f172e000459b8a2300f62f0c62586a108ee23ac01789310bd222045298c9d031a2e0c054846b177a2c8424e808515562a9401589330696026c0768081169624ac12c8cdb158600f40228b61196200ca016c005005e24c401b802d09b213dc56180d5008100b6002802f126217a40008029006e00b4440819d032a017c0028931178600040178029172e06345c1846b166e288c0548bbd164200dc016892b18be312c555847700622d2c12c802b19b6201440584fd1266042c0408cb103da2b0c01e8091008a2d84019cae5138601340af8a590065017e06a804115861a04085843b08b61f040b44041800a00dc23b8bc300022cdc511818d170602a42358bbd1642317c6258aab008a270c0a4803101ea2d2c5b0892b005e24c40148b97005a00ac2f4888104b2336c5298933193a0d2c0408529007a32c404f8cb9160a296418b80338a42043a016c92b125a00140198005126a00ac4ce812d031a17a44b98aa501d6227411a83e9138224cc016841c806f00144988935000224ac4968165005200ac1a78041026e0eec0cd8047025a064420a876f115206a448a805d006e18bc49980d3126d0176096882103ca019c19e4047800a24c449a892b02ca0eec020819b0bd200ac4408037800a2a94020834f04b2029c0238a5316e20cec45e893307e207e4148808107ba0b7a014c92d000a24c4017802900670d2c12e4029926a0b1c01989330cca24d4000892b0766001401b8931005624d4000892b006624cc12d808102ca033402f8ab306c607e42e183dd00520f8c186403780022972019c931005e17a452d402f800a2e5c0008b37144601ec4958931178634a4496816308d624d43fb8165177a34f459084eb04b227f401981a3189603842958089005e26940b68005125624b4010825902ca27f46258c5f155611dc0a08b83136e11ac5a58b37126200ac66d8bc315862d8402289c3029201cc45d803707ca07cc6588077010e29646a88d5302ae0e7c037403798be312c4e18477126200ac66d8c9b0a52062452c80c302ad00be0178005011224c4000892d126a24ac0b2803301ca0ecc0a0805f00ba033401b802b025a07941d581c7034e06a40b6808f126500be000892b125a24c449a8165005e24c42f487a7000a24b4000892b126224d40b283b30042050402f81c1006603940708259128a068c01b802b04be24cc1f281c706c607e419680bf01c501be0c5806e811f045c0804089800224b40018934805f001449583b30056050401980cd01ca2acc19b8aa51731000e0028931005624ac2f48115008624cc5478532800302245618b97125a00845c1800112a20512000c931000224cc2f48a5b000624b40108b831786185c3118a11060a2e745d78bad0c4a02245618931000224cc49a87fd011e06140c885e916962d8459a81a30fee2c14228803f100a17640178943114a1a8c0d6408f800224cc021c93110cd000e0c6892d000224cc49885e9011224d4001803f0fee018c5618b63170602a40b58b9701122b0c5b1807b1786312c35084771a7a000464d8933126200ac66d8cb11086051405a8042807f00140b283b3028209641a782b514a601044ff8907008e22f41498b3301ee0e3c1f4889c80072d2c0448ac3166a040c5b087f71a7a24c40008933170624d40318bc301122b0c5b180a90062326c5de8b21070e075462f802b19b617a452d8d29117634a449880011266326c0158cdb17862e5c0e281ef14b202ec55b81590cba0c9c04780930fd226f42de8a111039000649a800512620d2c2f48001000629844408aa5033a249401f88990136072c14c84570d9e13f416084f6812300142f48881154a03b404d403f800a24c41a58001010217a44408a53154a2042001c005000224c401580a70bd2000c15a892d01460dc41aa8a5302aa1352001cb9701122b0c5b1807b1786312c3508001031a2e0c0548003177a2c842958951007d01960ca8524807f001422b847718960f946948081126200ac658834b19b617a45e1809b00d62a3c3d38bb5124a12b42998595061a03a464e845b09ee317c24e867d0d061b3c042889b112a22ec30e844112f2296405d86c7143e1edc65c85f5030e2c1a001cac302890006044893115860004032892c8003051449880010b22000c2ad81bc800700140448931014e06fc0c68b8317862b0c5b180a900622ef459087c9172e25440018d29025a000421480ab06961b1c2b98097007e01e65298ad10f2e2cf201fcc9d06521274498802b19b611dc6588c5f18962aac03c88bb178600fc30b8a11118e26f44dd812e807f317c6258aab08ee32c44e18043010e293454240039262175c000c00501122b0c5b189310056029c0df818d170602a40408c5f030a06440968cb10696336c5e18b97125a2d2c05b8bbd12a21f240188b21000201946258477155601e41b48d3d0006001449880a7037e04b4000875b01221b9c2be83710155000e001803f026a013421680cf14b2068c2908c5f189606345cb8b8301122b0c05b895117862cd45b0814713862d8c05480311262)) (q (ReplayFast.packedGroup 5 0x2400283711266031400a8818805f24d4002803b1266045402a800100420584529802e8077008400940378392085a019cb15010d00be002895517562152015c001000a0f94040834b094e0e0450a4029805224ac0158934805b063c011402b800200140048361014e24b416785eb00ae018c36f893301ae14cc1758672805324d41b88001000a0b0c1b7806d1259008e00581d503de04aa00fc00507ca02041a583810275006e19189a2802700140578000800f003449880071266004c1668aa5013604b449a83710021004e0068007002624ac49885e90036001400080dd025a001c4998935014e122400b892c803724e4035845b03cd005e00480010d8e005c1b880cb112602ac40c86d10bfe003a00ac17d01e2032a009c001000a0fa4499818d0a690046002800900020d2c08c8972800f24b45298851000d003e4548afa800f0004002800f001a24c449a85e9002200841b8825f014e09dc00386e71126018421381d300ea0284045805903720cac08980c901b6048406b86c703fa08741008409042e276c00981970e9e06ac4928048800f000400689310bd2001c034801e800f0004002800d1786008449889350bd2241c0078b8300222cd40b78b2115862d8c0548103006224ac3d485d9014e34a416688670822066406f81851936001c0dc880503ba06bc50d84f5132a078421180d9018204345a5803a800f002c00280091962210c0d288bb030a029c62f893504be2dac0c781ef0296296429487f702ce2c6c1a18d3d167a0d8c55b87c3121a001c098400f801a003a008c9310422003e0968042801b000400289350005002e66d8009926a0014000802b1262000e514892c800300140008935002a000c07986c7125a0014000893507f20b1c0c188190012097c005813f0022003c006802300360294001825104e619cc02883c507820fd408f80d101c5002e49a80050016000400ac92d029e0a0a005c015125a00140288001009e238c005892a802b00540028935000224cc016872d05de03ac014855701020d2c03e80a5000609441f280b9004a24b413986c717720fd2016c935000200bc0028033126a00b2017c3f9005d00ce0028935025a00bc04c892c805f00144998001126a029400b82c7050624b2016c0ff03ad00a6014800312aa001400080a5005a09cc496402d800a000449a83f912660d2c1288249049600ac0c18181002e107414a85968053001449a8001014a09440148143125900a6002812d000224cc49a80a5000607640ed834b112622fc14a86c70235000e0018a531265000e49a800500020fe40598aa5018e03f400b892d000a0a0c000c92d126a) (ReplayFast.packedGroup 4 0x1c00980210002001459a892b126a24b45a58a2916c22b0c34081bb00e203ba003c009003e06340008005002a002c499834b126a003c694803b002624ac59a8a23015212241c182cb006204340418b6b002234f43638007012a24b41b888550ce6009c01c8c4b002e000400d8004802f11dc4e18032800f00042fe84ab000d00460008935126612242cd8854801f003c0c680131265003e0008005004224ac2eb85e9005224cc1a58935125a12240078595154a2a3c0968016801f1b1c032802f154a001401080010ce224b413b8935145200a4499834b033a06c44928a1b058206bc096858f0bf600441ec800f10bd00be000899705e6001a014c005016202b40ad4023964212740114021800a000449881cf125a08fc49a401f831a2e0a00acc5f001324b40008005126a00bc4958a291262018c00483c7057e007c0ef8a8f025a005200fc001000a008449a802f125628a44988063007624cc00482ef01960dc449e82bb154a0f94040834b00520a0400f86ad084207dc1c4807f027500260048005000200bc4958935057e0f1c514893100520084031893301020f9401d8a7d06e224f44b3812d06960d7c082835b135a00f414a825f07120dfc0fd80370d5900f60028001145224c40ef888f071201ac13089250ef100ee04e8004802b))) (q (q (ReplayFast.packedGroup 3 0x26dc13b88fd003a1fdc69e803f16962a74008400b8006294c0054011803e000c00482cb0062008a007c0030002001400f8bc312562cd44968103038a003c410881f014e09dc47e830502ed003e001801f038a2cd40818bc31256294c35d80d902ed001e003893480171b1c017400780021224003842510a9001e0108003000e06e4088892d00061b1c529889d000a000c0008489014e1e5c3df8b6f104212dc09e40078006008440f8078800700140008935000e2f0c0014007800e2ae4003892b0002001449689bf0b7a21c4441802912660d2c49a803b06e2122413b802b083a19cc01285e30d8e0252003c18d1266) (ReplayFast.packedGroup 2 0x20b4009805b00a5005e4de80bd0039004e00080050006294c0538277134623f43e5808c801f000c0108a5313ba00040108003031a00140074011800206340028003004224ac0f8800f80d2012a005c00303d2002c0078b63125a007c00280010006008440f80a713be20842f480a9000e326c5e18a531a52)) (q (ReplayFast.packedGroup 1 0x3c59a801f0012005400280010006288c05485af0d8e001c64d8bc314a634a40b78b21006a2dac01680170042000c0048d511aa6222444680e70032) (ReplayFast.packedGroup 0 0x1c93506e500060008003046a0082000c00d126a24b419480110016))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x4004840080a000008040002000000000040028084000000020000080000000, 0x40800000000000000000000000000000028000000000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4004840080a000008040002000000000040028084000000020000080000000, 0x40800000000000000000000000000000028000000000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004840080a000008040002000000000040028084000000020000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4004840080a000008040002000000000040028084000000020000080000000 (by simp)
  refine peel_all [31, 53, 86, 91, 99, 101, 114, 157, 174, 183, 205, 207, 215, 226, 231, 234, 246] 0x4004840080a000008040002000000000040028084000000020000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40800000000000000000000000000000028000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40800000000000000000000000000000028000000000000000000000000 (by simp)
  refine peel_all [99, 101, 227, 234] 0x40800000000000000000000000000000028000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
