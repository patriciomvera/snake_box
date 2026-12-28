import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae31c61847)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xf61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5d03a)) (.fork (leaf 0x1822844f89d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23a473869)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e88c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a22c448889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd159b244)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc33857) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3945a8a5)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15222414809)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc778df)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c638a7)) (.fork (leaf 0x20220430841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd85a9248)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0x10aa13) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10716d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c48821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021f43a86d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b899)) (.fork (leaf 0xf61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ea35469855)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x11518f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcd593242)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1111c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ea1d42a835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb355f2bc)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7a0d416825)) (.fork (leaf 0x1101a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x128820))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61b43582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc78881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbc5712e0)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12581a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c821) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc758730c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c53867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107145) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcf597242)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4e01c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc05792f0)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x101147) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d42a835) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b454831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x73066)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb255d2b8)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3746688d)) (.fork (leaf 0xe619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x17a2ec568ab)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e23c4580f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c53867)) (.fork (leaf 0x14622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xba56d236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd95ab248)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1021842e821) (leaf 0x12781e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x19a2744680d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1be2844f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc31833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1121ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c436869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xce595242)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbf57723a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b45288d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433849) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3a473867)) (.fork (leaf 0x1021f43d875) (leaf 0x11de34270))) (.fork (.fork (leaf 0x104151) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x123896)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x116a2b)) (.fork (leaf 0x106a0b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10813f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11018f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121812)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbd5732e4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdb5af24a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1be36c4f89b)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12222408809)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10f18d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b435863) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x20220438861) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x124898)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c428831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10210418821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122894)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a473869)) (.fork (leaf 0x15623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc157b2f4)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xdd5b3364)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2d857) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x1ea1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be35c63857)) (.fork (leaf 0xf61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3346288d)) (.fork (leaf 0xd619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1822844e821) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13e25c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de39c63867)) (.fork (leaf 0x12622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd8daa248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x107607262))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11d88a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1151c7)) (.fork (leaf 0xbe15c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1151d1)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x108139) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10c17b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x11a804)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x15229c52889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x123816)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10d18f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12589a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10218428821) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec4f89b)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10e18d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc7d8830e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1be2844f81f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x2022043c871) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109145) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x124818)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee15c1b817)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x122814)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f2fc)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x102a03) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb2d5e2ba)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c1081f)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd259d338)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629451883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4780f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61b43584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbbd702de)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd9dac248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d234464889)) (.fork (leaf 0x1021842c851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2b44680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c63867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x103145) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1131ef)) (.fork (leaf 0x16a25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd5da4346)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c678c7)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16224447889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xced96242)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x87)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbfd782ee)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744888d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61dc39853) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd45a1246)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x103163) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43b839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1a2334648c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x10b13f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11218f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x121892)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c460881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da394568a5)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x20220438841) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd7da8248)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11e80c)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12681c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1b8827c885b192c53c40a58a360294130441d824a049c141441b8a3e02a413044198a3e13b220bc36d06d609f220ac85f1505104e1ae835904f9104604680fc87ff3c2478c42dd85ba358a1f6c2dd1ac10fae16e8d5e87c30b746ae43d785ba356a15ac2b518ed0f4615a8c7487930ad463943bd856a31c21cec2b518dd0ae615c8c6887370ae46334399857231921cbc2b918c50e4e15c8c60857b0af46254391857a31221c6c2bd188d0e2e15e8c4486f70af46214375801630ea1b4c2d117c90d861688be286bf0b445f0435785a22f7a1a3c2c117850b1e1638bb286530b1c5d842c985922e9216cc2c917450aee5ca82d905762e1a190c2d917050c3653b8806861729dc2d4430994e6166217bca7505ed0b5653882d4860f200c4b44305922e238a181c36704f90c06541849d05ff0bbc19642fd8d1a1a3c54942fb8fce25dc49f42f1816609f2170cd751aee0b7e40282f115050b766ab80011ab10b2e0e88a7c858b271c53e805715050b0e5dd809917790af661f828d18810ae662e8c5f02f329f40bc42b7989a2b2c62742b598d60a8c636417f985630a45ff8ac5180104260848c148017002c6128c150566002c16682d1184a05fc5ea8be517ee002c16882c1184a05fc6138c0d181e2ffc6008bf317c60b745e942b397d22b0c5f5417f982a2f2c55c8bcc80170b7c0bf82d117ce0b345ec82cb17920b1c5dc82b7056a0ae415e82c30566002c78b8f151691002e0058b5685670acc5b242c385862dba15ec2bd16f90ae615c8b8c856b0ad45ce42b7858a2eaa0bfc2d1059a0b0416382c917f62ff45f58be517aa2f5c5e68bc517662e9417082bb056e2e145c38b8116ea05fc5b942e1972a19745c842df85a20b341608c1118262ffc60082db17ee2f945eb82dd97862eec5588bbc85b730045ff8be915822faa16cc2d916e20a245b942d9856e2dd2168cbdb05222f72166c2c105962f1a160c2cd05a20b0415d82b7172e2e645c88b85170e2e045ba817d16e50b461648ba6859b0b1c5da42cb85960b241628ba885970b1c5db42c9973e000c5d042c7975a0a2c5d742c5856a0b045cd42b585720ad45c542b9857a0ae45bd42bd85860af45b642c385860b1478a8f13168d0b160058b5485870acc5b142c1856a0aec5c442b585720ad45bc42b9857a0ae45b542bd857a0b047898f1116890b060058b52857b0acc5b042bb856a0adc5bb42b585720ad45b442b985720aec7888f0f16850aee0058b5085730acc5af42b7856a2d9c15b82b91e1a3c2c59f42b980162d3215bc2b316b50ad615a82b71e1e3c345a042b780162d3a15acb5d056729d45ac400b94e22d2a004c009160a002a158c0091606002a157c0091602002a156c00915fe002a155c00915f2002a003c00915c2002a002c0051546001a151c0051542001a148c005153e001a001c005153a001a000c0011536000a146c0011532000a145c001152e000a144c001152a000a143ca7714e62a3a141ca7514e22a3213fca7314ee2a2a13eca7114ea2a2213dc00b14da002213cc00b14d60022136c00b14d2002212fc00b14ce002211fca63001508c6530800a845f2974005422d94b6002a115ca570015089e52a800a844b2924005422193c2002a10ec9df0015086e4ee800a843324cc00542179032001a10ac817000d084640a8006841f204400341fb901e001a0fcc80d000d07de3ea8002839f1f4c00541cd8f9e002a0e5c7cd0015072636a8006837b1b4c00341b98da2001a0dbc6cb000d068e2fd8006832b17d400341938be6001a0c8c5ef000d063e2e08006831b16fc003418b8b76001a0c4c5b9000d061e2db8006830b16d400341838b66001a0c0c581000505fe2bd800282fb15e4001417b800e15dc0024167800e15d40024165800e15cc0024163800e15bc002415d800615a400041538006159c000415180061594000414f8006158c000414d8012157c005414b8aa200220a4c5330011051e25d8008828b12dc004413f896a0022096c4190011048e209800882430c34002411f8616001208cc3090009045e1838004822b0c14002411186060012087c301000903e617f800481ef0bf400240f585f60012079c2cd000103c6165800081df0b2400040ed858e0002075c2c500010396160800081c70af400440e18576002206fc2b90011036e15b800881b30acc00440c9832a0012062c1930009030e0c880048183063c00240bf831a001205ec18b000902ee0c480048173061c00240b7830a001205ac183000902ce0a880008163052c00040af8292000204dc147000102260a280008107031400240818186001203fc0c1000901f605f800480f702ec00240798172001203bc0b7000901d605a800480e702cc002407181060002037c081000101b603f800080d701f4000406980f60002033c0770001019603a800080c701c4002406180de001202fc06d00090176035800480b701a4002405380ce0012024c06500090116031800480630184002402f80be0012016c031000100ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a42164c9bd0a0624ea01fc03f0b2e29ea067c38d019e30cc61a8c2b185205fc16480cf186630a43428c2a859329e40958c151832301416482b397d218845f540cf8ca20d7c60a82b306be30543348651019e0b246038bed06ae17dc161832905b218b41908b7f154e2e02334c35f182a194453c8c01180a033c16442b397fe301415982c8819f2fa40678bea8ccb0e9421e83b1075a07bc0f88a90837f06fc53d466386220c5c13e4661950a149454281770571137e53c859309bd19761a7843d0711196e541891f10c10cc6541832d06620b8c03082828c5b18b45c9435f86be30722ffc5ff1db919562ff8eda8ca30d7c60f42c385862efa2fbc5f7179d193e05582a504c10bce54182f309561602325ceb713923ae22f9c28b06ba17ca324ccff0ec63402323c8fb11c9190618988e48c7b34f416d8d3a8c7334346878cff1a0233cc56f8cea8c6f371c4368dc88c6b29e407e8abd01f5129e30e87888943129c54189cf09422a12319c2ef089118c60bb84468137026c04482ca8c5f26bc4cd462787e20fe447241d983b229f22ebca0714062a4a2cdc5d70ba229e41f880fc886710cc54345838a4a098227ec26f04d10dd6252819d09110d862c68828868f1b74372827e866729442cd42db8f922a02168c5e90cdd0b3627e8a8685830ccc54142bd8dce1ba413f42b9895616f215bc2890b0505860b086b914f50ad64d6883082130ec41d68a9081bb371c1a48dc880170adc31782b505720b1c62d82bd06c20d1c00582c1059a0b4461d8c29187a2fa416d810917d62fa46158c2917762ef406e862714f104265e18bd702122fac615864f179904265f28bd317c62fe4606810918410d1e1a38bf306ea05fc604436186ea05fc1b08c0d1846002c61e462f8bf6321215bcc99192e18bc64382b7191118be1638c5707360f441c8c5fb19050b1e1c8862f06be308c1638361181d18be61c835f183a305461b8c2b158e30a21afc2c71816302416d82c985762fba163c2bb068e2fd215dc35f0c5e18c416382c90c5a0aea318c2c3178118be2fb8bd08c5b18b45c785a7172118b65418a7d172201645c7462b9a92001c6a5460b9b0600146c246099c92103472546019d5e26fc75645ff9db2140c76b45fd9df20ac477d43699e0200247814361868e2fe41b485f7059a2f521a3c3610bfa0b0c1a345fd8bee2f4a2fdcc7915021bac63d42e19aee0b8454282f51ae917e60b681df03b117de5e580ad179917d66148c2b0d421a6c143404194f2165453880408be7023c04245f191f6164c41445ef85d20c4416745ed950e16ca2f5c90512022a4a2f3c50313ce13da2f0c92d1015174e2e587770951172e3bc877b086d171e29283630b8b15ec2e1c0a305050d8e0b7857c86070d8c18144f389e62a1a2e0ca87146227d22dfc39f01f20e922dec2ef087d16ee37e8a7a8b731b8c5404503941a140c54345b78cfe0a1a2dac1ff040209f22d9ca0913f916c63d4829714f516be3248a788b5b2acc11d45a994f6067453d815f03be07122cec27102be08f22ccc201010908ae13881ff02b208f210cc219039e08ac5494589885610a413e45878916123454845819506103419b457f90fa221c14341918ce60644337457d84e209a22bdc26104ce02e42bcc273050515de04b80fc8aeb1a7434f8a928ae725e44ba897312ee0a1c34b8699152515c6746897b1d1d15be4d6899a898708dc556823a88871124567844283a3147c26140b794fa2a0c29684a5098e0cb40e880f7016e0a0a2b6cedf0a563b822b5c60711d900e624e80388ad32a043e187210f1d159e3d2878a8acb20dc0fb882c8ac72b340eb456186622a0a2afccb51995142667f82771a01136e48f88ec80730bbc19c4037961a19e201ac035006e00e4001850914f22a0453d89b509b5142653c8a7b0a1223ec4da86070c8a19f44158829165e0a1a2aec7fb092512de51184b68ab729f40ed8acf03a9155e4b58b3712dd155625583328aa33b041568ec2842f064c10b43b59c2a0ed470b45098f4a2a0210ac5090d660a1c10a87e71285153e1a984f08a9b0d4c279454b944628bc25445459bd637f229ace550556395a28ecee30a3914ce20f84ec8a632bcc27a452f950218443c7452d9506129419844bd897a3bb228ec4bd1dd514564ba897315251036495840d150514365158a1f152513f627b8adb09d913964b68a84842b084410a882689bf29e43d286050c89136e53d87a50dc206f226cca2b0f8e29920deca7b0dfa06f437d44d59506129419944d18a02080c27944cf8a0213ca266ca7d03aa131c25889b51341131e53e84a503a9130e10184f8897b3b9c1578ee8897723ec303892311cd12d647d84b489731cac394827e896f28bc549449b893629e20edc1db14f912d630384b3923e239a254c86710d22a4a24dc643162a190216fc2df150912665108a2d1525085e10b82868927216c541446994f21e9423444918fd6282449d448f95021b843c84479888a2b9c2234335866a2a0a23ac721150d119e53d87a50dc2119a237c4f1150d11b63ef882888d329e447d86110c85119e53d8593136a1bea230ca7d02ee127c165445f82ee10fa22eca0f13ed115e0b5826a887b0ecc1d7828283ab075453e443b8eea10da21cc85d166e218221bc86b10ca0a1a21ac64714f110ce28d84ec885f)) (q (ReplayFast.packedGroup 6 0x1f4e37089af134515de53c82930aed1f4615082a715211f3e3df87990da51f3601d80d3033600ca057c0b1015e13b2268c4d1150d1f2e106820b04f91f2653c8293011603f23e2c2db08991f063df87970d791eee0ef81e308791ee60cf844c853f0a7c35e47b782e21a923d6c427084a09f23c9c15b038e1e460ef81e305051e3e37089b51335110e2218a848f1b02a404585988f170a5c2b4462f8dc218ba3c1ca871412165a3b6c7fb0ffa2a1424f84230ed91dee30a85588ef30c6418d827c8eef2c2453c803f11fa025c07e47758ff21b323b9c15b04691dc61da8e228edf29e40828aaf01fd1db6542852502ea10fa3b5ca79026a024c08047699cda39fa1f0ce631c820f823b3ce1b1c591cc66f88e0a8e0337c470246ff9b9a378a37ec2e11b6d1bee6d08db68c5736846de460b8c56182a37ccd051a351bde6828d208deb17fc67746f399b233ba377ccd919e917ee2fd8cca8ddb3234653437b86f6328231ecc8d19410f5e1eb87011c5d0f5e1eb86ff1c390f5e1eb86fd1c0d0f5e1eb86fb1be50f5e1cb86f91bc90e5e19486f71b9d0ca6170863d1b710b861708329072e0f5c6b642e185c2368a194c6e506521bd469946e58dc61bcc68e46e38c021bbc68346018bfe1bb467845ff8bfe1b9466d45ff8bf61b8c66645fb873a17ec65b439d86f60e74651437b87260dec64745fd925a222a2a4c9d913ad151e5228808869b15241a641438a92050a021c54700850aee15d873085b30aec60c82d90c0230c21c9c2bb072617f460d45518aa217fa392c5510e491c3638687248ecb3a2c74e47639d123a723afce8b1d351d767448e9a8eaf39a473c47559cd239da3a9ce3907d91d467088e288e9f3844713474d9bd637fa3a5cdc31bb11d266e28dd88e8737146ed4741879236b216ecd2705b91cfe69482dc8e7b33f4688473999fa344a39bccd319c9002e0058cc28e67002c660473198320e4a15dc73105762fc2398cbed180d0da6778836887a33bbc1b4439b9de23bd21c8ceef1de9033e0678caa8643033c654400b819e002c65642c786423242067c73107220f441cd80cf058e3162398c32119291cbe1908c9286d33bcc1b444bd9dca12f22ffced50bfd1c9676985fe8cab3b4432a47239d9e19522a8ceab0aa11c3675485508c5b3a9c31646099d4a18b22fbcea10bed0fb672383ec87d739141f545359c8614d43048e4e8a6b14d472d47019c321bfe70186fd9bde1bee6f086f99b961bde6da863d85c2367a1e4cd7307910ef66b883bc873335bc1cc460b9ad60e5a170c3d70c7a182c6b482e11af1182e3058d868c7b36446c942dd9a720b721c5cd3707150d5e69a83568c5734c419443d78dea0f5c3158d2f0c7a34fa315c62b1a991bd668c86f39a061bbe67686ed99ae1b9666486e3996617ee64f839d86f6322a1c9cc2f05b10dee30085fb073a0e4c6288c2d06f517ee2fd8c7c8c03305c2fecbed18050b0e5c082c287ff2dfc161436987fe0da42fe8efe86d30da478343ff87fe18042fe8efc8c030da478245518aa23afc3008eb48aa31544764462d8c5a3af43008eb28c5b154476345f78bee3aec3008eb08bef154476243ed87da182472943ed8a6a397a1f5c3eb0c1239421f5c5351cb90f861f086091c990f8629a8e5887930f241f082e11b010f863058d8e879336446cd43bd877a0f241708d7e8793182c6c643bd9b2236621ccc399077a0b846be43bd8c16362a1cccd911b2d0e5e1cb839905c235ea1ccc60b1b110e5e6c88d9485bb0b741cb863d1a8d0e5e3158d5487170fb41c5863d1a890e2e3158d5286af0fac1ab863d1a850d5e3158d5086530f84194863d1a810ca63158d4e86430c841e480cf18aa0e62190c5fb19010b6616c83bd072e0e2c62942d98bf631fa161c3570bee0b0c19482d9064218b236ec03f14f1055614681a502e205522e7c0010ff61f6a2e4c28b0b9e1722158c2b114b10216145808b010918ce54285190c6517be00085ee8d7329ec4d786b90dfd16ce2538a808b5b09c40af85ad0b39166614585988afb16cc543457582d615f22b9c97312ea15d42b946d9851602341aa808489b328c45428a3708bd002600484d88daf0e9457383a68dab01d404083a289eb0ea455b83a28387239458e88ea838329ec0e08ac9038513c654384f515ee13c2369c78d1501031e14880c68da313d454344ed89da2a1a27bc4f7150d10fe21f8a848d9f1c0453d46cd80021f6a365c97115091b264b58a84855f0abc52746c792d22a12362c85b1505154e15885528203040453c46438c8629e2322c64514f11af63c78a808d771e2c54042cf80020b3a21cc43915051aae4318a828d53218454146a790ba2a0a352c28d02a91a8e145808481f703ec53c4105820a29e207ec0fd14f103fe07f8a788207040c53c4033851200ca0ebc1d714f912fe2208a84889311245424447888e2a12222c4451509065e1518196855b0ab425f41d383a629f20e3c1c714f51a860e08a7a8d3f070c53d41c5838a29ea34ec28d0d550afe00382be865f0cbc541469b8df229ea34cc6fb14f51a5e1588a58866f0cdc541432d865a2a0a347c9fb150d1a360048a648cdb27d4543466b8f222a02334c9fd150d19464fc8a868b2f27dc54344ef89de2a1a2acc28b0b91114e3c68a80889b1e24540438d801215621afc44d08a6) (q (ReplayFast.packedGroup 6 0x23f4479837e9453150c5408a2888d329e42c984688f4728c44ff40ff94f21e743d18a7b007a03fa514c09714f218443234a1b8f3a1e8c350416982d206843524a15946227fa3b9ca0b0a06025c3b94a0d8c2e21ea501ca330cd927ee20580ab073d16de33e85b693f319cc588867693eb23ec47349f3846a02fc11c46d982420a0a2d3c0a90db1016602c85a7150523de0bf839311ee30524f8c6190dbe27be2d1883493d71f8416449e986fa2bc41bf49e586a6278e280837e93c3247c30e88e293bf23f420683cb11d5240e53e816d03be075a44ec90312162a4a3a9c7ed0d990b1e3258c9d14fa29ec64481e7058e329465c45f7913a1d4a1f0ce61113a0f821ffc3ff0bed14d644e85348e5f192c397460b9142182a170c64b11420b0c1708dbc873322841cc46e38c960b0c3718d20877b22841de474191421d02190c64b0641277632582c6819f192c06743298c96228416183288dfb0b0c32588a10df91bd632582c30de9180632582c30c010e5e161864b11420e5c6f1437b8586192c1bd46e58c960b0c37249d98586192c3718d1a8bf7192c16185fa873b192c161839c8727192c161839282ff192c161817e8bff192c16185ff19e91cde00587368e1b0ffc386455187fe1542392c3ff0e4918b61ff862c8c130ffc30447579cc21d5a3aace610ea90fae44e83ea87db227471d83ec93af398473249d39cc2399a4e7c90b0d2d27260ba86a4936f185c471499d84fa0c0c176839e93332a144c9c17704d126462848d0c85eb103448f891b15060bbc1cf42df85ea0b7a4c7c103154a0402367c115050516ee53d86cf163e16ea1dfccff050a34021dcc3b9077e2a424c4ca870e4228d4336498598561a1461442d99bda0ed416c49838a4a05dc1314981900a155a4bec1610d6e08f23c4ca810e422a042b487c3164a1e224b8c805128125be74b8e990ae239f474047af8f5e1a624b6ce8d12123a3a4b5c2c30c9632742fd4969852603f24b0c91711d9257647988e48b0b167c2c282b692b30244139823c92ab05dc0ec494b9b7624e66ce8da4926f374c6ce86fa926b12f4391851d12550d1e4da8346926725ec22d8a8492631884303876e925f103448f832c925b12942588923935a268245fc27d02b608f2399c7a5012e29e2179c58105e60b7a005c64b0e6622fc64d88911246002a45fc321001522460f38c868c9731340b08c4e87ff192c542889114f90b0e16188bf14f216541ff489d9c7e38f444e890d921a29e2495cef706d1248e16380ce923b185c2f1855892332a14177890f893a10fa15cc2b9150924264c7898d050d241647e83f10385155654182ef0aa92406206891b075112b6256849f13411fc617383af09e91f763ee87f10d9923de615812b185123c602a891f150523861f883e891bf1f8449d48db85de10041d447ef91e61fba46cc03b0065061633a81850cdd235e51a85270751235653c867f0b1e222c587864491a31a043418a929117222c53c48cf8cfa177c33c48cd8cfa177c33a4035806a011c019468993620ac2107c82b041e20a2167c2eb059d0b4e16989ad12751a1e34486871525232621f844705ce031414148c7867e0a0a462c51b09f1021e04e808691873a0474941f3995e07cc65842d99bea0aee7048e1e82ff0aec0bf82d8918304dc15f48bf87fe00fc16148bd9b4a36ea382ccaf0e0a32c245bc5e304fd014e08080fd0daa014c14148b59d1a263c74748b38202014c07e41e7995e079c65843c19c2a0f0470b48b19cde3a02457c39107a122b666a8cdc915726d44cd48a98fd626b40e448a785da10fa452c4ad14f91fbe3f7818a91470c54187827c813f027c06346a795061a9c59a8414914335943f68d66913f28c42948a84913b38f41fc8e3e8ec326b435a84908eb71d6c3b04897912e2a1244dc5d504fd22666158c29026a04ec141489785da110a3b0c761152522567068e22810f021c351489380aa1f321a3c3471335224675b84ad1d71223e3fc87e10d99164666e8cf2839324ec0e48942831f1644415818f0b7522363f5818b9052062c418488b8b1e19fc2d74883935a21da43fc50109dd21f62c989bd105121ee2f2855890f314940bb864e90ef20144084875849e094c165487389da147a40fc81f103a250a438c0d101a609f2250c4a1094a1b12437c9c3134a26823f2c7e50b9d099e1328acd04cd218e06880d30f5921863e881d890bf1464293866c90bb269c4d0485b94f200f409d80fe90a708945494851950e147c268484f889a2c9435e48478b160ada422c78d0b6a09f40588234908716c435e483f84e205ac135483d815a02ac3374839880a03341f448378f7e1f1c28a418d832219cc0c688048aaf155c54246db8dbe1b6c13f48358b1a0ada413c03b0aed209616d80ad0cdd208e0ad882182e61a923e4ca7901a21f223c6c36701a21e3240dc15b03321a9240cc273102f028c1324815854610f2409c61d14f21e7c33e85d911f610d2408c94312821f9c35a828684232504108893a901f23bc47c8514901b1f84366480b8f3a2026370879483df147c295866c83d307a40f7843c900f09f42da8154900b25dc4bc82868ffb067453d85b90acd1fde20f87f39416165a3edca7d0fa211823eac4c90fa91f6616d86bc84d709a455d826a8ac729f42b181d48faf14043eac5030b2d) (ReplayFast.packedGroup 6 0x22b668686390c9222b25a8c503141608d252eca5d12660a0a383ccaf0e0e32c25a7c5091a1129264998a48969b371c6e480dd118d2d2e3cc87a715252d260028286949329745244b47817611225a2c4b90f45027e048809e921f243c5424b43950a05dc530427584ea09bc54847a98536271c58b471b84e205bc3d447198e321c6c13f4b419b8e15fc6e44b3f950612ac02b832c967b188c15e4b3b950a12ac58b4b3984d609c42e24b3790c22a1a452cd2d052e34aa067c0cf193a329214dc29b114a2cd654189c71509183630688469667140c50483828d171a2c348828681c308d40708236965f21b419f8a829657140c260868e964f07fc21189c8964b025c149823515b208ca58fca7b007e0a4c0e34777905a1ddc4184a5187e2294258ec5e9030903e607a80f907092c66090811707091c5e47988fd14b604541bf441194f209f443884108a671c5438b8a870a360d6c2a18532962f2a1428d845e962b24f459889408c33185430c827e96272a0c02b840706592c460f281e115212c3e25c89fe96170a0c2bc8095160f01ec03e8073018d1c3e519870f141627fa582c7df0d992b7e31088e290131f0c302880895b7025c11a45a58b4a168c1964acb8b4a168c2b0420f832a083a559c23b156608f24ebc1eb03e210f24e9c91b11c5228667f82811a0122161c28ab3070d2186504864a90a71f0c226473d94260aba39cc73d0e7233fc6808cf719d62b7a41bca0b127520561a788e28eaf23cc47641958c8a0654321422f845e214a3aac011002e0c0c1748401073d192e5438597165a19a2258cdc7110a372217dc877100a140c5908a1d127e0bec3f68287102a0e1a0c6c83703190fb653e83b1075a1eec43043e187da0f821ccc3ed0ea90d5e1ab839886430c8465e40cf819e32fa1f0c9d30ead0f5e4e98e74879312c470d8e3285870f8445082c30c960f5a1dec3bd11420f246d747b5877a36aa29ac3bd1b5112c629a89d687d738dc1f5429b896229f214bc29714f60a6c3da8a789193232454240b7949e02da4ccc1631595260600a8ada913f26045424307860e2a1207fc79f01fd05a60ab816886e728d4518889f133103ae07580e506e60ea2439c715150e1c5c43947c18f822a022eac7130baa1dea411c19910451f3e3e78a8093ef2a1c50489f68b330d54054808f0b3118c6542851b0c612b8e1888ae281970144065482188462082427c84f1501110654280f7023e1102581c7130bb617343bd46ed8e5e1bb2580c34f11b52bfe518866895f31fac4d6882895ef28d43284af58842108c13e4af38e2a165a577ca870b1213ba573c055065920be2c7882e95cb282454348bb8fd6287445d4ae388420b3a570ce3507d514a6294866895b71eb41674ad5936a164c4144ad3941219a2107c20f050d2b2e40286b512792b1e358869c958b101c1f448d98fd621f22fbc5f70ea9032e065819b11b1016602c8a7c80e701cc03b823885ab1fb416a4ac3938e1f4a560ce1f157f275c7188534957b261c7474ab991e619020faccaf03ea32c203ec07d010608e203dc07b00fe08e255bca79086a2c1c2d74ab58e3e1c7413f409f8042007c00c8579013d25be010801f1132261453c492b9cd639bc74387650e1a12f4495851d0e4625bc3044ab1923e238a557ca170d2d16c654085b108a62cac35d4aad9b6621546d84aa98fc61b32553c63715052a8e6e38aef1b911d9e3b383e08da32a1c2778af50da11ef654087bd0f361af2550c91f0cdd2a7e540844d162e19aa183c9c7060d263e4c78a78953b1adc4d7893a9537046414147af94f6164c3d748f7950a127c2228ae714bd184e53c8c0111ed17e62fc8a7c8367184c0d94a9991d62c644714a979416250a04fc41d013d15e61388578952b0d6c547c50109f12a3621f810f088d2a2e53c83f114f2034c41344f1950e146c10184f095132a0413f84b90c46113253fc61d14ef246c4714a7595060b04571856094e728c42be4a7194f223ec2c9864494df026404b846894db017403080fa94d7173c13f4a6993a639ca533c7a113761a5a532c09714b5298e3f68a5294c32a1424f843e94bf2a1424f844694bb11644bd8a848c4b1894311827e904306944104a5b91fa23cc1c14089950218740444a598e4228d44ff4a57874a2b8c1d14a5587520b8c1414a53870e2abc1c0464795021b6c2b340898112150c26284e10c8e025c4ae8a510705191e3238a7894a323f447240d994fa0364527ca8314fa013c252856100c6131a526ca091481292e3d2815b14f5292648480030505291638a8a0f13fd290649e8b1f128528ee0b9843e811302242a18a8114fa129454189e094531ffc36649e5901e207a400ca0b13fd04de53c8137051e03ea044ca290a8614dc29e84c509ba134c271808881371ffc04d47a984d22ad413246b994fa075c55481d88d4b056c149823483fb18440d9c8fb11c9036602b80b68137200421f40898112069453e4089948202243528a450d4a2a0406c879d0f5227cc0b0843d135e026c4f6893b09221fb447288fd13c9026e42782db1476011404d40d995021b841d786bb08a61c8406c82db1476042405e81b30b8a07f435c4a4582b629ea044c08902aa29f2520c61d150128fe4da89a2947b0a6c11a4a3b85b6076206cc7150e4213f413780d90471237e46f827e946f)))) (q (q (ReplayFast.packedGroup 6 0x8d244ccc2b1852300c44c4c2f8e560af2616c19b033209f24ecc9d90c15309e04a80c6984b098403b826897cb342437b4b4f97ca2d3a371c16104690d5e3718356984726b43f5893a984316b42808b0a983f147c55b4c1d92362ef23efc7df04fd1be62af86ee8deb1bd428486f88ad7246c2b548af8c120ffc45742bb85760faa552c1c5154a1a7a163c2c7176d2eee6e98bba98370bb413e4c198c0a1f0c5f44be5980a34224d8cbe507511ec64d887b1139d305e202811b073d17766158c290bba2262609c161128130461fd8a90981f1efc35e48538e12214a606c27d00b21f32429c61910a5302e2f185d4981303bc13e4c0785462d32602c64919d51c2e385860a9807001434540e7838e058449d40b38bea2bca057c871016602bc07344a78f86129a5fec3d71d091c2e5e986f88d871c2c3614bdf991229ec53e8c9d03ce2f7a5fdc03b14f12fe63e1861f08992fde2848d0897eb0a6c4914bf391e623925ecc40517b10b36543851905992fc61a7810907512fbe01e81c689fb0a8427e4bed9a460e2a5f5ce8d14ba3a3a5f4c7090f3e1af25f3c20310f11c6e3d684f082df1c6c0b74be580f2018c54d4b7999722eda181c30316f12f8e40c8a5c8a9f14042a74981882e260413e4be19ba22eea2eec2a30d1517262ee85c897bf18f42af465d812e19725eec207041209f25edc0770106295a5ecc0a7073d2f5e56c8262959307fc0b8864e953f1c8454f4237846e2b2411c42f78abe337a078caf101e20bda2dfc0a304cd0bde2df839f05be0bda5eac2670b7e15e25e9c55f0de51b061a78655887a170a258cdc71b9212c44408a928bbf177c360451d8caa14725e8cdd1177637d25e7c243048a0e7a19fcdc7067e3722493c92717752f3628689fe97971fac5bb4bc9900a1392560ce091581170e1d483a505c6170a5e3cd1f06ad1b661d480790db12f16174839e978729ec0f1805d03811b96372860a9783163c4154bbf938e248a563cdf71c120ed470f4a3f8c3a247c5de46c38d862b1a2e5c6e1147d10ee2e5843a8e471c8c13e4bbd91e623b25cdc5e50ba92bce6ce8328928b1ad44a246ff8df61bfa3efc7df1451283e5438a0f15e52c9e54086e10e2a1aea55bc83f0b8920263908808837b29ec2c989b5037910661b2841892d72a0437086ba8af716fc2bd4937857a24aa48ac62d126903a649489150a29039e07480e6915f154432a88ae925726b44d149279b66369c6dd89368d1b249c34648cd80b2076a073c0e7037d1fa63f48b928fc71f8c3fd86cc8afb14ac28f857c90ff056c59347f58a56146c33446c182ce05942db8679161a2332140ccff050234022abca85100a1b2c2ab87f50d820a1a166c36505991aae543835b10fd190e14882868b5f2adc2d78595037d183e307858b0c8510565418415161a1aaa423c5a3108d22be25e851d115d1c8e20b85ee85871c8c28e42b39bbe0acc5cd82c28adb15b449548a597360acc4b546ff9bbe1bfa170cb9b0566229417046e385662e6c371474d9bbe1d322a2cddf0a891bf61598b9b0df91bd61598b9b0de918061598b9b0c010dee159837a8dcb0acc5cd86e493b30acc5cd89d88bf70acc5cd85fa873b0acc1ce417f856605fa2afcb9b0abd17fe5cd82b30bfd1cde5cd873680172e6c0058cd319cd12f62b684bc8a3b15b428e4bbb9bbe379a5dccb9b19a12ede5cd8cce95bb377c6f445d38e5613de15e89a2806f00dc33a443b8ba610ec2544397950e13dc56e84ee86532e6c6ef82b306521bfc4eb8396926b15b43928934904b2974148890886c7140c04b89e882df05bc1388363104a09925dac09716a12ece0178338976326bc370899a975f26fc3504bad94ba12fa5d5c52516852ea63588836974f247c47346f78dee0d5a5d2ca8714162bca5d1c9ad13352e8609080c90505202e3e1870910152e7e204838c9547031406081c693af36c45518db28c7333e431c442d886e15fc541849d06260bbc200833683d307a44eb8108850b10d4584842c85030a141408282973b067c53e4b9b998a0814663499199d633dc4c84b99852e114a5cbca691d092e5621e8380972725dc4a14b918b5a2e325c7c6f90c151d9e3808766971b15e4141809504792e2e4bb8a4097130e9c55d83a8970f10f41a98388902f147c40b4b8585d20cb25c1c29312b12e0654184a506260cb2309c2b3182a26141ce439385660e4c3094b4f99be33cc5a7454d8a3e15325bfc8f303852df629a8dbe96f7147c1a9850108de2bf42684b7984fa02a41cf4b77935a250a5bac7110e2609fa1c9c98507252dce25c8a8096e32a143d682ef14751a76373869c96df058449d476f94f2049c3b74b6d8c1e211a4fdc2ef0a4a27ea5b5c3b301421b5a5b4c0ab15e12d9e1ab8d091a3d2d961a8827c96c7030c1414af1873e2bc41d04b61887a1fc41d280a105050d5e452835685872294161460b914a182a1c5c8a507151cfe452873e85bb229416e4329914a0ca237ec8a50df90e5e452839696bf28044684b5d8c0e23ec4764b5b8d6a16da06bc5030cd1014629280a3074500ce06b805100652d6627d84ff162118ce54282ef0c6602ec21f4b5789fe154a3b7ca79007a1dba5aac40d120201e454d425d84ba0964165407182ee112a034c06900e20e7a03cc3a900f20e7a5a9c5190a4e1a3a22eca8708b9) (q (ReplayFast.packedGroup 6 0xc407d4ccf85b6013c14187c30ae933363c886b8999729f40ce84a51929332653c8293007a18d24b4c6110c4225a453c4cc785b6213a4b9c973130e2a1424e8448998b0a4c2bc8b0702be130a661c4290bdd330653c809307ea04cc07d4cbf810201d41d248ad99ba264467c88ac824b0a5c10286ba81430ecc0508125018d32f629283aa9977100465cc2ef00f1036e02c80da996f1b642214b4f83c600bc0e045ff87261cbc6528b7919be17fc5a7855e996b108c210887099672a141768421175532b674b89358c1224d2655ca7d03b22a343c84ca9935e266a4bcc16b04e2099413182050fb124f63c681a10ef1227e53d81e3007a039a0dbc16312f206dc44f489b8d62226a04ec5b50af20272417c86b105d06de0db893c86af18041ab49d999d62762552caa514f5329e13e877900652bae541832f15d60cd2486c41f12450ab61a282ac87e70fcc48647fb8ff62032405c41f14c107ce384880b0f7229ea047c08f0d4507b66578cb114fa07cc0f6464f82d6193a501ca870e42280a651c7210cd932861028715046d327e1a781c291eb2a0c4e388f48ad723ec2b54c9b950e28c43364c99887a294a64bc3a5081a1b1264ac1e317ef013c2b14aaf8f56281434448f59506200c49286c48def23d4557455f87261cbc6528b790c7a157c5fb8cd50c02142437b4ab9955209fa1b0c3610c3a2ae2649c6db18a532465438a090b2d323e25c81ee991b27c413f48c78692231a645c8f3038532161a082669907046419c4c818ac203dc19640db81b60b2a62ac6110ff9212e16f884b06590dce54385970cd208141b94647840a191a5f1c4b90b2d29362a2874e8d930b7c36448d98d5e24ea154c2a907190e6e3e18c5486c30d8446c8a7886c30d8423d839a929f05ac1414361949a26f43f588f306c2253c330409d813a099a328ca870ca2213c16d8372949b0e6c2a1861d17e50d062bc834104e923863c881dc87370e6c30e8bf2873726f447987eb06c21294200839b08020d945268429085621c4470439b950e21845048a410b2e19a44a78205097214ac5f1880d009e0e6a526c9bd11e61fac1b0868b0cc2253e54387eb0bda27dc526894f160a12e262ac71f109d0f460548c54867f0a9c28b40dd97c20f4419f80dd05022e3a63fc9dd16f23274652469398561a4c61448d9920e236206dc0db03ad1176543871508b92f8e54282ef02ee2f8c25f4b078af22c1c14140718a4a01c22e9c9c70ba519c633b8b1b0ce101c6177807095ef2a1c3908af694bf2a140bb8a5e98fb28f413e805508c107b60f6828298ef045c63b4c7b85b631ca5ccc2db173116162c28286827304e41414c798c3a246c3ab4c7781ea12fa539ca8714e52b4e5698a8698eb03041194c738f4a18143694c718112198a4d4c9a91345316e48d861d11c528f60d38c5a817702ec06286b890471e7451e4633840e208a285ca850a3218ca225c50b02da11542254abd957a3a32637c20901091ace3598979127d31b607a811105812c1e0488b0687370b7c1cd832c973f04542bc45178a2e2e7a635c05900ae19ba634c51b02ee09824c9c51b1325319e3ce8b750d75319607a81110b0131760118c5c85a31f0c1684c63950a14644044c6181ea04441974c5f8d7a27fc3df850c98bb04542e14c5b834a09f262cc593136a20a262bc40107d121b602b8407162621b419c4c558af2099a629c7150f3a19aa27bc9ad09ed314630e8ba68cd71aec58d866a98271e7c30886ba871734241c54b238726304c60044e58d962c8c2724c4f935a2682626ca790b1e19fc3224be98c0a2fa2625cdd50e9919265c7864915b931263f5882890771fac419439b907620c2167c30f059d0da61cd8368988f187460e4c45840a1c542764c0584062a521abc6f7180a0d5a26dc61d09b5310e70f83ea937326e44b98942958f2b1c1f54c418f3610d2562c0cd158930fe2068756987b1ed46df4c3b807a0702603cc0716812d5e14e8b5698731624391487f815a2bc238ec80d04fd1aae151857e8343068443f468b8a020d4c0e843d19b4e36745b8439187220f422bdc2a5015610142bd455b98561a2c61444cf8d562bec26744ef95f613ba0d5c1ab0ab51afe0bf863c8d5b37545dc469d85b60982219c42f0865133e1ad84ce8aa3140404b82388a3b1c7435686bf0d390ffe7388e811d3218242a8839b06d214741ff8e951cd61da261bcd9d16e12fde66a8cdd0dde2fda5b8c62b17c22eec31b8db30df52b7666a8601171e1422052c20d014913c628084f0814b0a9405248479d1a2924747436f946a27fa167c36f059d2026009800f16e11cfe3d288088c07180c42343bd8e7e0ef216ec2dd07791d0639f8740897b0b743a0439b897a0e6a1c8c4bd07211d3656e874c986b2b746fd4bb995ba37e2190c3211771033e0678bb8871734941c54bb799762eda2d7c5af14f119761f8865c96ab246c5aa485390a62a02253c4a71501153e2a78a8697d32fa454045cb938e172a307c60f14f12eae5d58a8496f72dec543454d8a9a2a1a4ccc165133130661d98525069e100405182ef075521864308a86982730645404285850a29e223cc4791509043602c82db021a19ca0b4c42302d10c3616f830c861701641854ba181062e8237acc131391182e37a860a986723cc4b04c318a022c92601c2090116) (ReplayFast.packedGroup 6 0x2d7453c8625097209fc2ac809909b60f941ee83d514fa33d40d28171079a010c48e8471092e128c4598155051e0a641148c5c80870a34312817104fe12e42ac8b5d013229e40788a7b073620fc59c843d01f20ea2020ca7d06262a0c651876d0082328c53e831315061db40b88c8f13e229ec23e881a8083328c146862507ba0f5453e831b06262a0c0b8891f008209fc25c8b5d14f2025c0218a7b01e3206c3ea86a480870e6c34e884e80830e7c16f83a514fa06940b88a830b4627c42508a7b1036056c0d087bb08c603c42b181c1154a0be45a7804300810e9e42185ac81eb0ebc44280f5074d33d647984da8edb1db44064ca387ca1de405485f2990b148c2898b10979b10f45c445d78bae2f32178c0f3005a0bc2024c33700920cb2037c06700de08da638ca0b10ed179e29585e698cf328c5434b5f98ce2a0250bca0516bd28465088a1715252f8e5f18a8696c7034c2c447b383b224745b1433595060cd455583368d2f1ecc34b47198b122a1c38c8596983f14041018bf7812e0dfc1c189f3022a2c1a48ace931d9624525f4c2bd04fe186441a4bc18fda0dfa5c2c27103be065a5a3c19d14f52ca638a8a0b0d1d2c261898a8295a32a0c1898ad095cf013c0ea4a9f953e2a02568c4a5162506b60d781ad01f9154e29d855294df0fc40468a5b131e0e0c04086ce94cb2c6407c844494b70fc4046837e949f2c24416460d857a1832514c2870afe2f024f6cbe915011cce3998a84929f158c0ec804f129d25ce49f86cd14ba0b7c25f491d83b2011416548d388a62ca422648cb95a2074a04ac09511570ecc1c1467b840a1c542ce412b8cde04ac33d4823881a100447148019506013c5368aea8f0f28242cb430195061004180477f950a1eb4399c2e516751c9e04a82368e471b8445545bf8a06140434745b9950610342c08aab066914f62818a0b072d14de5a3843e899b1b8453d44c79196234c54944958fc228a2240c727123904b653c88fb11a9038616f8803074502262a1808913c22a02044ca810c3a04b453d84c509c61c8c04484cd025a29ec54085430c3a1e2427084d309c614dc29e85bf05b6138c0968a7b1502150c30e878909a629f42ba8a8309c2120447189d3081a125432a4089909e1c54044816101c223ec537845314f216e426345bf8c3a16fc20688e28b7f2a0c30e85bf19e2238a391ca810a86187447245bf85b62a0c53e84a5199e307c5c285be8ccb11840ec8045119113360968a7b150218743c484d309c629f413980a304cd120e541849d05d60cb21c0c7ed070111a62ff8bc68213026404b846881c30a5c3998234811304b453d80891502026404b846881132a042a1861d011229e447d88e4811304b453d8a810dc22a0427184c5025a29ec044882309062a0c53e85430c3a1e2427084d30a6e14f43698c5305b6130c070857504e6238c4728a6519e217146678108898f2a0427184c5025a29ec4118a8314fa12942a1861d0f12138426985370a7a316c471840d19e2131c53e871511ca130c52d857903d22fda263c7d9092a19540b581d9018609aa24aca7d150604b453d84e109a614dc29e801b009e293c2668c710cc9120e540854313c108fe38a8800843f1fb444240899502150c30e8089123e238a044c495047e29f454184a51502150c62d812d14f618743c484d309c2238c20684c509c623940fe88fd14de0e0c0448483043e02a41c78ae704f9087e541826717aa087c26345bf94fa2a0c02784a5149e29d451e834501523212263ca6d009e14b224ac12d14f62a042a18a7d06c227845414331916610f211fc23f1502150c30e88f311c908fe0968a7b09a62a042a18afd066227b424a85bf0e461fb453d89bd127e280450280e5150225cc3bf878711c608fc3df84c68eff280453d8a810cd61dfc471823f12262d2a391c9e1150516fe540861d109d131e4898a92892b04b453d84e1098a2a042a184950c3a2a0224ac8e511fa0dfc04c809708d10cc6096854315fa29ec1988a81002e004400a89e10e462a0a198c7ed137a24ea084ca7d150612940f48109098e0d142408a74855b0cec13a413780aa158a096ca810c3a138c26285bf0a862a040fe8a7915b60584149809713e6154427085370a7a257447188e514a21034532871706fe020c0a482830fda29b401e89e101f604dc5418031025a017c2c38a9115d6125415682ef06622a14240897b038226f449f4cf1875e0b8c4804c3b98760a0a56dc29315b516fe54085430b7e2a0c4f04cef94fa1e44141816d0d7133a63c881d8906f1adc41b45cf84fe173a672ca7903be1e4420e8cd78126263a2dfc5bf14f931760848a5a8b7f16fc2a18c5c98e302a46384c5d9502187447145bf923633a467284e109a6138c57e840d094a06743f68a810e2a18743e08921122616fc14b87a119ae2a043ce8297033a1fb462e803d03c61a845058cec99af077c285851514162c544a189bf19ad33b64df889e98bb103432a45bf894a067454087150d7a15a466582db18ba339c1418bdb0b7d339e0ef8ce699d3150c53c88fb150218444724ce599ca33a467288fd09c21314479809706fd33a647d8a7899cf05ac0ec4ce58a86239430e8a808ff30b7c3fc8af099b7023413e4cd9950a077c0f1879105ce32da66bc1610d6e0712488c91111cd334e50587a299a3))) (q (ReplayFast.packedGroup 6 0x234c54042f993fa2a1a050c09301410bd61b58cc2859f103442542b7862a224a146c66b150106be50387b0835b1094167410d98222fc2079caff150d03be011801f03d9020629283a080830af4554402d85b61f0c130402987c60f744288a81008200a417a80ef008200a43918a7b005a0f541e683dd07ca0c3c18a810d04fa02041878315021a09f40778041005200b41ea83dd01e6025c1ee83cd07aa0104016802901de0c54187810d04fa03cc2b581b50e4629ec53e8ba3124626b449682290dd206bc1c28b890fda0b7c4a1880d128e2c3a040ca79010228c45d18495045230bc4ff40818e4629ec53c8097131e29f40b8828d064e0c9415b81d7010232fc0d6852b1706291438a8b2b07050a363918a7b14fa18740d28b89075e1eec17c87150f8226b414642f994f20a4c0ad859d11662e3217acbbf150504b630e8813025a220a15bca7d064e0c94171879103ad0a3638a8a7d02e207e430e89a1053607640eb81ef05b61f6402c839f0f4220f448985d6836b2e8c4918a090dd22f2c4a3894915522c3a0d7ca7b14fa32540b887bb087a07640eb8157064e2a945e78197126604fc5bb83ed0fda052c1bf40f381e6244c5ae40f392461c8c53d81af03f215ac53e829b192a0be414688fb02e2187440d80f30c3a1ba45b6865308a503ce5ae82b70cae2dcc22987e10d9a265441482df12b618a417a80f303690be63918a7b052e292c3cf859d047a15e4171843d17110a3653e829b192a15ac47d81710c3a19142c5881b056e2dcc3f086cd05be256c14682f597123284138843c856f15a43ec81ef107e1952146c503036b13244fe41af91f607e430e8099036a069404c861d051a03cc0d782850a5e195c5ae428d834a026447d861d051a0adc3c08ba2856f0a14307868911a22dcc3ee85b712fe1f845bb428d91f6069414687ab0a1a27fa146c61d0d12317a0fcc921138a00220dac681188106be3d58a01152503ce39181a514f6056c47d861d142e10d40798781137e266a0d2c9c110b9043601683e5015217ca079c435052e16ba077c0410e4629ec5ce8ba2805300a454086eb00822e8a014ca850a4a00b41f183dd07ca043401481b5021a00a402c8041005a29f45408a8502ee14941ea80ef0e4629ec5d18923135a2fd440687e105be10fc25f80f3101a0b7c000861d0a4a247c44787f916ba0c0c41e8a79084e1e14114859681e72a0c027831f183229744b98943152e05842818adb14f223ec5ae883103162484489821d03f222244e885fd13b503be0208a81051a29f4020802d150204340d28b730c3a2a140bb852507aa0f74079827f05160adc48f81af005a0f942d383e314fa04340208a81005206945b98a8502ee14945fa80ef04fa08a42cb87ad15290ade541804f06560ae460c88a310121f540588ba5164a29e45ae856b19e2195466783a6851b2ec453d41b5950e13b43d6852501520bd42d38a7916b906be5ae8a7881e71b9c5d140ef81de03cc21f41a58dd22e8a086ca810c3a01041ea8319021a069448f8b5d14f200fc49189ad0aca20320d2c1a50dd2180c2d186dd056d06960208bf514fa0f8c1ee83d5008200b4542810d004e0be45b98a8106321c8c53d861d123e05dc0eb82cb035e06d43e282bd05162d7453c8bb50b2e1eb458b87b7181104360168a7d07ca2a0430e83dd07aa010418c891f150a06940bb8525079a1c8c53d810d00820f8c01683e515021c8c53d83dd07aa0c6454281a505f20f34079828d17ea29f43dd8a8502ee149416582db072a0b9c3c880a3074a15ac2bb43958c3a247c5428b89197a15ac054883d111e29e413e87ad0b462f8c25c829f0ee504361cd81e30f762fd4464843f014603bc1d2856b14f204342d3839487372fd42b143958f6e09f218cca7d150a05dc2928a8305de12ac19781d70e46110453d8c190f210be653e8a8102ee149454384ed121a1eb4391829b051602a44d68a7b03ae266c15e87e105f21fe436642f995060bbc3dd83aa834b010418a8a83123e2a040d2428d97ea158a0d2cb5d0f1e2a2c53d402d80820694016831500520a345df8a82851b2a0c53e8a85150218740bb891f040a2fd416582db109e29ec5ae8a8a834b16d40208a7d01de03cc1878a8301fe248a0b4c0ad133903fe14d89c7150a149422f404195020f8c1ee885106360c642da804081e3271c495404187ca0f7453e83131506328c0d28171051a0f341f1876d0c4a010448b88ed11f603c453d82f90e2a334c54285250fee208424f8169151a043465582830f221f642b1803101fd0be66518041051a29f41898a830eda189448b88ed11f629e41f283dd07c60f3467a80f114f608a42bb8293127a00f460f8a85146227f209ac61d0fb1043653c8093035a263c0ec8563026a0432114c5031416025c35240f1851a29f4541876d0c4a245c47688fb14f205c404b80f113e22dca078c84f01e20b6c59981ef072a1e2413040f194fa06940b887a3109e2a1416d85250846127c602891d151a15e43284043938e13da020c0411416328c53e831315061db418d817107c6010c4f88a7b103610ac5d240438e2a004c38c868b0b2d0106651828d14fa0c4c541876d0c4a05c402080ad1576247c0218a7d02e22a0c4f88a7b08fa206a021c27f097215645ae809914f203c453d8cc706262a0c48f8ca3051a) (q (ReplayFast.packedGroup 6 0x6ae53e841d19ca0a943b7804b03550fe653c83f90201081e04b8501040e1a92324c64913b12cd627883f111652cc606484c2946f20b441587ed146d20e61f88838827b008c09e4b2b85b6213a3d4c7a914f90f7637083dc964718742ed4b0f86a632622dec5190b7926665058c71050e2cc44cc4b0994f2164c0ca4b0583ce29f2301c2730766180a20cca8519661062107ca7d1622067435c4013802e003c0098a870b12083a57ec50115cf08ec044841f09f11bee5f08bbb13ae1bea520c2a70a2d1abe02a89028aa72a141758b3a89df282c27743c78d5e29043f0827e87870f1c1e18b1087df141c14a83ef0aa52b6e0ce8023003e006c24f8cee95af0a4c2ce4919950a2bd448c45ff94f6054c0a789bd0b1a17fa557ca7d150a127c0874aab8536016442c82fe9473187c22649a79382269c4d143a9887a0a0c51c83a8929f0d4c4a748cb91960b2a54bc7431b3a14d209ec01d05c604f2162ce85195903de14d89c7058a158c1968a7d0ac203dc3c8433d867a0ab217fca8308020bfa093c127007a041a485ca83080e242a54aca8315a20c4c203805701ee14b2547ca8305d20c441964829915a2fb2350c79d0f3e2fec53d44e5935a1f8441444d38a56134c336446f89ca2a1211dc4f315fa11ba05fca7b02be02fc11d404580320084585402f805e011435046d18a06282c368492b92562a3628f8a8c8a2f12bc28b4a8d86a61952537c92b14f9293e29584d705f11eae3cd87ab152525de0248282906f1b64224410f94fa2a143188b17021e1f723a4c40d13be2a644c74633884e18ca3a1c7430e92275c6df441784fa105c5e2463d872618f2417c7e712ee23422c7c82f10d6163c41b4a4b873e0b7c38e4551994a2de206bc0970472154406b4839805220e2522ca0b0d1d0e1e5428283087a0b9c1c381170885290e48e88c903b128e617382e316690cfe29f833e825729e409581008833068413e420f950e150c3e58418837b2a142558c62810729ec4da8082831f33dc686408394f223ec2c981bd031e083a03bc07701060e921b1ca0906c50ff61fe83ad1711195e32b8b76942f0af45d146438e0e190a503c5890d1527f61a78bcc83931fb40e446e599aa142437249cf8f56273a455cc9d14fa29ec64488aa850b16dc14249d18a06025c1bf49cd8a1a2a4c50089fe92ab255428f49c98f76295a272c80509c9267605187909327140c334497f94122f2a4b9c9ad134525563398677015a00b24a7c519151d24f60b0893e9267201414387e716ed1a3e295851f0d1d24ae0b581df0fed24a61fd8b888dd7168437541dd809e078c0ee47dd82ee24744c98c6900ee1f7205fc0bf01860712142c79f0509242e54182eb167d224e4498a7a8d3305840ad8698827704ec07d443388662a1a40dc1711035169639584b909ee118c14d85a4920f2a0c6d98b4d0e95234e543872b0b8123464a18b21127d1c0e35b87028d8726b44cd42698dce1b0a130c26104d201dc3c8468d94721f1c4e2868c8cff19f433f88d11426220a3c0c781150d23365498a1310ed115e13884569157079c2af46c188021b023d9c52b16551ebe3d9826a88db241c23642858bb20a1236dca7b0db626f435b87ae8ceb26d433a40bd83d213b205ac0bd016a1fda453ca7d03c62b9a449c5930d31222616d85b290bb3154540456795021b842b3484b812622aa41bcb3110550ffe3b283fe906b229c542482196462f7a405cc931501199653e8a8502ee127c65980a3147a1992404ca7d0f761fda3fcca5d16ed0eae49282d0827b0d4c21e83aa81ff271c5428a7d05da03fa094c61d123e064206cc0d91505038e094813d01c6233433847f794fa076455581da8ceb1b844cd42638bd2246c3e1861d0ce901d603a807f04c5190e382864303d913962728a8487470b9c1d783a28fbb1ecc3eac16d05051ede48f8b5c8f6327cc5ca478f86a6165a3c0ca0b0b2d1de61f8841c81970c6c0654773883e2a523b6c9bd106d1c6624b84a315211bae435843886630cc41c146dd9506102c1778b3e8d3b39ec4a68e7c8d1323cc624466b973a0a6c22f453d86b6150c29e4265815a17a41324657927e05845da465380ea099a04ac34f012919465eb82608c532afc1da8e1e8c1f2a040a9814f0085183636f88348c07028c61344ef950e13bc27945ff94f61b6c34c45fd8e2a1e7c3ec45fb8a4a0c0a004c9cd0011176e48f8756859b2a1c20f85430599107653c841d19ae0a0a1c6c541071917462e88284801324a400445cd94fa127c4aa45af949e20c21c6c4030719159628f85c28ab717342ed85588a630b7c582430196120c02040c2ef01010fa60b381650ab5068e645842b09d210a4273887107d21de405480848327068c0c9867087d310ac214887109ce02241f88a810c3a257461f83e886430c8465780cf13ba32246438ad71961149e542852714850c2653c803f061113c65378a78836f06dc54244ed929e29f204ec015013907ce3e181f286af0d5c2af44cf98fa29f2250c5fb0bfd11c651e8ca688d317ec234418f831e29ea06ec0dd1505118e0a7860c88bf325453e443f90162a1221acce714f90fde4858aae80e312ac03843dd98a62a021d3cc7315010e866098a8087370fdc5ab4395899e2a1a1b5c4f1150d0cae14d89d0864f109c10589c8864b2a1c29884ec8633) (ReplayFast.packedGroup 6 0x6e435a85e70bb22bb239ec0f1113a0af22f3ca850372179c2cf44c7898e1cf2142c16705091b2e36586c292a3067c18c46cb83021ffa2cfc16302ca21da183cceb15d506e65428803138e1b2c0dc83068a1f2d1c4c8859f03ce321c376827889e72d64588850f09e51cb638a8cd28c9b1b8418c45d98a56254405e8940858b39ec5428e6b0ae21c3c534875d1d9a0b122cfc2f704f110ce543841f0a8610ca130c87103b7169c2c4417d91f61ffc0be859f0c9a1cb42ec888282e309f4616817104c2076a1bac31306e92e6e30888d8972b20144418b9391a2140c5e04b8d91f62d3a4d4c6e113510dbe505836e948b0e5c52284f8970330f456d4b7b9b4a215a575c2f715d52da617b86f884db3374136469b830e060c34d4b65833e0a323efcb9b0fbd2d5e0bb84ab043d2d364b7872688cf29ec35b8466963b0c4c3914b1b85be043242bca670afd0fce53d86b707e5199e3338b5c8937103402c885709352c661018b7a8e371c6c54345c5950a14643d684488aeb14ac2ba85c495f723ec26d4aed883e2f22385cceb0a121c2a56dc94b15b52bae6798aa78a122d9a544ccd508d9278e0d38a7c9017025c4f14653895e202a03fc07f0ca5274e4b781ec93071b9c4cd45d18f3e17421eac40d07aa238a485ca83065e23ae2558a7c8fff09fc3ff880c8be7181c53b400f801e1f2c0aa4285850a29e2053c0a70be5236647d89609197369c315489d95061fea1ffc3d71d0a0ffa222ca85097e2bec222489386aa2d923fec91b0c3a1f0c58e40c9819231d2277c50309dd1fce3f98a868eeb1f843ba41a9835229f23cdce8d13163a3a3a6c51919711c9e5a68aa68d67312c2bb874c8d3318143fe8a7c8b9718143cd8c0e8b670bbc292840b16d1169613987268b33190c5e9457f8d5a2b6c2bbc9d71b750b061608ae9065d14ee1498a7b0e462a0226fc61d13a5023e0548355011d126e1718aea890b01745d9447b8f1a09f223bc40d080223aa1f9ca7b137a224a1e1ca7907e215da00bca83002e0054451890a874f254c5d64393815621e456c89828703081416d844c85930e4c5db8c9d0c79087e4658a7c832b2c6407c84be82b329f41658563054e0f0c3c840bd8a06282c27940b78fce2e2a033cb8d069e2d5c23d848508ee2bb429d854102b2019c5ab85430a8214ec23b848508f62e340ac82db069e2a042e58a830dc226d404b83f1017a0e141c187ed0a06250c4d189470cd1019e03383f3150229e43d2859305b6172c54189b5017a2c6c24d8c4d032a026410a838118b1019e5408a790f4a164c2e58a8305b629f41a786e1136a18442b38205017a22144d389a3138a0e9c3f68a7905b629f41a785cb150610044da86b300ce2a0c200800105d21692033c0670512015425c852d016e0a442bf821e80cf26d43598a79069e09f43df859900ce2ccc5c989430b6e25d416443a78d320552164c89d09bd02f605e8a7c82b32a042e583a714f20fc404b8a7d069e2a0c370878d11b2016402780550b661ca43958be900021f84403827d02c205641648b9491b32a042e583a714f21e341f8809714fa0d3c54184010dc226d45478b810ac60b7c0f4838507061fb428182c911b2058440382890d9a2a225cac43d07050e9e54086e1074d2e365ab8a810b962a0c1b08a7c96af2d5c3708a8088db1be45b38508843f164c2d7846d043d0dee60a898506f52de65bc889102fd2e0e200801d05c627f205ec3b3075e02f24cfc91311de23b24b8cbd311221bca10ac503042a25c2210c29b094a267a1ddc1e303be1b02175c42105d6243a1dbc791076e0eec58846b994fa07a435c41cb83962a4a5b9c35316d90d1648d8c6a855b0ab41a2857886832fb454b42ad855a0d025afc5ff16bd26463ee899096db146c1018afc83ab1fac4798830809729f40ec81d502da012c21e4b298b2623ec4154b05881a1014471427b950218742b4427999d61424136ccf30715097e542817708f108fe13c826d04be09ec286823e82ff05fc5db8c9d0d7d20a637682f7160a321a39bc73710512bfe3b987dd0e7226445b6492b925629f256dcdd717712b3e6eb8c348e9b375c3a647b59baa30d237ec6fd17751d0e3da874294cf1ed46e045358a6a1d0a50cc5351b8122966858bc686430c84670400b8642002a067c0cf19c11f760678ce28ee7033c00546ef914a1bba379c8a50de51bb64528cde87270e4c376472f87261cba0bfc17f0dd919963ee8a7c81c702a433240df81be038a0dbc165036d185e5678a8305fe05cc45143c7878e2c52250c5430ee5027600c809c86af12841ab45bd8b7a2a122adcaff150d011600f8044895f185c2ad433f895e0cfa41cc34f10711e1e3c38a8693eb2ca454349d1941227424d9c61113e919ce50c8a66883b107454043dd87ba2a0208ec05905b6047433948ff95b629f23bdc2db015a046c33c423b84762a1a34bc9b311fe1a5a38fc5e30e3e1dea40dc1ff1035118e0a98462969f246c4764b3f8f22158a59cc8ef11cd208664e8321058e2ce468a82dd17da2d3c4108b3e90531ce44144b6d97da0b72414c82905b92d5e4da899a969f338c4c84b4782fe1cba59fcce319be18e20c7cceb0a12063a59cc00b19c61ce24f6c7c313d92c9e1b08b468c93271c49146018c02192234acc2b0d2a30a24ecc8fb0c22239220ec79d164d))))) (q (q (q (ReplayFast.packedGroup 6 0x29e45e589ad17ea1fac44f882508f10e5630a85d50cbe0a7a03fc67500fe2e8a1c3c913167101fe1c38a7b0c3a29e402c8715033e2784541830909a62e9438784e109c601fc471892d19e22cfa1c3c30913c22a0c1b7c66109ba2e9219dc9af133509de680827719fd05ee01180210e4d059e0b3817b16810cce00c801b0e4d0cc60098ba4864b18dc356430b80262e92184c01317490bee54387150f010a1e5a481ec843f367461b862b159d085e6f683b50ecd004e0098202830f23e433941839d1a3a3c55e896d13161a1a0c0c353087a295a0b8c84b070d036e3d089ab0ded02f63d688630b4d01fe049807f01460ecc5ed80c680ef21644d0401381b601dc5428013177e26b447986750d86060405e830b0b560ccc1848c4881b7004c10f8187135a060c06d8a7b00ee2a14361819f177e2a0c49680590c3a085c009821f030e26b40c180db00ee2a1453d86c3033e2efc541892d14f201642f38bbf150610040c389ad0306036c53d82b70c3a260c496805912361b2c14585e5107200a428f87fd030a0cb464082db05d205c210bcc5b042d087e009821f0cea29ea10fc077150a004c5df8a8300b21b0c0cf821f002601dc54289ad130629e4365862314a21c4c4d68c5b10f62c0c1ad80991729087e496861d042f158c0ef821e817b1fac47980bc8027085c0098b22842f004c10b8c470025085e541861d06c229ec59384a500b2179c4ae4189938e13da05ec189030626b44194013802629ec3ce89bd0d6e1a6c2ff8077150a0d4c28f80bd12761f845ba84d10ca621da009c217002616840ce80591506129430e856303be087a009c013050e187458688e2850f085c03b8a7900b21a2c215828709920bea143ca850a9a13fc54184a50a3e0d4c05e819d08fa220c2b18ccb14ea0a440ef8791151a0cec14342fb9506129428f8353033a158c66581df0f762c3c52b80a301521e443318c6c850f102427942618ac609744e442178026316a0b1c80f0ce61452009c01306b601dc5428163094a11cc36885a1050e220a0b1c077150a004c5618a7b14f203c4373819f030209841ad80590b42179c54289ad105e1ffc0b1821684c3016435a89ad07e20d6c2d0856303c60bec143842908560982143c873095e1cf210bcb03050d004e53c83f106b6016454184a50626085c53c835b150612941f88077150a01643968012842f100462b861d151e03440698a3d0bce29ec3ce86b70dc20f7457789eb16bd004e54183130802315c0098a8f10e101de03b8217135a01645d8899b095a29ec0cf89030ac6187462d821f1506278210fc1e3151a208a10bc41f0d1507ee30e882281b71e74370870280ef036c623807681b70d6c2778a7907e20c9406d817700ee29e40fd851b07e20d6c0bb89ad00b212ac15b821f083e218c3d6828b011a021c4c1899b0d96067c11241fb83f6107c212842710c6313c2cf82db042e1b9c5d14217950629e41ca87151746085a192ca7b153a1fb440541fb9506146c1ad84ef02ee26b462283250eea12b42d085a30662057435889830e7a07ec58a433184fe28545818447055724244084225832a2cfa10fc51b06b60164622821f0dce22245ab421f80b20d6c46284fb09fe146c1928c45056e12ac27789ad0f4627fc12f87330aa62c5c16f880d0c4a087c14582bd1112119a10fc177185a09f437a83f3130e11443e887d905561e5c3d0849881b701dc06d8394842f223c15e8619051621ec14f864c81b71c241b740778a320d9405e89ad072a1c5403b87eb12fe22a44ff8c230eda2ea44a9822514f6085c1ca80770fd625fc38a851906ca02f44ff8953135a2ea451780db0a32128206dcba31342060406d8c0b1571085e0fd8ba31342060410d822d01b6149c5548ab9148e226c30c85d50a921f0419585eb0b42085c45d41fb82ee26b42568059083e0c040ce88f70b42158c0f1882481b7086c0fd884d06560c342a389d480ef0e544d684ad06ca146453c805907e21bec03b8395135a12b438a851906ca016428084f915ce2e8c0cf89030f86243453c886307e20d9430e829f0662026404684810f5a0af415b880d109a2a0a03bc17700ee05dc4d684ad06ca146402c8ae7033a036c27f84fb0ac60b2c0f287bb054e1f6c08683fb05ce26741d240779746067c10f89030ac6179c15381e315062efc36d81e306ca13245ac88c907f601dc40b46db90961b6a37dca7b09422ec236dc79118ee2c3a35ac31b0f99193613e803b0b35167e02c829b043d119e4d68177095a087a1f9cc2511c1076e25585e6835319344a88a7a815f27641ad80af0a3606a438a84d083531844333879f0d7902be0578ba482fb32141dd40af8c2202ba0b2c3f110e20c4c62b40af82fa147c233871503520fcc2a183530e26168c5428205047605945ba87e110e610a405e805911f600a443e812d08ca1f3405781da88cf199c3cf86bc87e705f447d8ba6835305f45df8a8482fb181435a83531506119c54287130e2a081428f823b02ca1e7c0d48503094a1c4402c89ad105e167c2db817d0ac6117c2f381df097619520d4c1a9033a0fca233c6b50e221c4c5418a850cce119c4a889230536016447d86cb0bce239235ac6110f3e199c35e45e78a3e0eec2b145d98df637d20dccca516f1059653d86db0d6e27aa0b1ca85138e26b4401816302ca) (q (ReplayFast.packedGroup 6 0x1e7c4d984bb0cfe33c449586550f22158c02c877b12f1065e600863d060e2e047068e2315c229a42b6875f157e24d416c8e97124e0a1474240f781aa26b40c381a51246271413086c30dd229ec3358983125a01041da8e011bda34541638c8913ba054457f8bbf13222fb454b85450e9e33ac6d9882f0ae239ac64e8005150e0d4c28f80bd03ce3b3474f84010052179c360892b01ee01641518c150d7e0c1c5c08e0d1c460e640cb861d0f3e16dc09a877b0e26292a0cbcc010c16249c16c83eb14d21d7c49a8e971d0a065c73d42618d260a720a8c041076a38046f68c8913ba0b1c3ee8a7b03ce327406a89ed180218f417b86390ee61ce468a8bed077a2efc54b85450e9e09a43e187091b6626b47358005150e0d4c28f8e9f0c3a248c0c3892d02a21f040d289c508be098402b8c15053a11a461e8adb1c1a388c1cc832500820ed47008ded1912277416387dd14f6079c64e8c010c7a0bdc31c87730e722fb41de8a970a8a1d3c7358db301aa015c60a8469187a2b6c7068e230732001454383530a3e3a7c200892b04b20e7c1778323058a371c1f582d917c236ec6ce8da4864b38ac0ed8ae10eb6145454982c511a2289c4b287e1116e1d6214ecc2b18520fa434a86911199076e48988ef11cd04b668a8005150e01041a983b51bda32244ee8a7b03ce035474f8e0114f22ffc3cf82c9025a2a1473e8661037a27ec7358425182a184c302898513da0c1c2878ceb15fe1d0c2a2874f150e0d4c2558d150a3e02f476681db17d6013c22f8b57033e0b6c22941db86a627ec60a82ef076a147c0f38e01193a182c6d388571c1a388c1cc875d126a3a5c7428a6915c238ac200830300aa066c0ed42859cf6182c4fd8c14825b204c09686c282a738040a942418a3e0834126841681b729bc3fb81e3050901060028a8706a618740028a8714f603540208a8509560bbc0bb8445143a26b44918bcb0482266c335874d14b9010606d8a1d0c3a248c5e586c3034a27144a4897500821c4c4cf87c115250a161db85c28483103420088e282972a140b68aa3088904b653c8605025a26b449188fb11aa061c59081a5138a201433f893f0ba2052a0a9c77102a638320e4ce01076a1d3a0a9c7b50aee2b3a0a8c15102a61ba442941bb8042007c00c8a79019a1de20a5c7e10579038655e879b152503563178a83177e06ec0a58e6b1912277453d8d151b622a0c0028ecd150e3a7c7008a851cfa07246f683b51b3a18dc64e82c710421d2c2a2874f13da18144c880d517da36940708dbb1c1a2f847118029123e23ec16c83990b1e0fac5348e850eca24d474b88b512da19f414283f102ee2a1c1b2851f04061e34405863317ce153c4aa80ed1819072651f8a8281ab29ec0f38c8901a906ee5418bbf029629ec0028a85032f29e4543836b15161e343d6414b9506278206ac30704061afc43c8c14814f0354053413f912e2f72070cdb1150630f41924005800a29ec3708ba2817b028c1d98a56816318142fe407f9256103454c4005974602c4002861d03f206944cf861d0e2a1f040c385d6800b0014200807e8163001438a861d10460e1c47181c3124223e403f81a50f82175a03fc19f150a198425582ef0a4a117c5788ba5151a02a435787ac80a30fc41a783bb03c6077c3d9884b06dd00be0178a82800b00145df8a82805f038464b40058c5e2a0c542852502ee01fc38a8a7b005e1e7c30284b516ca17f41a78a0b135a2fd449181d9123a17e43dd8171000a028c36b840d0772180a002ca8507521e44206800505ce0e8c25f80ad08b219c45ad8940805f2e8c53c840907e20d3c5418a8500fe00bc14880a30766014404986d705be103435486c5086e26543b08a0b03920e12017ca7b033e29e420483f1069e2a14292817717ea052c30e8a8502ee2fd42928a7908121b9c3748a7b033e01fc1a78a0b12460b6c2288791135a00bc2b184670506111c09f84bf05da1c5414f8a8b050629e453d8a850162065c12080bd0b2d052e0ec891d0f221eec1ca8c7708060fec04b8388816329e41f881bb0162104209fc2a70542282c1a78a7b0a4a1c542188a5d018211543fc813f12fe04343f687e1053a052c30c81c714b61f6435087ad0b2d111e16d8a8517ea282c53d819f0dce14940bb8715106a111c06087f90fc20af430c828b0fb20a7c0e386a104fa0c9c2cb44679416102453c8a850e2a011c233859709d202f2233ca83054a2a145fa817700060b6c4d68a0b0a4a01fc2238129055511465428525003a008c17383a3075212fc20687f9107a1f8430c402f85b6282c53d8a850a4a05dc38a87910ac62a940b0894111be0a2c30a87d9053e286c01786a1050629740ab8c1b097d102654189e087731a144fc807487130e241c28b59141d0e961b2864a81cf2ebc07343958e2a282c5fa892316a617e41d4407f8e2a01fc333879f0c0a1af20b8c34f080a2d8203fc72314f601fc0cf86c280ff01fc0b88a8314f6016438a8a0b0d1e0eec496856286df2e0c1414171977e05c219dc56507720eda0b8c1710dc20cea0b8c171135a266a0b8ca7900fe0dbc1f8834f14f6067c38a8a8514162d4c184805917ea158c48181e30b2e131426e817086df29ec38a830914f20dbc54183a5072a0af4554884d12450e96184836f150616845428177141e137453d819f1416) (ReplayFast.packedGroup 6 0x1d20abc013150621bc00289ad0c3a313c5a788ef1396061c17d810d0e261f045498a1316062a1425687a904be0b7c4c58157103a251421b41578cb61684408410d935a260c086899a815f2a14212855280eb01d46744051802629ec3708ca88027043c009854305f5004e00280af02ae0144214810f08560d6c0b2801282af1cb4543401382ae004c17d4157815e23d400240af80a22a1420f82fa80a30014028872d021e2a1c1ad8501072d014617d8a85021e055c29e85330cc22a140ce80af093e2c5c16f86310a3626b40bb80051506064c49289c3132e272c0c680510f2e1e84435886715260aac4c5829112862c5465587e10d6218643e2419395062494249418d932e0a320c4c2db00c9055e0ab8a7b0fd6287435b89bd1275055e0ab80050312043c1f88a7b0d6e26f429e835b12761fb440541898e5a2a1a0abc10f05f62a141ad8b6c815f02bc1844013815e004a087c00518b5043637480da81d318743e1884e81b7223c13f40a580ae0a9454280db02ee029206dc77f150a036c0bb851b0956066410583f281b72a143d6855304f903565c989408163187416840838c222362032c51b02ee1f2c634810f0cca1eb4032819480ff12ac027845f16ae0b6c4a840718c0a00145c6405195061a9c35482df0f5100be42d876b0505003e53c86110dc2020a002c00507ba066a004c2a7071900165d28051135a066c00287150012003c5058a7b033a05dc292849f083e10fc2de8a5f05be2a0c017891f09261aa44cb886b11120aac1488a4280a300140cd80891749003e0cd83dd0336003c38a861d0f82014453d8a0b0012061c03f8071001e247c3fd89b7008501fe541802f123e12cc06d881f087101c6002807f03361c54007861d0f8229ec0d18a0b0f1e01440fc89ad070e058c4a08161174a0014004849f14f6067422f82ef07fa149403f841f1482065c19381af039a0a84225858700e101460cd800501122e92017c005033a00240cd830b01620832007c00f14f6014454189c701e21b9c01786050c320c2448f855c805f066c1a7800f00fe29ec0288a8301e2271c38a8839141600140ce800902ee149424f87c101aa0a5c3cf87a10efa0c2406d8b77162a1f840b084f7051603a454189c7091a122c1f6802f015a2a82074c1bf005200ec57a848881ab0d3c002819d033600240bb8525093e1c543ec820d0bf2173448e843d005e028c3c882e713fa1034249896716da27d2028c34f0336282c38a80d50b2d003e0048005033602244fa895f12ce254c5158a1f08d6003c53d819d14161c5403f8b77162a1f840b086b10c322a943e080511506105440f86730951036e4ab894d01d2124a007c7eb0336282c004871513fe254c4d688d08013066c1ee8005150a066c38a861d0f82282c0c3800f0012247c0868a85001e1fec53d891f01b626dc0c4410d8dd62e940448157021a10e44f284b2821b066c505807f000a02240ab88390872219c4328869095210ec0c689990a1a064c157400f974a001403f8a8303362a1453d87150c3a1f0406d8a0b0f1e1a3c05e84a5030e067411f88e3122633c42eb81630f2226e458a87ed0fc2058417a8aa5138211942b184f7001e01541458c3881b7066c50587150f1e2e9406ac07f07e20adc20080290336282c38a868f017a0014252819d0112065c19f8c5701a2036c22f80f70b12291454682a1091213ec06a848b05d204320d1c61d03461fac11f89bf11a2267c0b1426991fa0fc425941a38c3a11742ed8089034625741ba8a8283072af43cd82fd0305098614182e7106d094602a8874849b16645c7407194f606741778071199602f41fe835f0f220a0c0608aa484833a3474788b508b62262106c05908c1073628c8353017a107c0388181050602a408f81170cc6155402a8980835f001420f866100e225ec1a982ef07fa01fc0bb819d135a173440488d116b2298a0d4c40f0551066e54380051631065e246839a82af02bc18440db841a082c28f8241082e145c126825101b5055638487c3053d05462928a8306020bbc2008055060504b6152839281ef0d3c2008ccb14de195203fca7900fe2a0c3db407f80fe2e940028a85083e198203fcba500fe2a0c0028a79123e12d42a180af0872219c434812d113a002407b412d800a2c6207bca790e2a0e843cf852f0c2206bc15e85d1039a175a03fca790c2201fc07b841d150d03de002807f06a629e4308879f0ace1074102851f04761adc4d787d30a0625044e286970ae629c203fc07f150e1c54505859680ff001453d819d094a29e43cf80f70e2a14bc16d88a7141627fc2958a6f0d8201fa07bc0051631035613e858902ae0552002c675000901063828707050d001606a8005150e29ec07b8a850cc205dc212861d0082066c0d481f3185a1f2c16d841a808329ec06a8005150e01041a980f7150a147c177812d0cc212ac0bb844507fa02f422f8a5d0956117c4d688d11336260c3f687e10dd209fc14587ad00aa2d5c2b18903054e2d6458740f794f603dc0cf86c281ef01041da8e011bda34541638c8913ba054457f8bbf13222fb454b85450e9e33ac6d989ad0ae239ac64e80d5000a2a1c1a98a7b03ce3b3474f8923030e06944e2826101ee38ac2fb8197124627140d2818701aa187407b86c314f619ac4968151000a2a1c1a9851f017a))) (q (ReplayFast.packedGroup 6 0x10041a981ab011a29e430287c31246147c28085a5173a2a141a9829b0cd613b45468c21159a096405f8843073e25ec3a387450d91012e09b83530a32236c1d784010e9a000c29f853906120edc2558a79150218142a189ad01d6266c0258b9d05b61f0c45385c6809710041778af1015a236c4d68c4f133601dc42a8b9d0cde305c02540eb826e0d4c28c88db05de12ac18486330802140416885fb061e06b4024837901d60ddc03741798dd2266a09ec7310c5104de53c80b0817f057c5c240039502000c5418afb14f1000e001851b06163014213842506b62bf45fa89ad061202fc20082ef0bf6266c53e8b9d077604da05fca790ad501be11b8383173e0dfa001c003150629e43db400386160d944288a81061229f405f830b150a147c20083bb00de000c6f681b480072a145408309000602fc18584010a3e29f41dd806f1d3e0ed46ce8d150a1233ac66a8bff0e5e32740c68cdd19e62d9c6d280cf031e2fb45338a79130a26b409e8301171e30dc0a982850e8214d435981c903ce38042b88e7b1bea382462183e10cea32240c48701030e066a037ca7d0a3e0674252806f0ac504f653e851f06ca15ec66589a10cd6266a05fc56b14f1000e185800306b6214203acd9d1b4a36ec66a8bff04c229e2001ca851502000c390861d14f20fdc3de807383f200bc4cf89cc80072a145198a8114f223ec0018073138e163c17e855680e70c2c1848a79150229f439f856b0e421a6430e878b08020c4c1ad868b0a02119426b82ad017e060421e807314a9000e53c8a81150a29f425287210d320c2430e878b11f60c2c1ad8501146626b4175899700062bec53e8a9515a20b7c363846f02f20a44666406f8a02013c02a8a0700ea02a4037813d0af1062e0c58a7c82af37d4704815718860f843808187047d0c2e5408a7903f9062e0f1804f03ad000e001888b111a062c04c87ed0f610c260078a80860f2a1473d857111850c0e00c802110322b3455b430197fe305412f897085ff28642bf4009894600220cfccd519d614240cf41a9893e150429081a8833f067c5c742fd8c0a1f0c2ef40418e5e33540678c87059222b466e8a7b053a0e2c020896f00a10bde3f685ae85d71f0c54f42d9936a2ca2168ca830956015418a82fe801f29e453d87a5001d0b165408a871466319a161c9c113510ace67586ff0312193c39342af87761fda156ca83009e2f0c29642ab8e42129a154ca790c0a2392153c91b16b90a7e66a8be1186e05ec0f6870a81bb36cc45288bd01b90a7666a86f904150a1e1028566850b033c09a426196e22f84130828515b909866ce8da51b7630dc5f08b4d0c0102ce66a8bff14f21bfc13081670546228405942858546059c2fa426199aa1bfc0bd83330e4e0a0413042638d5a2b6c0bd833305022d9a0c4cbff14f230540c4426192de0ca212fcbff06f629e211fc2b307fd089649c86b284170e2c284419b8eba2ff474b819a839b3a5c0e6419b833622ba0c4c985065105960b2818883e73a5c7378e810399004e0098a80839b058c48a41bf81260ecc1c241bb950a05b422d8478835f04341b441ab83c6077c0f281e1067506360c682c883473a7c304419f97a6274c4b8419b9d2639ac45841998c3627ba0cbc7ed1015064e2558902831304ac0c4418d912215420c4c3691d2e182408641879c3e0f220c2c7691d2905961eb875e82c729a43af41579c1e38920aace0d0ea104d63b987388017002c39c412b9d961c32087cecb0e49043676582c281c702642ac40d584c22a12058c6071719029629583a6813b14ac260899281372aec07140098a460022047c33d055902360118b82801b003404e408396322a1a03fc2eb150901d6100808e80e3172c540405180a21bba032c48d07dd014616486ec802f03340d5401380a2004c00b8005135a260c4cd86e90fbd0146009810f002e0fc430e80050d1a0bec1ad802f135a1b0c24a8187169e1ba415e8b7511de28343e081631526026451288d101aa1fb439a84c7070900be4d289c11341005e0028c4700e2001417d810f07e20d6c03a8051056e005c384861d150a01fc05781770e2612ac017801300a22e744d6899a805f019416d8319057a0bec542851b06b626b440687e105be026c4688501097e218c3d6845b09e1005e30e8a8500ea12ac028810f056e004c00282fb06b60fc404687c300ea187400285e9068a07cc02881550106246c54284ab021e0fc417d8903005e2a1425582b706b60fc4066840703761dbc677801705ca3184485811f023211141c2817319b50236052851b02ee02bc3e5808d173a26b44cd408d80ca0b6c09a87c50162218c3d6808d010e1a8c0568345044902c64d680050c3a246c542807509560bec12f8b3b05be203415e8a0d0bca2c0c39d8185055500be058826306620f8c1ec83e7190200ba041c013000a020c389810c8107004c30e800512362a1403a84ab00a2043c15b82fb06b60fc4041812b015e26b4086899b00ee17940cf81890cdd04ae009861d000a0eac4d680768107004c30e8005123601440878075056e0fc417d80a502aa26b40868077141a02642f487c30c3a02c4066812a80eb004c4d680051506020c30e8a8502ee0bec28d810f06b60fc4028810d133612b41458713141a067c04c819502ae218c3d6898f0076166c14b8155026a) (q (ReplayFast.packedGroup 6 0xed47008bff0e5e33540678c9d031a22b468a8bed1b3a37b466e825f001e079c5448b7b112a0a143a085350a8a1d3c6d28c15130a32243008b711bea00bc1f08e0909c623ec67581ff03f205440598e7b0ae21c043ae818717fa3a5c0878369021a18b41838e6b1cdd003e0078a80809729e403b800300962a040fe81651b3a2ffc3978cd5050a033c53e8c9d031a22b43a08cdd04be012c540800f03ce0a7429a8a79130a30545d888ab1b4a299c11280771c0237b417f81550c0e23ec476892102ea36cc6dd899f1912087c74f83b50006081467582030a12345403881890dfa03840398e7d01b1012e0258a8114f223ec154404b8006080c0018077025e05f453e8077076a38046f68d9d17fe1cbc66a8285019e32740c688ad0e82337412f81e7053a14d42a2874f02ea36cc5be86f914f2000c1028a8110ba181c47d8ceb03fe14240fc8d1502a205140258e7b01ba15c46d281531bea00bc70483e10eba06040cd86471656026407b41819cf629f468a850903ce0ed46f68c9d1c0232240c48701030e2ff474b810f0722043431683071cd639ba0bec00f150105d653c8afb1501059653e820104ae093c12a825300720eec3aa8c2d0fed051664e8a7d14f22614180412f94fa1294100825704aa1d5451e82510b69029e700821680ef29e42b5403994f61b842b7400394f22a04001856b000a29f2001ca8114f204bc53c8003150200e454389ad02f2003c2b5861111f623b44728ba3173a248c14d8a7d10aa0d3c03b8057014e05145018c67150a14ac0c98617031605c20a2c057053619ac014857b059e2034647407794f2000c5408039001e15ac30888fb11da10344728ba3173a327c0a28a03150a01da0a2ca7900062a0401c8a87135a05e4007856b076a23ec64f8bff0e5e33540678a7d193a06344568cdd03ce2ec4644863d053a30544c2855f1b3a0a143a08535124618444768aad16fa08940e48da5081a23945d18b9d05363a7c67585090cd61b945b88145035a149414a85ad0ca905165428e7b0ae234540c480d91bda28245698be312b62032097cafb150501de177817500ed042637f80d99bee38045bd889502c900e65408a7911f6184401c88e48133053c647403980722a0c53c87b6807300e453e8a8100062a1c04c87150b82001204cc00300720b141898a7d094a00e453c8a81000602640ce845f0212102c02b82a50ac604bc5cd855b03520362097c1e503c20d3c004857b0a2601940468a910f2204bc301410997fe1cbc53e8c9d031a1f7466a88ad19ba09e42848ceb19e629e44c2825f182a25c45f28d9d1b4a299c01c8003150e2a0415381810132345406e815303f239ec09a87410a6a1acc0e480091c020674252845f03ce15c41898065011a15e40848c8915e637dc5638e0907c21d740d58ded0f0e17b42be8575054229f41dd87290e561fac50484010c2223ec4d68145080229f42c5846310560164565834302fa158a0a2caf9177a12e45b78595157214c434f82f3028a2fc20d5c3b51cf61c040c38bfd1d2e043c1b4810d0c5a0c1c7358e6e8353140c2d2410994f22a0430888fb0b261e944de8b090212313410a8236830329e43db4165958e1c0439883e102c902660078a80807329f4540803914f215ac002403980720964541403994f223ec540861111ca2a1453c8a7d1502000c0d58099047e015c2058989062600e4053806514fa127c177831310da0d3c0d488fb135a2cdc15a882b02461fb42ca820f030205cc2384259950229e447d84da81332a0453c809911f6184447240999502000c0d5898908020c4c5438a790c2208fc3c587c3150a0bbc53e849f01322a0453c8afa81330cdc19682d100920164467834f150a0bbc39088fb135a02643f08b5d10be20c43558b5481330d3c20087c3150a0bbc39088fb135a118c04c82bd04fe28e428e8a29085a1f9c3bb4099950a0a2c2408af50fae217c04c89f3196d08fe0078a808357096c542823f034229e447d8a8104b229e4542823f14fa332c540861111f62e6c2f986410a4a2a140bb849f05de07ec16881ab066d09660a8825884b729e45408a8311f6136a12cc8fb0c2223920a8ca7d19662a1426d8150847f003c540420f94fa0674177849d0d72083c28884f4843f28144dd89ce817f05ac05f41f980ca29f424f819d199606b20daca871462282417c41ad869e100453e82ef02ee2e244fe83ed089e02fa0d5c4a5123211041e84165830e05920cdc9bd0fc217c20c0c35915c5048e09183ad06860bdc442416597fa05920bac25904b60e7a0abc525062e198c0ba8918826f239c64f890081d72a1417784ab097d01de53e81770a4a0aba025ca7d17fe1cbc64e818d04be29e44c28c15105233cc68a8b66805f38041da82ba80072a04001802f000a29f2017ca790161000e5408a790006184447d88e480072a0453c80eb14fa000c2a186c31b3a000c2a18a8100962a145df8db31a2a2ffc3978cd5019e04dc4d68c9d031a22b45f68b7d19ba0c240f386e1191218f42368da50a7e14e414284bd0a6a089403b870b043e142428085a50a3e0acc6dd829f19d610041a981ab011a07245ce8e7b14f218144c28e9f076a38044d0802f0536271433584ed0ac62a342bd8bd500b20a8c60a877b0d021a0c33e85b7180e055c6f68a110fd103ae5418afa80ef) (ReplayFast.packedGroup 6 0x1f540754117950a127c2118a3a81cf2d9c13b40cd8d7e0512048c78d123100de01b8a8113c100de519800301ce29ec1498a35150a14ac04b83f1069e00dc0668405024e1fc45b5817111fe04ec5ce89ad133500de0738a7b165a2a0430e8a7d0f861ee413d8a330006009c51a8a85145e288c29581170f7604fc0af815b087a00f40e089bf006e087c47d87bd0c76024209fca7d14f61eec1498097069e247c30e81c7163e071401e89bf087a165c25685030bf2240c26d8a37023a21a410c413b94fa2a1467789ad095900de01e83f1012e0a4c1e18a8b01861f241ed8169006d045e001809707e20d3c59680271666165a073cb2d013100d618d81a70069030e01e813a8123152c415407b92d6270c5a54027950201ec30f8027150628cc0018a8514fa1e244f08a7b10c618cc4d68871095a0bb458b407b9466000c04b8b2d0fae28d41a9809114f60a4c54080271506279c542852b14fa004c03d800306a62a040fe83f1135a2a0410f80271506000c59686050ad21ef431d863f0a9620ec0cb883280f727841f88a8b135a22cc25680c30cba1fb403d8b6f05ce045c60185c481ab2e745d1407b91660404141805300f60bb45ee40c38006004c4f980c909d204fa048cb2d0131009e5198a85004e12ac53e40279466000c009819314f60a4c5428a3505de14ac07380270122103457483d508ee277c54c8621012e0d4c280871700a502462958a33150a0bbc00180130326039c0138091000629ec01e8293012e066c061862107ca06cc07d8a6d00620cbc48f88e28187000c01e82930336030a048ca33032629ec0488a3513ce14ac0a582830006004c1498a8505de112406a845909d6132c0d1419b91fa0f340e140c3820e03f403080310f6e0cba013c00314f60a4c542853702be066c26484e909861eb417880c3004e071a0d1cb15012e1b8a0a5c09114662a1451a852b09ce0ea448640e7950207ec5198a85146a0bbc0a584850092000c0c9809113ce2cb42958a7d009e0ce403080971502000c53d829301ce23f426d40e7800603ec08380e703f9052e53e8a811466000c009819314f60a4c54282ef0a56052c1b688d7087a066e1048003011614dc26489f282972cb40c98a7b0a5628cc00187c30c3a1ee41498a8505de066c29b814b00761eb20cdc52b146628d40488a8505de0a0c0cd84e70f5a235c02a8c8283370d4c06a4193965a02620c6c0c11661062e1f8880a81cf29ec1d28401150a0bbc00180d101a6218c5408bf9173a29f40de84ab0886336445189810a161fb436c848501cd02465198a85146a000c295818b14f60d4c04882ef00f232ec36a818d0c421d220c6c40d11c5062e59680988313025c14c8507047103760f880dc830b206c21741818c1e2d120bdcb8113ae1ab20b3c8ef122102be52680ae8027004c53e40e19b3a0382086c8f30c4a258207bc10d030203da0aac0a90b0504f609e80a6823f238c4118581023e25da063c8fb15a9024e04983c50266031a084ce01076a2b0206ec1eb0505029e0538bfd01b903a60bd816702aa093206ec0dd0ec60424074836882fb39ec0be41819cd622c20becbfd1cd615c40f940e9821a03a4735818482eb2ad42e4827e82cb103443f400b8642002a0b1c7ad129d055e5b48aa682ab05ec199828082a705ac22b8651040a1a3a057c8950bee2b8405740e191961762057cb9702c6036407081ae80972a1454182d1015e06f402541518dc231ea0a2cb69041504be1ab86011b4e0b82095c2ab1501048e397818d14f9043e53e8b470371042674c810e81ef3a640d140e99d3218b2070ce97034503767388e8081b33a7c09540b3852e1aea058c157150902660748a80800b251c002407785822a0a006c021001901d6740813d1cdd01ce5438a01144219a2038c7751919012e17784010bf500e647d88e4806720341a34005845a086c195400394fa29e45408003000a02c2007ce01076a2252001c003001e2a1c101400f801e2a0c53c8a8115f5003e53c800f0006181c50487eb040a26b44ff8757133e16bc540807116ee087c110822e801f29e447d8077000608140078a810c2200cc5408a79009601ca019c92300722e8c14d8b9d03fa23b442a8033069e29f402b840b05de240c42f8bd916c2185c0c54033950a00cc18a830f0b6900ce0d289230c2223ec4d68ba311da08c442a820503fa00e45ce829b043e29f402b840b14ea0cb417485b500661654415888100e22732039c8fb0c222392025c04b14f22a040018077001e29ec0328313069e29f4102885d00ae102c4d68073135a0c4c1a78a7b040a217430888fb11da210415a882b0fda165401985b505ea17bc33684650a560eec0e040738a5a048c53e84a500ae0a9407b8c850ac5012e53c8a8100060814308800f11f6164c3d2884f0cb21912007c077076a37b46ce8bff0e5e335414280cf14fa32740c688ad0e8233747008003040a29e460a825f130a181c02584e31502087c68a8bed0a6a15143a7800f03ce2a24039809914f223ec30388e480e73a7c49180710ace2bec0398c890b2e36cc73e860100ea267c3368a01045a12c4070810881330c4c03b840114f2012c53e8003040a217400784e30c0e11ac2b387b7055a02643c582c50b522a1421e8525160102660018205009629e43038a810ace29f403b87b71b66)))) (q (q (ReplayFast.packedGroup 6 0xa4c4ac815b0032008400f8b070a060032042c27d083200040c0406d8006002c1498a83056e022c54281a100da006400f8021160e140c0068a83150a05dc0d08003056e09f43fa807e80db000c0458a850342021c001808b150a068454182b7086605dc2528313012e045457a80d1196a04140b0800b0006022c54281a115060adc219809705ca05dc252829316a208f404280c9150a2a0c172831315ea293c52c84bf0ca231dc220812100da0cdc63c83cb0709032658b80c8820b2a141e983cb135a040424887f5032903465428a8305ca008c19b80bb02221104527850314120d745294087810e025c001803d052603441ed83cb0ad603f2068ca83009e000c01e84a506260a4c2b0848300c221c42b58104810f002c0018283012e2b5a006c0d1010e10bc57b87f5001904565428a8305ca05dc2928a60810b2a1454182e506260914121890f08822bd419b83d30109022e08a800315060adc04584a500160a4c0ce80970b3a08e411a86a502c2045c068811b085e31bc4d68247048612440ee83f117ed046e068891b036a2d741ae8b34822f000c0058a83056e025c3528293046a08e448d84a50626067413e81170626150c217858909f21224122824903621fda08bc1b516ba0fc42098bf706fe013c53680e509a9045628185010ab5022e0058293150e150c0458aef0b120612045ca8701160dc40688c6f0472092c11d41138c3a2a02087c17d150901ae53d8b1100d5042e00c8a6d118e2ca2080cb33022a2742074c505047205241c140e7822a202a06cc057101503365008a8681932a1c334855b09b20b9454240c58a020d4c1c140c1950e19a42cb8205017314ac0028302816729444f440798016335460a810f0b22039a026ccd5009901de1fa8cc1027203ea035c587154901a601f868880af0e0c459807d0d9d014e2818bca809b2f4407480e080732a1c0028c66806f2a1c395866c804f0d8453e400b8026000a003c293099a02ca002c52b14662cb45428003004e00dc54182ef14fa004c25580970016026453d8005009a140c2cb4005946639ac0038a351502009c01b8a7d1a2a32740028b2d013229ec0f38c890c3a1f0c13d8a2f0a5638ac4308db31bda000c0098cd506422a1436e8c15021e22b45f686bf02ae2e040078ae1076a380439b8a97149a17dc54184ab05de39f42cb822700a602bc06c82410306042401c80e100b218044978c010c7e23a2029ca85150612ac17781170066238a026c0c902be12fc05c8232807327e40b28678806710342dc892f11e201244498b54800b29f40138005165a165a002c0071466000c0098097146a00dc5418005062e14ac54282ef022e224c331850302760ebc01981fb150100ce0e188fb0016025c578806900d627cc482805280170a5c13d4005804e28cc5428a35006e2a0c1778db300062cb429580050fe6025c66a8a7d193a367429d800b182a327c20588fb15e2044c08583f8801701e40058b7d152e28d4003802710c20ed47008ded149a367401b8a8314662a1453e84ab193a2cb43f98cd51c560bbc6d98e7d0a5600cc53d8c89058e03540f38a811a2a07ec0fe8af1180218f45b48aa704c622f40078ae107c203640848bd11b8e0c7c12e40338e462a02002c003000a001c5198a85146a00dc54182ef000614ac53e8c9d002612ac66a809700f23054205805715e20cbc089810b023614ec09f8b6100ba24c40828038800b00140058a96800b39ac51a8007004e21841da8e011bda293471580371b662a0c51980031cfa2a142fb804d081a0c746e389b7002636744918b7d0d5a003c0578ae11d1a3a3c12080d9131a001408489db17a2178445e830d006601da005cc9d00263354190800b05ba0ef468b88ad17620b1a03cc321021e22b45f68d17176229ec64481e7019901de01b8a830816305420680071156300454c404d94fa14ac51a8a33150a00dc54182ef00f2235c003802710c22bc41da8ded1c5636cc7008e7d009a03040038a330006004c04b803715062a14255852b146a0bbc03c88d7075e07b45968beb108e013c1f4832f06922e8c4d6810100ee30542d940c1815e000c0098a8509560bbc6ce853b16fa1ab46e383330e4e0c7c29b816d01d62e8406080c51566075c03582f08203321c64486f10fae28da03bcc9d021e335435f855f02ae300468b8611007101361da8e01149a17dc6d98b81001e02bc5708beb01b20ccc084894b17a1001e5198a85146a00dc54182ef004e000c5178a23165a14ac200804d15021f0c0938313061e0d3c4d6892311ae01e403b83f1075a0ebc04b83e504f618742cb8363140a267c3f682d50eee0b5c10e8143096e1eac00381cf116605040804127965a28cc0018a810f8629f400980770a5628d41a780371506100454282ef0956012419a88d70232049c03c80bb004e165c04b8503019102ee19a8049153501de14b8293091e29ea026c52b146a28cc01b80bb02962a0c54282ef028a228c53e84ab00ae0d3c0b984bf009a0ae417881d6809b2a0c20086d91362013403b414b946600dc54286dd14f902ee2958a33006e2a1451a8a8305de05145418a8514fa12ac0b68b130a6e12fc17880ba828b0d9c5ec413f950a05b4255805701d603140e940f784da2df206ccbfd0ec6036407b8368827728cc5428b3313be235a093ca851976) (q (ReplayFast.packedGroup 6 0x1b604b806480af000c0388a8300ae23f41f88c511501015e01680770406010c016800305260d4c4058501012e01641c18071150627cc03e806d050600f43248a8515621edc02b87c915160f9c0b1407794f618bc540406d80861884303806c80e3080c0218501005a000c5408bb114f60d4c04b807100de2412038ca81176229ec4918ba30cd501b604b80d880b3039c1c1402d80b2000c04483f10a0201b4541802d14f901b6189800306ca1e3462b8b6303a1018e4f9805680b32a0402c8a8313c10166001808900b201dc3458429150201b453d861d14fa1e24101851f00e2129403183530a3e290404b82030152099c52b8271087a013c52889e114ea023c4de82990215018e51e8a0700aa158c1a9809711c629444f0840d125e031453a838f00c62f5203bca7f150101c6044847d0d1501b60218203012e14041498ccb18422a0430e806d09ae139c38b8cf111cd01b6044868a80b32a0430e8bf28087004c001402d8012000a012c203040a326c542852502ee000c10081ff0c3a246c471806d14f62cac00e800915050076542807f099d00265408b23069e0fc404c8a8101160094394872b040a01dc01a8a7b00120a4404a81bf060602e428187ed0a4a2a142e78b8b036e1b7c2c24009869e025c1f880991502022c01287290e561e3401a8a7b001200b4004834f07e20264540808b004a08143c6801d150200d45618a7a803b2a14659852515ea2d0c40382df0446099c1c78885003a1fb425c86cc805b0e0c1bf87ed005a27c42e7402d8fda081401a8a7b150a32cc096852502ee2bd452f8b43135e201c16f838f127a00b452481290b4612e43a9401d806a27c453d4009869e0fc448f80991502022c01287290e560814050800900ee00d453d828913c6007425c80430a06141428382f90a561fec00e809707e22a04542849f02ee13f40ca828302de01640eb80dd00e22c6c40640438016025c102838306fe2fdc1d883ad087a1fb43f28299051e1c640c6816b0d9a2a1416f8525097d0096050809900121e3403b803514f62cac0128a81006a2b0c53d4025950a32cc096849f02ee149451e8651041a247c056867701360764165891d196a2bd4012878707e2025c1a78043032a0a6455b81e904260e0a050c03514f6026454080770f1a02845618b2b04062a14659841f147a2aba050c08b15021cac3948b2306ca150c3c6818b140e2dcc3f6828914d62a1204cca81011600d453d87210131022e540803514f60b345618a84810b12e454340778c3a2a0201ac035150101b601a8a8080d7140c4e880ed10890196149815f0cf61f5c5924035806a29f2021c1070d0a03f201ac00d010500760698034801b0d3c001809707e2022c006850501910036001800d007a078c00e801900861e3420c80a10526025c032800900ee030c561806c801b0284045800d069e002c02180030f1a1064149809700ca0fc4042859d01d210f444287ed01961ca439585cf00d6000c1f8800b012e0a4c2ce843d110a01bc281878d02c2056c169827c80d72e4403580f9125101ae004800300160a4c0ce823d04de27c403540cb81160d3c00183f10016025c042806f0fad03261d883828187078c149848b0b0e1f4413a88c080ef007400d80770f6d02161a780850006028448f808b012e01941f88009040a030c0058ad9040a18741498097033a1eec1d883ad087a057c0b582330a06032424b87190fa20afc0a980ad01bd03260b5815f075a0ec40ce83ed086a0534595806a81870e0c3eb40a1811600341a7800b0086000c3c68293012e01941f880090052067454184a508020234061804f0af202842da82e913fa2e2419b816b017e051c1f640c395061294005852d151e023c2da88be814308f42ce815b087a27f413e80e51109022e0068003052606743f58a090142022c00c81e316462a0c1b080c28117000c005800d01160a4c04b815f0cf630c44fb408b8afa1b0404540c399da01b2050c08d01172c8c541408781560a940058293012e15e4050828302be054c2818232810b002c0018085012e1404149854300861a2c2148844810b1c84002866c80db0a4c0ce85a91875010e00182b715062a2c57d401f87e2307a006c00d040608140018c9b0cda2a142958177003e0034102820319362a1424f8a870cda07fc10080031736025c04283f1151616d42098af509b203943eb837e803f2a0c15b807f0b690036036801f0a86010c00f854307be0f3c1f3800d00da000c0058a85093e05dc5438293012e2e6c2ce88b3050604040428195149e2992042ca870eea04343948c908087200c5438c9b0c1e1ca4395871c803f007c5428177093e002c0d0806d001a000c14989ad010a107c65a8a871736025c2ce8042810b007c5428177093e002c0d0800d00da245c0018293033a021404b83f10b5a2e6c545841314ca1e4414185cd0ac61874061811c810b044c619404385260fc454583c31166104c0348283032a0404527401f80da12540788043167a0a2c46988d9003e2a2c2c4401f892a010c34588d2801b000c00582930032007c0108b070a060214001800d06361f3402c80cb0c3a05dc005801900420a4c00f8b070a0609cc036850106e61fd416d82651541021654285010ab50036001800b00320084149801f160e140c4ac815b00da10cc042800b0006) (ReplayFast.packedGroup 6 0x140c4d7800703b61f3c04482f8800b0024715801714f6321c010802b001a29dc0ed8a830dc225cc00284a50a4a0bbc0bb800f002e29ec00686e112e6140c4af82f8801f1984075847d01bd001e3d388f905610016700801315060d844d78e6b0a06142466a89dd019e063c67583b5012e37b43708db30036008c077827117d6345463f80c317da16445268b670bee30f40bd800f15c20014102883f05b60a9463d86d3182a300414b897d1282084434e85dd193a2e5c3058af3039a038403a40058dc21f3c0b580230036004c04b80070b7e2cac146808b045600143d38201003a269c044400d8056002400b8a7b00262a0c1b08097094a1b844da81db001a09c43e7802513d21fb447288f9006608140928381089a08cc3e380b5127a11fc28a81ba806727cc5cc883e804b23f4472400d804200940f68009002e29ec53b8e01002600ac2848cd5190e2774067818f19d62a0c1b083b5012e37b425281350dc238ac6d987270506013c6ce8741120e293401987ed00760c442438c9d0ac615442c8838b16fa1ab40078ae107c2031c600863d001a23f4472400d80b6017c04b8ded01f634540068aa70e1639ec07086ff0212029a01dc01714f626d40048a8314ea231c030805d106220b42d788fd0b1a29b40818007010a2b7c16786cc80670024541801714f60d8404b89e914a10096004801714f62a0c1b08097094a009418b847d062202cc00b8a7b136a1b840048a8305c62eac4d183af0fda00cc2958947026e24f438b8355100d00ce0048a83002e29ec08887ed136a1b841718bab134600dc336807111ca1c5c1aa8815100e126c49e860d12921c72015c01714f61b84056402591c6294463289e880430024541801714f60d841d98013077e25bc1e082911bda321c4ee8cd5019e04d43708e2b1b66028c1398603013e137c0ed809302623054700817f115a07f447281fb180223e40408051073a01045428e7b077a2a5c50189a7149a33ac64e86f317ca30f40bd800f15c20f8401082050cda1f3c0444021860606242898523152234540fa812f15e6013409e401794fa000c4ae800911c6294420680170042002c149820504e602e406b402180161f5c1488021003207f4001809705262a0c0228b2503fe0804336892d135a14ac26f80bd0c06028c1d989e906a2224c09980810fda0b54616805501a22a142b1893d05ae00ac0f28805069a1584443834a802f238c206895d000629440fe8a7d012e37b41498d9d1c56002454184df002e081403e8099125a26b401289ad150624b423a800b0526025c04c807d00e2103401d852505de2bc4054804705de06843318032808f248c0bc89630e3900ee70083b50e4e36cc2848c0100d633546758c9d024616441c58b7d0d5a22545708e6b0e5e033c09a8741120e29342fb810f02122f4445e8d1516cd009654286610a4a0bbc0bb8af1097e02a406f80b105e2285c22f87e114ba1fe449e8094802f0ed47008c010e5e002c66a80cf026a025c6f682931b662a0c3eb89e90fda00e40358b250e8239ac0b0815f02b6241c336892d135a24fc39381ef002e2a0c1778177014a20040f1804f01aa158a00bc01719960a0c32a8c6100aa224a00bca850ae239ec2848ceb19aa2ec40578047058e1ab40c780f6801b29f414b81250b62114c292830305b605dc3d781551479002601c800914f6005c0068025006a25740018a7d012e0a4c09680ab150a03c43fd86e903fa189c06e863519922b24582803b010e224c07a402594fa192401c812d150900360048a7b000600944d68a7d133627840064025923e002453d803511c50026012862f00061f4c53e800900ca0214471884910190196001862f14fa00240b387d31396270c370807b11f201945a58a930f7e1e5203dc0030c5e29f400484b280cb03342cb40258dc2066200bc01700e601f4038891711da0c1447c88ef111e036c49b82bd142e270c4e58035152629ec3cc858d01ce114a00bc91711da0c1400185c1150a009417d80730cda165c03f8503012e23bc0328a7d11f623f401a8b2515162e8c0ad8413001a1c5c00b406594f601ec3e940258006001c17d85970a06025c03289f314f618bc0128a7c81cf29ec3e985bb1386272c03981ca81cb0a4c0f18bee80cb025c0328a8680c7018c1bf40df823e2a0a019c91f0065037628f8c8f150d007e00f800281b318940ba40d38016067a002c0050ae903464138a788197025c0808a868193146c294402d86a600b442840c3915a1cdc1a04047993a002c66a83208027004c0014027804e2a1a006ca870dd20a4c01689ad007200343248923150a0a6c0bb8047040a187425c8785101a07dc16f8849109a06442928303097e292432b406d80da2a1a05cc0b9150d00160028a86815b04ac54340a1805a1c6a041c02d0105019e0338a86813b0274543409b84522a1a04cc67b150d02565da8a86811f2ccc543408b8f662a1a044c50d150d01fe5168a8680fb1cac5434077940a2a1a038c729150d01ae397818f019e002c66a4057950e1cac2cb40279762015c3f180271505015e02b89af0ba6009c5414057805a27da023c29b173a002c149802d0f06165c281809707e22c94032815b069e1e3404a810105061e442b1804704fa01ac07f402d80ae29ec0168bb11501015e02180571412000c61881611845))) (q (ReplayFast.packedGroup 5 0x6453e8013001a001c00c8365173a1b843248a83000629f415b8293135a24b40348029002a00243c9401b91721c7a00ccae500ad005e15e89ad13350056541840114fa002c003800304061e3428f827d0eaa0ba40518049066a2e2405d8119017e33144bd80528027080c28f830280231874002400f96fe001a006c0070c462fca003c00714f62ec454040079502004400389ad14fa078c0018293007a025c30e899b1342003c5ce829b1506158c25a826919a1001e00680430a02000c149809704062b5c5858a810c3a001a008c00d06b6002c0018293002e00445df89231506006c00f4011801a14045428013002a00440504013950a005c00680130a72002c0018207135a21c41ad8a7d001614041f8809707060a4c60f8177003200f408384ad0062056200dc29b08bd005e4d68b9d1335004e016800d9502004c0068a808027187400b400d80060fc44d68097000a260c4b4862511ba00fc2724007801a001c48f8bbc801b001c0118005012e10f413480c480132a0c00282e3001210345de4009866e04645f98bbd12360d945c44007800e2a0c5f98c1d0119001e0028007012e14041a98058800f0fc447e88e4800b004c0068007000a00245418003150a002c3918ba314f6248c335806d18320a0a009c005005200245418007150a29f40bb89ad0006025c00288eb002604640888b2f0882075404e83f106f9004e5418a8505ca000c19b858107960f4c5de80cb01920652006ca7d001200140038a8502ee000c541852505a20242003c00500122a0c00e8e01000e30043978a791b6639ac0068035062629ec64380130dc2009c1648cd51bda1f7445683f1076a0d3c0468d1501862fb4526806712e6269c53e8c9d158a271431e8c15015a034c675850900f230f40bd80e1112a00bc70483990042033403b801a804302dc2ee864315e61c040c3810f1556257c4a6860d006e0f1a006c01d000e29e40028009150619d45d1892314f629f400580970cd60fc4036808d069e003200ec00714f200140048a830086170407982050a0600741498a7d056e29cc04b809b08260fc4037806314da013c1ed83e5125a158200eca7b0dc20b0c3e989c501e601dc039801b933e1f3c54940078ad6001a007c99b0cd62682003c00500122a0c53e800714f61b8458e89af0842023400d804f001d006e0048005000e29ec53e8003012e0fc41a78039001a05ac138828702a209aa007ca7506920b62003c035150629f40018013012e0fc41a7800700da0234006866b1245003621e8283011e0302003c0350d85001653e8005002e29ec3708ba2800b000c0068005150a005c53d86e1134e) (q (ReplayFast.packedGroup 2 0x653e80090002000c00782b708f50026004867514f500263618017000e185400480170c2a2e74370800d0c922a0c0018a7d0526001c00c89ad029e0a2c0ae8ab50bc60364623892d00d2038c00983651506000c53e82b702b6228c00a401381ca071c0ef850107e2006c5c388a90fde24ca004cc47000e) (ReplayFast.packedGroup 1 0x54080111502020c30e80070002000c5de8bf3123e246c53e804a8007187400240018022000c000867514f5000e5df8a828003000400582070005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240804240000004000800000000000001000a0100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240804240000004000800000000000001000a0100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240804240000004000800000000000001000a0100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 85, 87, 100, 159, 174, 202, 205, 210, 219, 226, 229, 235, 250] 0x40008240804240000004000800000000000001000a0100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
