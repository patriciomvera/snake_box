import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x115195) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0xe618c29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x6604c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c718c7)) (.fork (leaf 0x17626c4581b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d459893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc48831) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x10f1ed)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4c821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452895) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda19426845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b7)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da344668c5)) (.fork (leaf 0xde1b43584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1131a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x1762bc5582b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d42a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac3284d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1541a815)) (.fork (leaf 0x1101b9) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a473869)) (.fork (leaf 0x16629451883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238460881)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c48851)) (.fork (leaf 0xee1d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c4578ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a859)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca19431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59833) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b45588b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba35469895)) (.fork (leaf 0xea1cc2a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b454831) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437869) (leaf 0x123816))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625c49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bf)) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc54831) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3446684d)) (.fork (leaf 0xd618c2582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b839) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x10a163) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1942a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be33c658c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x114a27)) (.fork (leaf 0x1722c454889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62cc51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220430841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x87)) (.fork (leaf 0x1722dc53897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61d439833) (leaf 0x124818))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1141bd) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 29 1 3 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21e434867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4b88f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e2b45588b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235469895)) (.fork (leaf 0xea1cc32835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3646b857)) (.fork (leaf 0x104a07) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc78881)) (.fork (leaf 0x1ea2e45a895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2c45688d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023846f8d9)) (.fork (leaf 0x16625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bb)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea19422825) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a2cc52895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc35867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1161ab) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc35863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e26c4581b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629c51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc31833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba16c2a853)) (.fork (leaf 0x10e1bd) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc51833) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x121892))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21d432855) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2344580d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x14e29451883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e478881)) (.fork (leaf 0x17a2d452835) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c457831) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219431825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22e454889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4888f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c32849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x20238440861)) (.fork (leaf 0x1171bd) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 29 1 5 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x6a054)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xea19431845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762cc5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202304588a1)) (.fork (leaf 0xe619431843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1181ed)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f891) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722d452835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622b45282d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x116a2b)) (.fork (leaf 0x13625449883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b9)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c32863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc56831) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x1161a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee19c2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11518d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5)) (.fork (leaf 0x16a2944a835) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5582f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762b45582b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d439835) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f460881)) (.fork (leaf 0x17a2d452895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437851) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b45288d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x202384688a1)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x63e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c457891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2e45a895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(finish h)⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x10c163) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22c454889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xda19416825)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c54869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x4f01e)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1161bd) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12581a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x1ca29451825) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xca18c22825) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1762b4558a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10e1dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762cc5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c48821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d44a835) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c43786d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2582b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622b45582d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x109145) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a473869)) (.fork (leaf 0x1662ac51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x17e2e45b897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61d439863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x10f1bd) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b5)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f821) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc56891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1b435863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca33462845)) (.fork (leaf 0xd219422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762bc5588b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d432835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109151) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba1540e815)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15629451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467851)) (.fork (leaf 0xee1d439863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2f45682d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8b1)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10d1d3)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c457891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2e45a835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc3582f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2b45582d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba15426845)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a31461845)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21dc39857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b42682d) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xea1941a825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32829) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a4c5c244358e8e2cb43bf442d92320a32212c7470841090e1218b7e88470a441e3885511a50ee65be810309a605f2174c2e907711086597877e883f093403280c0883b1a94146441b96fe09340e0823e88332df435186fc882f0e941d0828e882b1b041da4413955e2ac40c0c18116f910465a08b0915322d72207c009168e2aac5938b60881b1e9c1e34405919e311c46943eb95f2315457a43cd80e2093406043c993fa27fc14643c791be236414843bd92e60ef21aac3e907a60d541ab828a877b25dc14843b985c20a2a1dac6a313fe19ea1d7cb7d0e0e30a438043ad909229a450d439d867e0cec145438f87e60e3603380bc868b0b8c17d4343868a0d0c145438ba016406a161c2c31ce10e261618e6e870b0b0c7364383858639aa1c0c2c31cd1042e0858d8686cb042c6c243638216360a1aec10b1b010d4e0858d7e85630ac46bc4351856235da1a7c2b11ae90c961588d7286470ac46b842b5856a356a190c2b51ab10c7e15a8d56863b0ad46aa431b856a354a18bc2d71a050c5616b8d0086270b5c67f430f85ae33f2186c2c919c10b3e1678cd086130b3c66742d185a2330a175c2d119810afe65982eb057e3292183c2eb19410bfe5ba85b0858b2ddc16242b396e60aca17ecb2b10c2295a17dc3e107a50be61a5828a85b3198c3328b9485a72e144238a6914390b364238a6910f10b2e74188631d090b0e73280011ccd05f60be8b7c8577019c02e42b59a9e0a746a842b19ada1aa46b742af9aba2ef46af410b9af60a846be400b801634ac69d400b85f2042c16b8d0505aa33dc1698ce7059e335c15a82b105760b0c16582af0016406480b8c668017002c63a42af855e320a165c2cb19190b0e1618c9a85770aec65542b1856232ea15ac2cd1991042e16b82d505920b3c1688d171a3234246818cf319ea33ac6718cd119860b6415f82b51946329464f8c930216324216cccb305b232ba17ccd1b1a510bae1758c8f052a3242175c2b519250b663248b7a85af33e414f8cfa85ab0b241698ce485930b5416b82c9057e0ad465a8cb7195e328c6528c9f1926042464842d785a2331216ac2cf19a50b4e16982d1059a331a169c2cf19a90b4665e8003197d0b3e665829919990b3615882c919710ac615d82b119510aee16182bb19310b0e16582c319150b2e16582cd202e405463242cd801631ca165c2af19010b2615882bf194d0ac615d82b1192d0aee16182bb19110b0e16182c9202a404c63142c9801631c2161c2af18fd0afe15882b519290ac615d82b1190d0aee15d82bf2026404463042bf801631ba15dc2af18f90ad61588c85056a0aec807900d18b90aee0058c6a856b0abc63c42b185620ad4808900f18bd0ad60058c6c856331ec157cb7718ed002e5b98c6880130024606800a855b0024605800a85530024604800a854f0024603800a854b00245fe800a800f00245ee800a800b00145d28006854300145d18006853f00145d08006800700145cf8006800300045ce8002853b00045cd8002853300045cc8002852b00045cb800285232de45ba8b90851f2ddc5b98b8e851b2dd45bc8b8c85172dcc5bb8b8a8513002c5b88008850f002c5b58008850b002c5b4800885032d6c005427f96aa002a13ecb39001509ee561800a84f32afc00542779576002a132c9eb0015098e4f3800a84a721d4003424990de001a11bc86d000d08d643580068463219c003422b9066000a113c82f0005088e4168002843f20a4001421d904e000a108c8210015083640f800a840f207400542059036002a100c819001507fe35e800683df1aec00341ed8d72001a0f3c6b7000d079635a800683c71acc00341e18d62001a0efc6af000d0776356800683b71aac00341d98cee000a0ebc673000507363378002836719b400141b18c4e001a0d7c625000d06b63108006834f187c00341a38c3a001a0cfc61b000d067630c80068337185c003417b8bde000a0bbc5ed000505d62f5800282e7179c00141718bba001a0b6c5db000d05a62ec800682a7175c00341518ba6001a09fc5d1000d04f62e780068257173400341238b96001a08ac5a30005044e2d080028223167c001410f8b36000a086c5970005042e2ca80028213164c0014107800e16440024105800e163c00240f7800e163400240f3800e162c00240f1800e162400240ef800e161c00240eb8006161400040e98006160c00040e58006160400040df800615fc00040dd800615f400040db800615ec00040d98ae2002206bc56b001103262b08008818f13b400440b989d6002205bc40f001102d6168800481670b3c00240b185960012057c2c9000902ae147800081230a2c000408f850e0002046c2850001022e13f8008811309e40044087822a0012042c1110009020e087800481030434002407f8216001203bc109000901d6082800480b7037c000405981b2000202bc09100090156047800480a70234002405181160012027c087000901360418004809701fc002404980a20002023c04b0009011602480048087011400240418086001201dc0410009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12845c3449f893e2e1a32bc29d0cf50a0e003828286070c0c5c04655894a2e1a329ca1d1709194650f8b848c9f227c5c0464394422e12320c8a1170118ae1568b5c8c5322945c0462780122d82312c7dd16fd188e50b8b848c4308fc5bf424184822dfa30fc65516f5187614c85f28c3719645bd46198c9e2dea30bc65716f518563288b7a8c231f7c5bf460b8ca62dea2b9c7d916fd11363ea8b7e863f00242b943138f1e1132168c31f0626351c68d8d2b1a62347c168809f9a0e027c68443139a560c4a179cb7f0fae30c43ed42ed85da0bcc1454601965a1d1c1a345ff9b7a1c4c6df45fd8662105c1bb443f887e2e122f8c9d710fa234a2d2c29510fe17142d245ef92fe261c5ca45ed89462e1a2d1c5a319610c4e1898d348b3316647ef45eb8b323f722cac59519b916362c68cec808f2e040198047060517a637f8b7c8bcf228c5c045e5814206fc2c443279dae0c9c76c458985320cfc2c445e39c1a1e5470745e19e4625e479245df806e229a059cb81060202cc18145dd8e4206a41488005051d176e72584071c91176670d8e0d17b2383a2ebced711c23b622eac4b100fa1dfa1e8c3d1176e0f6a182c3051701174e40687d48ba318dc3ea45c98b922dea2e7cb8708561736269849a8b030f1c2c08290830b06145be45cb96122c0c5ca45b786620f5a24dc4a317d6126a2d8cb7f0252092c12044218c2610822d3c4db023e129a203c81316f50c565bf824f09ad0c360ea81d305150b5e2038b7b05ab184c32742c996fa1a9c28b42b58252135a158c0f504b20552157cb8102a205b444f40ab852a169202dc05b01560a2a085c3a3073e2e4a005c2af0b4e042c15882cf1ad60ad418a830d00160b2416a82d71a96353468d85b11a0e34f40538cd88b63338467a85b11a1234fc675864316f516c66818cf11a0234546928d2b1a6d0c361868d111a36348a18acd1b062a349469c800b1a99169e0978d94855f369c6d285a7055e365a2d3c2cf1ace0d441b28321825e364a167c3210b4e0c4c69c82cf062a349a2d3cd49062634ac69a4313859e346c69142d1857e3432167c2bf061a344a15fc3130b4e16c416782d10b460afa2d8c59519bd169e2c68cee8b472dec65685c9195d168672b80071cb1167e74880051d25167674f859d1d3e0b9c750459d97022204750459b96f63d3c4f08f50898f131c5c28fb1152a3eba263cb811f5e131c7d84599970a3f6c5878fd88b2f3fec1568ffc862f400c0049004862b0c3468a83170b1a0b54679430d862a165c2ca830c8b2f1634678459599b201cc66d412f9b12362c0978b868b271a9c40387868b2338341178e0e8b1f11542168af08b1b33a42588cea8b171a9c40384348b1301a402e458786660a6c1ba458585220a7c1474583961a1cdc57c4581908a22a22bfc9c1137e2e522bec7910f1e0f1a2bdc8ed172915e646588d50b7a15dc14888e5172915de47188e9052115d65bd86070ca206bc3c2457196fa1c040ee8171052115be5c28a1d1886287a2b6c5670f5211122b5c1ab172507765be851703ba1c022b3c7ab0f5a0f1a2b2c32b06520a3a2b1cb7d10221a8428b456180f60a3a1a3caf118a22be217cc34705f1157e5878b848abb2dec31b880d0c9d02c61c880b1072d156e09484bb02ad078e5be81db03c61bfa2acc1b703720a2a2abc4ab096e2e4a2a5cb870976049424e4547976207ea2a1c11f0a8303b40c4815a8a7b085407681fc8a7706e402e4539842a06dc07181fc8133025404c828a8a6b10cc218828a8a6712b425c8b928a5f27845bd419d96f6194c0ce864e847708ec1228bdb0fc114b650c8b848a57085c147452780e202f2292cf9314da3e52291c98513160a4228ec1f7175a07ea28bc6fd16f9119e2a68466885b246c216451391060a32288c4dd0d4e2cb41e48a568a1f1214530450d8f3a1e5c5ca450b96fe20243a387da89bf20f45c2441396fa104c26f85099782060a283c7a1172914062278af089f7370c6ec421b9c1a086c70744f993ae26ba27ac6070f09133e35284ce89e3304c32c44ef96fe1b0c3ef44ed970e109c26884c489d72184557844089d32e1c21384e789a6131226ec8110c1a1d3c22c44d784762dfa26acb2d0d3e1dfc3c3860d03fe133e59683c90997296c6238a5e89931a0c33d44c589362e1a0d3c19b034e1952261cfc3054e3f12260cbd5047512d679183a71e4912ce57a8c3d15f5110e3538442896318545bd44af9df63c3a254cf5b054a3d72244cfe50911123e4258b8488ff11fc5c0448d93ae122e1a483d088c7118c7f7448988c63fb2243ca6714ca2e52242cb27163e2e5211ecb7f047a2f4411c448396fa11cc236818289031e3c3c4447f917a22d4451447d96922c9c4078b6088f7213c5c2447794b2316c52e446b8e7219ea234c8d5182a234a233c1bb0a2911965c088a11896227a231cfe905523faa230c6a714ad117e408845888bb1d4c3a8828c88b70f245784459965a1a9c3bf444f922e113a22bc7d9187a1f7a22ac74f0e960a32229cbf907a511460bd828c889f24541464187830e2df2226c78918761e02225c1c1047511260d781e50521111e37e8c2d0dfd111646d88dd1729110e5968aaf0efe1d3c3a583c9051a217452b4441919a312c46543d986620f6221fc84b1616286221ec23d16fd08e611c8b7e8877) (ReplayFast.packedGroup 6 0x1f5e4f889f305191f1e41e867a8b0316045c047c58c0e1e443c4c78918561e123d0c9f10f411f0e04e87608aab15342aa8af08f6f064c0cb84168f63093404e81b504891eb6145855901c11eae5348a6b052117ce30185f28f5306fc0de87548ebf13dc3af47a7880e09bc3394033831a00cc34a450997620dca0c0cb7d0a1206023afc75f15e51d66171809b0eb11e8642086b28f3712745e486548a4f0964293479785360a4a08ec02901360474012479585820a4a1c7c7eb012e0e3a3bbc8090fc11dce0e881cf05151dc612c806501791dbe40187e30ce51dae0c4818d082d099e12782670ce51da607e86648ecb06240c6828e8ec309bc127811b048914ee03e80650a751d7e5878b848ebb096407381548eb727bc5c24759805604e401247578c5a18723aac2f505ee0a2a3a6c9f713f20a323a0c4450f2e0f1a39fc9f70e6b216c33d43f587ea26f45c0422b8456088c52b472d9e5a12d2395cb7f0d861f9c312441196fe1b3c31f844c855b26ec15687f108210e167b58f4707091c9e7938f368e4b3c0c78c47239e063c5236bcedd1de50b2e1658ec68d973acc76345a19d663b322cec5a10b391b067098e288d7f384c71746bd865637f235dcde91bf917766f48e0286470c8c6ec412f825e36d22edcd9b1b69167e0978dae8703366c6d7434f861e176c76f430f8596167c76442cb85960c3c1a783811cf50b2e1658eb4861f177418786d71c8117762c286cb1c5516161a986c11c290d4e19586bf1bfd0cae19586bd1bd50cae19186bb1bb50c8e18d83531b890c6e09783231b610aee14c801306860aea097c31b025e367202ec299012a019c0e5805c86530cac47388f1065216122d9c719034217722cccb7f0d9e203431887d488d71b344f9829d0d461a1423544cf81ca0374267459793c616ca263cb510f61102e5a787f4865f2d3c4e3430788160cba163c40b058d0ade20582b6857f0afc69883070b2e351218dc2bf0636131c69944c3898616622d1c5a30b311b762d186dc8e3b3e447d047179f1e3e8238acf911f3d1c4e7c78f9e8e233dc47c1470d9ee23e02383cf3f0b191c167908f328e073c7c79947019e423cc237fcf1f1e611bf677d8f108df73b4c77446f79daa3ba2378ced51dd51bb61c18ebe858738d416146eb9c6e0b0a374ce0b1c3d1b9e7048e1e8dcb382c71043659bc237d2005c00b1ba10d460058dce857f0d4415f8d0e86a3342c69043179fe20c5a190cff11fed0b3e1678db886130b3c6db400b859e002c6dd42d18612367a167c6e506420d941a882d1059e35a2372c3091b451b8e1848da0862f3fd418b44639fce118a2cccfd70b311b767ea85988bd73f4c2f546db9fa217aa261cfad0985168e7d584c28b373e9c2d145959f4a16522c6cf4d0b190e267a5838889533d24254859b1ea912a62548f608bb73b142cfc2cb1d610e0e740838286c739fc1b1435d9cfa0d722cece79069d0b2e1c0859d0b3e39dc1658e868b3f167c74a459d8b3a3a8a161ce4705850c967228324863b390c18e45a19c7e0c3a1c0c6d70702168471e85db1c9916862d08e5a8daf389c365ce110d8337ec35fcde70d7b375c35dcdc106a736b4191c12f1b310c6e6a18306825f165c0978353064635846a0831a825f04bc6c645979a5e131e6858d1c85d7327c175438b993a0baa18bc38b062e165c8004317862e40221c5c38b098e165c7ff44c7862e401a261c4c31f82131c7db44c389863f2a2d1c5a31f7e131c7da45a389863f222cac5951f7a131c7d9459589863f1a2c6c58d0b363d622c6c4a91ec90e261c4859b1ead0e262548f62870b0e142cd8f52870b12a47af438387060e141658e8e870b167c74e43838b3a3aaa1b1c36307060b2c74643838b3e3a6a1b1c59d1d510d761ae836305963a2a1b1c59f1d310d762ce8ea6869f0d3c1ae82cb1d110d762cf8e96869f167475242c385860d3c2ed8e54869f1684731432587120c942ed8e52864b1684730431d870a0c742ed8e50863b168472f430f87060c3c2ed8e4e861f168472e430986120d8c1688d65069d0c260978d90860f0c1c1ae8325063a358a183c12f1b1d0bae187858d0b2a0c2417583070b451ae64fa8b848d6f3ee45588fba8d6b27e4342873f0cad15ee4f08b7a8af31e343c887930f1e15e442b82910b7a233c2bb857a88272abc20940e1853a04cc07e80e08d670004443885d106917de5bf8129062917ce14c85f70be51ac614c806500b91abe5bf880d0ba114be297898f07ad1ab65bf8b4d0ba11aae5c085ad10fe229a2a3c21501da151c29e44c9853a132234cc29900fa017229dc2990a750a96152897f13d9123614c8067066e017223ec9e109190026004847c859b001416643b5853a0ed220ac29d0829126e24d8b868ad30e5c5f38398847f2dfc26b8bc7047d0f9e1f382ad096e15a234ac15717720562349c81500122ad44ef8b60834f069c5bd445788ae2dfa049c29f01251a463808b7c8d1f001c41246878e062df233ec70516f919ee00088348cf3286c5c242a985522cfa33bc00510f119d615685688ce71f6c5bf46718fae2dfa207c9d5081d0a4e00082928cdf22a45c0466d914e2e02332c29d01c1198e15086be8cb30a6402e430186022e02012c2950049060e0c18b7c822f0a8408b417f82fe2df2251c4a3170d127624e8b868943))) (q (q (ReplayFast.packedGroup 6 0x1064499844086d70dac5f9836c90df14a41b640fb96fa03ec0c481828e3b0a8414846b7970a1adc7c6871d12fa21ba1fcc6b707f2254c7738ef91dc221d2168c8ad1b562df46cb88c905a236cc6e347078d6e21ba2d1c6b70b451b8e1fc8706870b254c1fc83848b2b1adc2ca44a987f212a22cec8ad0dc51616449859c86bb224c1ae42eb915a0bac2c28e2e86c7224c1b146ed91261bb2184c8ad061126f645682d0825f0bac456812e859f22b4167430f915a224c175830e85970bac456889305951af645682eb0d790d4e45682eb06a50d3e17588ad11260d3c779459f85d622b42cf49b985d622b42c28e28864722b41758322863722b4175831a857f22b417582be865722b4175832b1c050d9600583648dbb1adc36e44c38d6e130a2cdc6b70b351c464a987108e1b254c386438987f20e222c6c3f91e8216324dbc9531ed904d64a98f6e82030404332404382aa010c0ad4131826204d414545d38ba62dfa4d8c129170d26ae3538aaf0455268614887ab10ae29724cccab10989030e0618ba7018120ee42e883a932f242c486828c93272cb4481cb0b1205263e05a828e82ff05fc5e48186931b2e1c26d8139098900ae1f4802b01790ece2e38aaf11950eae706822d1c1d0b961d583b317250b7e16f82e5051516de1f285b693132dfc126823e930f2cb4353878691d33c0425a88e893031eac4f784ca8fab2dfc3a38b7f0a16202461787d492ff27bc3d5865092fb14947cd497b90920a424bcc4bb025225d624e8c03093d25ce12c80bc92e327444d74965817e2eb4061496380d6085c0fe4961806a0fcc293457396fe15cc312863108b9257e1938ecb1d5a3ada1ecc3e507b11e063c08c330efd255e2bd852f07b6025c3aa48e590121d14472495590f621fc1464453813a093411f43d585c60fa41a8c45307a9002e4568351001623246d4400b8612002a4a9cf670d723da2456cd5d01ea357a449c893115a2e024a8c62f0c1a18724a7c5ff1b2d253604e8878929305ec0ba861887e30fc41fb8b92928f0ff41ee441d96f6181c2ba877f0b8610724a1c7f1116924c64988a5e92830f941ee493f907a14b2319c62f0c660a3249ec029004904f609e81690c29214630f812b0c311f6e5c28b8105221f6c42382530cdd00e63038850804f009c01c8024927710042bd83c711561f72253c4d3094d24e654a8b84846f179c11b8640926f00b40124447888e2df2499c85d0519077e0ef85e880bf01e402f4931846a295a32fc65f0cba2e52496cb7f049e04a421e492985de249620083d0924716f45bd492190ae0b3243bcb81078e21dc14848759dee3c3478d887492132e041e38291108e19ba481c9ef15e923e659688a2915322a433748f79562233a11ccb7f04de08e247ac2e3170123ce0cf81af0c2923be385829091db1aa43c348eb9c1a1e7c70748e99e0e15f678b8f2889eb0f1c2be84f491cb18343bf42bf9a360afa13dc27b1729238e036876491c300dc05e438b85ca0b7c45a42eb871600dc17548d79d6e3b2a394cdbd0e5236fa020c0c1008202f2464cdbd032236fa1dbcf23076e3c92462cf791f1122fe3d182908cfb2df416486a70cf922f66de87211b7d22ee6f28dec917338343d18e0e854b111415245239e46148c79248b78f0a077c3bf483b907619ea270c4e116f9072e0e481cb051522d60de81bf051522ce2de88ce915f36f438c8dbe915b39cc23d8e7487f33d0c1fc8f448cfb04f433e48ab8af610142de8b7a90eb1c1439687071e761c341c48874912f1e3444b48a9981e19b2453c57b119e22962e38b7a91471e3c41148a1805e0a3a44fcd3f1a7a227606680d1051d226e32b828c91330a441de885590aa25ba44bc7931729225678d8f2c80bf017c32c48939ce60aac73a4239826e08e2448c4d10ca9223e01f811c91170544091861490f30f941e94877908e18a243ac7131ede21bc7be88739f163e6a438c13716f921be36e859b08c61b6c1908489062d21b609f816d0c2921ae01b84648f231e44148486984e62e4a433c3d717da0f4a432cded1c011e6e3cd8b8690a7179c61f862889d7171c27548518f221e12427c5fb12b121362d5828c908b2dec4ed8b7b0c26171c30c4843813a0f941eb483f8a5a079c321469b8b5202aa0ffc69b0f1e1e1a0f0c1ff03c21e1a41cc61b1836182a41bc84b02a719040a9866e906b1a9c3098b350efd20ce44988990c8520c65c287ab0fb520be3f384ee905b025c04d828a90572ac424f48299562136c46546b390861aca180cb81097600d41804827851a205405541d183a2073c3aa48258f0e1e1434d8607078d208e34f8786904312c430c432983120ca23cec02f01a202fa3a0c4b10c31139e08f84e681ab0f1c3ce874081a703540698b92903f11346178672903b071c0e2875490372df455782c8903314ec2ac828b00b207d240bc25d049619ca40ac6cf0d9a0a32409c79b16fa1b4424e480b824a0a2a402c4b10c312006401880f090d1ff60ce860b02da1eaa3fdc26f048915c646588cf046215c23fcc6c90d8e0a323fac5ab01551fc601485268fdf0a2c2ac87ec81ff039c07f86648ee3025c3b8453b8696025c29d47ed81ce046433247e5833e06bc30f47df8d8e1322240c69f09011f7614883c710ae23523edcb850c861944423868b05211f664d989bb090d) (ReplayFast.packedGroup 6 0x1bec19284af14e21bfc76786e31dca1c4c77c8ab90e0d1616388858496671c4419246eb8e221baa598c71105850c3e388830e85971c44165434f8e220d3a47bc28f082e0a8c1b9471d8e3a0a3a471c4d111ed147e19982b905250dd61ba83710546238a28cc5190a3e26a2594c9d70ae12c9635086b496472dfc36686ae8ff7092c3fd4923880a248c3ee4b21969a24445784b1f8bc23c4a45dce1b0bb2178c45d4b1997020f1c2c085af10a52c562af8b0d03e92c4e5c384bb02521272539cb7d111229ca397cdbd0e5e36fa587cb7d0b8e20340ee4b099dae23c476c4b038436385a580cb870976204a422c84510222dea57ec5210ce9296644485c5119512f625e89391701224652b8c5714b113b65c38891178a13b257dc00505212bb6307861895d32d3428e42198432084c5c94ae58d4a195a56fc34d15e12b6e5be826f026e0ee2388ce3b04c238e2167c711059e2b546d942cf859e372a56acdbd1b7e36ac5e68da895a33bbc1a68eec91371d3444d4acf867a21e2566cb850d1a212c311c62318ae14b2565c55f16160dc20ecc6610cce0a420bbc17703b20a32279c55f09e62be2564c1b708560402563c07104b207d45e781f2958b00dc12c815c847b101c404823c925b09344964ac38b860a32560c61310a10e36145882d071922462138890957f2e1433c8c410ca12af63168631051926a60c7818b1725013e4d482e707a5012e02780510096024a55dc13704892ae67858f9b1e363e2c7968a6f14212a36198840115192ade6d48380956b2dfc04e824f09832dfc260843c951b0b6c54646279666189a554cb7f049622d426b4aa796fa171c54d47fb836a1fea551cf291e561784789872295432dfc126809909ad2a7e03881f4953b2dfc126809d09ad2a361f083da8c6b2dfc31a8a8c95372df440882c8953302741ea497b970a2c2c3d5897f13f61a244bd419983f62ec40fe4195832a066420b4a979c1a08a47074a9586e62ec41ba4a918a6e19d2546c24d09ad2a2e404844c8dd32c5c15446e58dd21b947068e0f1c0a2f646fc4893970a2c342964801936a241c4d747fd83820912386c09d0c7219c2194c68d01ea1a2c19481588b1b2dec40087fc847708ec33841358b1a04d21aec58d0e190c7618e835c86130c246e54711859e373209ac1350e210e0e09a8f7e86c70d8c44983831d812a1e1b18ebc94e30d8c75d43899e7a0e22050c0a114e1138655b84e08c7718ec5bd46398c722dea3d4c24d0f5207d201fc0f1007d18865bf824d116a1882503c43313262e124bfc97f170927a6126809d026e1fea4b9c55f140d16b62d68972907721ec41d497992f22e1a453c401114d22ae20088aa8d6727c435944e789ce2e1a417c82f16fd204e4098b868edf1dbc5bf473f922a1cfa2fcc73b0bf21d5a07fc11901fd129655884a4875b0eb45c245df8bbe2e021e6c3e507990aee00682ba85c30b842148796920b24644f446c58b561b120bfc17f16f9214e4298b80903f207c5bf47a1920a1e822edc59d0bb52a165958afa950710a4215828a94ff1cf45794a7d8a6a0a4a4acc84b163a256253dc74d15e929e64258b8094ef23fc595890294df3cec1c445178b8e145a01fca6f1709009601f802494eb19fc33c4a738b8a15c2538c0a3051529be3d5868b0cf129463428656949709340fc4a4981421962371c6e30e19291e18d832309f623246d4404b809601340fc42b385560aca4dbcf29095326dc79c84a880a3014402b81f8809f013c02981f891df1c3c4774a4390121f82520c7450e860a3251ec021003e227a51dc80916f528c62eb8b808e4f3b5c5f88ed8870b1c9c1c2488596fe1b0c40386248a2722142894a2f93ae28a62e388ce91032dec4eb86188f071e14613878285cf0b9c4408b80944f37e42f18e011c2d14ae10a852a944b00d412c80ba94470cf4510c5290a291a1e5be869d155e17a461886868fe30f9404d87f092272dfc04e8988921f243c489828c8bb338742ec8df91c01287e4f78a1d8f56297a50dc4290f290c2e14d830a943323ac45c82908d8b1b142d24a17849e055a182cb81060a2f7c1814a158166011c1474a11826a3df23f5c7e70fd62836092815494171fa4547862a8c7f2f7c1b8463d8c7e18f414649f596fe18fc4fa4a0981ea188a23dc39717ca0e52155c2ab08f62e02503c3f300e20dc24fac0df01b627d45bf4a0590121dfa4f6c9ed1709280e5308c2914b527ee5c28b0b13de27b20aac4bb02a927d63f387f90ce127b633c8c230c8514763a38b2d15f9055601a815481c7038c10a851c90bf217c33d49eb961a2bf24f4c9f71105279e073825903e927965c083f30601220e44187c6927f2e14146874d127d0fd61fa89b506d91cae3958b7e84bb27bc5958afc8087097402149e385e619cc203818693c318dc5bd472b900e1caa021c0e70085277607a815888a31f9c3f581568227044c113845093ab3b0c7708ee30bae3abc365486787ca0d0443349cd965a2bc2496c0bd009e02fa2c3cb7f013a24b20d4c331013a10044a041a19b7a36fc0d081a9051d1426199829b0a12161a4e4c15500fe055a4e3cb7b0c16306430b408183ea02040fc497d8b8e182a3cbc33305821e5a4a9c07d0919049e093815488b72cb422d49339a560afa456c39d10f11fd631886c90b861fd243acb7d155e)) (q (ReplayFast.packedGroup 6 0x123e25d8b81097a123c232403f81ee00fa31ac6310c691fce0da89e88ebf1ae43af473384c21fca21bc6b9086d147e4f98732852f0a5c28f47df90fe1fd23a1c74313e61a943ef4b0396062dda0bbc11102ed040660b8100985b06741e34971936a25c2615c6a51409303e69f8d3d181e227a502c613140926e6130824f0ce121264048850823304643ae47fb82361fea2c2c9b90b091f860378092877b1cc43f0431d877a1eac424829085f70cf417d42eb85d60c72388cb7f04961c42614cb7f049607041204c278dfe3c6c3718f2d14de21ce7c28b851ee614944394c2389f61772424c859109219da2bec57d07112e9e0ad8ba702b10b461688a48983b07fc27a4b8d9dc62e3260dc5e31c2d24de16f893698330f1c5174bf19a7e34f45f8889e982f03d43284a8b957a2a2a2fcc60d0bf130563e288a305212f3e2eb8bce825705a409585e88d831b042c24c11878e2d62607c00503b1094e42b825314c13036534885714c12eee08380f3020a26822e8c8090ba1095e0c5825696130e0c7c548e788020b6c4734247848e09122bcc897139e15e2360cbdd0d811cce3998bba95a33b5c76c8b0915a12fa642e83b293ab365c5be8dab11922fa2393cb8d0e4e275218acb7f013a0c52605cecb17ed28ee51d8c06981322d41224c078c7202742264ba196ee086c70b43f99d86175c1fc425384a62e82114c229022d3016017815c980338c45994795837a22d417c879487172dfc1f4809d153a0e2c1a84bff9f2629b47ca4bfd9b8e29225fdc51b0a292fe62d98dbe97ef3b845c64bf5806a285a5f8c2a103b12fbe5338a6516f620342e3860b033a2fb616c87aa97d716f44664be9870213ea2fec0710bf92f9e0e281c705150a0e136828297cb0d244924bb9806e00d4320478f8d3e29ac345878f0cc507de0fb8bb903f12f8e5da8b7a97c313ec6f742c590c60b125efc0e702b92f7627d86ba8e3b0cc42b0c4170ac117ae5538b7a876f3c8c79283b70e3912262f5848893173ae4765471d93161c725edc6bb16b92f667708b8d1e0d2f5e2dd85e897ab2e745e9c00514312f466de8dbf03420a7c5cf4bcf9e26381445d8e31166629c47008e170dee3b3c7168ee5063a1e4475b86fd07f33b2c1fc4b779bde37e45138e0116ed2f3678b89b68ac30e6c1cb82bd0ac12f1e716831c978713ec6f78e00978301e41cc48738e2628444398706977f3e4c5368f94977b3c2478b84b51e51095e12b815697771a945284bb5957a0a342e180aa8acf2dec404841d0c5a17ca206c5670819239e1a483e9013a0f721fdc25f07f62bf236bc60f0bf10c9e1938eac84f71b2c36b4207840e09ea442cb7f0e8e221232bcb7b13b6184c30f44e58d42195a196c85711ce2332183c4e5060e0cb25d4cc2b17512eb66d48bad16f9135e0e1874709ae092c5bf4bad8b3e2eb2420c5c501551cd6420873482d705ac34a4bb393be273c2434bb180aa0a3a1d8c3b7051e3c8c1d88f24975f07145cc4bad89f6253c04f4ba981e604145cd4ba581e203dc5cd497f970a03c407b868b12fd2e8e5c2884910151c66420885d0cf51a1e5be87190d0d2e8611a8b64973f1c6439082909593039c5644b9d9c1a08b47074b9b8f56298426588570d3e0a425ccc0e70cc91a4609581690d212e5e34f84ca97230a7c1484b8f86620d120efc1ed03bd15b62b6829085970b2c36b4b6796fa171c2b14923878e248a5b2c8d118262352568c8e7052109ee132827a8db71b6c2444a47869224a204fcb65013e291a161cad116ce0b0a35bcb670d6d0fe65688b6707f11c1e5b387068daf2b4436b42eb813e2d9417546fd95a21bf2257cad1095d04be04f812e8597027c5b282ca8d7b027c5b286bc86a7027c5b283528b3f027c2cf49b9813e2d944dc4323813e2d94191431b813e0c6a15fc09f057d13ee5b284fa86572d9404f832a86cb2d941b2400b96ca002c6f08df688c72d9c231448996ce12225c6cad11ded2e2e5b28dde94932d946ee479195a23be2030c07900c229222b6c8570fba304c46844f189e2187a206c56d081a11121a7c78f0f210c065c083e906010c3e5b28ad1013e0c3c36b8b69069d2e260e587c29707086c6fc4b798abe01c41b54b779c32379435d4b7580e22c5234dc685112515c62e3819d0ae108961128b928b6b16d434d46bf8d7e0c7253fcb0d14fd2dce2af884b0c852b7e57b8c5915bd2dc6160839496df2dec4eb897c96db18344444b6b833a2ca25b4c7271d852d9e7f08b371fc51ede70385d8832b1edc0ca810a845b08b4114828e96cb374c0e18dd48e932e1c25d879a8387070c3a48b7e96c702741f483d296c315ec1e84b5f94223e2a444c88711120a32405cb8514d2190a096c12d10152d76360858480bb01f419b805c96b72e1453489ec96b3215c4684b5787322ecc1cd496384b2258a5aacd3f1a7a19ac3348b9496a712f424f4933813e24ca581cdef1c022c0a39dca711d9d0d7e1af839a8e731ce439d828c96a31a9c557893092df184c4b74b4f8976127a59fc0f50a5920d64088834930b2dfc1258b7f03820ad2093c029024d1c761d889850e392cf601b80350cd92cee5bf873d05e5159676b85651db12ce618e8e171c592ae6199828a87270e445f983928e2306d412043258e3217a218ec71106390b0e38886e51c0e0b0c70d86ed1c62) (ReplayFast.packedGroup 6 0x1e844c989ef0b621d3c3a5845509ae101c444863b16f6275c2e1867c96db2d742f185848e5b2e047568bf904f62ccc5de8f1b09521c143968f790dc629bc50886b6966311540eb842094f3161435e8a789567175c7574a798bc62d721c5c1df16fe2e1c269852509b63e8c08d8df911fe0e2c3758fcc87173c4c7b98e251192365c4de8dab1b662ff41678df31c0a22ec6008b7f023634ac15f89d516062f1c543800b0dca0d8c7618ecf0de23cd47c2838b130b2e0475685d71d6e3b9437e83f88cfb19f4467816d138d16c61c38993038616c2498cec31bf22e047568bce8ef729e432041df83be1d1c5c38b7f0252077c0e183148cfb2dec44086070ef62e6a0efc1df16fa2acc5538b7a88bf27bc22f41df83be26145be86cf0d9a265a270c25902a9077e0ef8b7d15662a9c5bd41e18efe07843c341df970e31a40ef427b9d86175c13d445f965a2df43538459130e19f40f0c19f03c1077e4c2890709c22dfc5c38ab1153238945be8d97137a36a46d98df9059e24345c38d2b057e0e044f48df31c0a2f4c6008b7b1022261c22f8607120e3e8c47f8f131e6a2cb41a68fcd0d4e2e047568a711252365c4de8da91b6627a45be8ec30bae171c76781df1dca0f1c59880f3126215b408a83c89663365c4de82cf001637cc37284630df61bf459884fb16062f1c75b8ecb17ee2ccc78d87050e5a29bc09a887296d722e41d58b8a8f2b2df44038b7b0c6e171c2b18b6d16d508d611a867889c326142708795121a2df44858815154e2dea3cac79506022e1a3cac79518062e1a3cac98516fe02745c385f70252242c48684e116fa2dec2e3879497a722ec5e988bd17f9313e5c382e916252fae6278b868f2b2e1c5c281bf037a1d5424e8795097a0a543a6828d087e07342b14bd39c362f4c5f54c7d8e8e2bd263dc9791701078652f893103c20a424c2cb87060231ec5588b7d16f613745be8aa70592261263dcb8716fe04a41c3809d09ae264c5c24c71916a2a82452c8a511012fae70d88bb07562faa50cca1900062e72627c2e3162530461718b00861b0bd41864387870e2e124a3c3df128d2e7e5bd880d10fa2dec31b89d7145e171c6164985902a0f2441d444385ce12721c3cb87130a2e7c5c38443070e313c4c284d915621c425cfc495086610c44168ace8ecf1cc43b387888e2306ec638811f0e22212c2a68349161614ec28a875513de146c290879b07a231d43fa84bd0af60ff45338b3f16f614cc4d48009000e2b142bf848e870f2e1c2218985189e31a44258ab106922e7c1a48259023e124417a881d02c61d5441680650cb2288c1c385b6973f1e6c1e884bd0af62dec4048b0b13de2cb428e87470012190c63a883b1686159c53387ab05b216f4305863907a60f920b1c1630fd92bb643d887f18a90c365bf830d0629110e5c389850886313c24a86b915622df45bd881106920f44634857b0bd61b342e3883b102a2af4460c60d0c3113ae4ed84ea8e3321844ed83b28d0f171c0ce4605901a1b3440a8abd15d9110e2218c5c88ef20b44a98754888726146278b87088626145c385490692288c40e81c5143620b4567444386922ac46348c7b0e322df423b8443154e2dea23bc34912522ac46348c7b0e322df423b86870b8e2dea221c8070d9e205430284428d0f2df4403881b119e1b3c1e38a4103be261a23bcab1125231ec12c8b7d0d4e15ec1e8849709221a1c2df88c10f5611da343cb7d100e1a9c40d85e9102a0a643aa80e702b61a1c6088b9e98f72df440382e707a215ec5bd85c718f61834316861898f72df42e3887b12aa20542b14c7993ae20243e28c7682d700a40b5893c89f318dc27c4c77878e1f742de8404930b2e1c4c28c5e87133ca41c4416381ce058c0ad4c75951229943214c7385c61d22388cb7f04de1c42638c0e701c12dae5be8b7b101a275c5b54ab596fe04a455a4c6f8af62002636ca871d9d25de0178694872712c41c945c58b8a2df2427c977109d31ae131861898d32dfc09486ea98cf121c5ca8a890ca50b265be88070d9e17041644c6584b2223459f81548c4f2d2c4ec862698c704945cc498596fe02744c248838fae220c1464c618f561f5c52f4c5f961630da564c12515913176294833508cd315e2578a8b184d315614687d70d0a14b22e2c8150b8a0a32627c301170d17162e28807059131364e4828e86032e0417183008eeb1cc41a78774986b2cb45cd4ae996162ba2190c6a712610c5e190831697771a9c61a4ba997522eea5f5c1a117f92db65bd8b6d110121b64368bea8d231a441484a27944e2f1a625cd3f03b234f2624c2bf070131167678c439dca2a2a61fc03507d202f261dc52900e207e261ccd3f01a634f238fc71f172930de4f78ae8986b2cd44308890986737946f685dd174130be12c81f102a9305e78e8f2c834b36f40d28dbe97f316842eb8bf68b0b37941a98b5d17061612112ce0d1c1e16441124b8b97f236f25b9cf9314da3e52598cdbd173e36fa245c40109150dd61f983748dd72dfc0e08a9c86c71bac1b1479196620d8a376c6eb0dd9118e59886ec8643118c19046fd8f221bf2599c7911e192a2e3c88f0a86130c245c542cf859e2e2a524ce33166527a66e48a488bfb0f942fe48fd95162dfa3bbc1c30eed17462e88b7e8e3327c438c473591fa1cd23fac93916e5)))) (q (q (ReplayFast.packedGroup 6 0x2e144c6884b16fa2e1c08f8a0709a632c42158473093e24e429686431746079c5198a2d146e2bd4485834d121a0f445bd857b088217242de811d02fa0a4414584070a761072503c6b9195e3f345a68c3d112226345c38fa316922d0c5038ad7069a0f440d38e231299281e4c98b848eeb133424f41a796fa23246cb89bd1b5636cc5fe8d2b057e27546f78b7b170a212c63a8f73034e2f1c6198ba1007e0fe468d832a87f334fc69e8c4b0cd619a446c8857059a260c5ca41a796f6202476185d71b2e26f41678b7d119236ac6d98bfd1be634ac15f89d51bde381c2ec800b0dca30041b186fb0af63e142928f13023e3cd454384911d9e12ec01a83d51dca20ac31c86fd181a2e941fc8c4b1a363ae42c28c65056231dc45581a70ee926365be8b87023e136c4478c5b1252131450382f891232e145be8b87023e2d3461e8891111e263453b4891995e2df45c3811f169a30f465b8ae315b213a465c88ff10762e144258b7d023e24e4296864317462dec0f3886111fe276c6598999112211040d985bd0b862af465a828c99731e6c2818431086632441f24cb794ee2e124c6cb8709b613144c68431105a22b265ac5f3052132ce2818431086632441f245818a5a190c0f3858089233b0c543849099632e1c21484e683b7076c33c4caf96162e12656cf1307f11e663cc80d484f73ab413d47c790ba1f1a655c00d068632a60348658939b1d1c4e64ca78e8e2bc2646c82d07ca0cc41e94b2196562c824c4cb7f037e26225c1c1c3131100f60c6803d0301172e59686070f1513ee2e58c8c86a724cc2ce8db317fa0e0427d8c331bca0d4c1758b830d7d329631c809d08ad328e5ae858511d6328654b8c0e959b2b345c243bd8c6e0ef264fcb8115261dea64ec7f918f125c643e897099371f7c1464c9987922b921dec8090779325e22e8af2891b20842464c9584b230fa62fc90718bd324e25786fe931b004c00b84331319324641683d290d309ac43448ef91de1c2241bc83717012b3658e8acc97cb15ec1ed4b0785de2c1a566cb8515262b32583cbe50e8e316c4c98b848c2f182c0ce8bec809714ac025828e8c2b185c60f8614812701ac04949c1970a2a4c34189f9087d18ae4e08b43160e18aa041c08303e5323e41683e907b932361548b94990704e464148a991522e0207fc1c501fd322e4648bfc99133e8c2cd4c87838e1ac2642cb850d1229ac32948739f4621ca025c06b009531fe048843318fd315605a852a8a8b15145c94bed94ca299c5f64b4f823e2d3a39cc261017919c658e8c548b4f1f9c39c8670896f12ec2d343fb896e0fea16ac80905a9263626d898d098a320e099828a97cb0bbc62d8be518be2e12640c40107b92f961778be48327064c0cb828e98ff20b41aa4c798e7a1f9c6014c5b920e0d3449248ab91be22aa622c9fd107530ae57b8c5b15e5300e3388c1f0c492fe64f7860097a7385c5244bcf8f3e2bec1164bc98d7624cc4ea416b82d62e1a5decb3518552c0e5388c44930b172422046978442045a248cecf0921139634b867f11351246789898486b300d41f480be83bf225c3c441798c261e120b5c4e5156205e40ef838702d60d642728387120d0d661ac849107a2134c5bd880909762ac42bd8b85170212f43a38ae715ba2bac486890b087e2e9420e893b12aa073451d8ace95db133c4cb416b860213941c381df156205ac0bc49c38f5619e20b5cb8506b2134c558874715ba2bac483890d12162e944e1850516f62024218849508662f2455883d1105a15ec0b5841d0a6a24ec3588aed12a9270e55884d315d62ea456e8ba510962f2424e8c7305ea2074485890715ba1d1c1ac8bc904b2058c3aa882d00ca1ac45bd84b1101210d43c286a5132e2af42e186190c3615ec0ec81af07ae03141e389c30d552bb635285d492630f7c1fe83d68c7721f43988c788b6331cc1ea8431086620b2272cb87156205e43a38fcd03be23246cb84d309b6133426c8b2d0b620d3448388ff18a224344858f351f462e144f7860116922d0c27284b9097a12ec2488b81109618ec1e844e5956205e40ef84d3170a27bc3008b4316922cb45d285b118a223fc483890b121a0d343a38fcd1bf20c044258c7509ca2d0c5a484d313de2cb45588ba5120e242c486834d0e8e1f443e987c1126212541e8857b16f610745cd893b0b7a25544e384cf14ce0b62498c09d04b22f2424e844305ea0bdc45a816315761d545bd816700ca196434a85d5006e1a945da44e59c46139424a83d10af62dec404841d173624ec2de8955099e299c16c89c70c7221e2272c4db0bae134c5c285251ee63e8c7898f351f0a2f24639844309c918ee5c2864314ce2e0463a8ead174a14947b98f851bf226f4167800b0af60ff45bd8d2b044a202415f86e7083a176c5cd893b17fa16f416c8aed1be6271c6f28e050fa637b445d8e230dda24c2272cead04b23b0c4648d97137a0b3c0058b7b1a560afc2ed8bfd1be6381437288bb08c6300437d8a711d9e26145e38b0313aa05bc40a869502b600dc07a84e5176916c65968ab102f21d1c4818b84871722d455d417983be05e42698b8682f3077c0bc8b7f02361baa186c2f7061905e62d881df0c762e1c5c2838b02f2161a33ecee50df918ee0ef8b7f02362e144c981c3062916c60ef8907170e136c5bf811b170a) (q (ReplayFast.packedGroup 6 0x72c11c8aaf0b8e275c1d9885d0c42101c13e8141155109f64eb8b29083218cc0ce420780fa162202dc05b13de2e1202dcb8705c62e04173805b12321f1c5c2405b995e2dfc5a6805b1236081c1c38b7a840f20545c382e3170211742d286c480b72e1c1778aaf195e2dfc5a682f705ea0f141e582e700b6296422e82f30aaa2dd414c87550d5e30c420783530ab20bac63186a914ba295c13e8c97040e155413f8c2b1445081e1038b6e8d5f2dfc5a68a5908ba1abc5bd4c97945e2dea1a9c86310c20d4a5baca59170e0a3414e853b0ea929665c38caf16fe0b8c5c086cf0b4a1b1601b83c1079e149a02dccaf16fe2d345c382e317020f141e584990926016c431886106a615543a9845d102a169436280370a761d743aa405b970e0bbc557805b14b2275c5bd405b995e2dfc5a68b8705ee1174179826119660a643aa853500b601645c28b75192d32ce5c3828d053a14ec3aa4caf96fe18dc5bd4353872212c45bd880d06a532b65c384c5178a19520edcb8514d6076c52f4ca38cfe2afa63ecb8513de2c344184a8593de2a12632c2e710fa1d245c0404b8a5206ec038836d06e2020405a804a98b71d545674a9189722a42619c9db16f52ec65d880c0983708540c4811698331cf45868af897eb0a6c1b64bbb8e8e2dfc09484d697130f940338b8901860dc402a898e97130f94033836c871709341c5430589760c125bbc529067a0db258cc2ab06e500ee0c2803b02f92b8e0378ac3874a0dc24fac4bb17e900ae416802b0515169e5bf8b4d0e7a27d42d34a9f8e7a2c3457a4a7d94fa0a2a53acb2d18f9281e4048aab0c4d00c61f9803111ed27ae3468b0d0ca1275644b87310f1126367cd8f8b142229bc25a8f2c882b1a0c20a433386660a6c1b94977823e127a4a8c55f0a522be2476cb7b157a271a475cb87097a1272368c1290da22dfa45dc87d1831217e126852903822a7a400c1c10a5202023c0c83d10bd1d3e3a386ea8e5b1d3c4a847118e6e2cb41f546bf93de2e121dac7510769079e0f38bc68d7b1cf44f5463f8082105a2ecc977051d159e036837089ff1a3444943758ed60dd2272c0670185124607a868d02b50976586891104b911de5bf87e30ffe19ca1fcc1830d5206041fc4387870e2dfa1fcc8090f010e1e40a86ae807b2df408f84db00790da643e880081a7034c4e34131970221f458c4025826200921b3c63f06dd0d866f68e0711750d7e5578bba86b70d6c1af43538b8e2202195c0dd09c9079e499859d1b662ff46f7832b18360d4a0efc42b085220b20d9c4bb097a10fc5c041a7970a27bc0d3893313a9069e68d8b87169a069c1778ec30bae0b8c7568d97137a0b3c0058b7d119236ac6d98bfd1be61b946f78e070bb21bb437d81b315ce3f3447f8f13121a0d3456b890b05ce3dcc5c28caf1e6a3e8c61e8b491686077c0d98ae71f9a23fc5c38b4d034e32bc7d18b4916860d845c38b4d034e0bbc76185d705c63ab46cb89bd059e002c5be88c91b5636cc5fe8df30dca37bc70385d90dda1bec0d98ae71f9a23fc7898ad705ce3dcc6578f351f4630f45a48b4316ee29245388ecf1dca1bf40f385e316fa23246cb89bd1b5636cc5fe8b771bf22e1442586bf16f634ac35e8c75007e0fe20f3ceb70e5a24ac5bd8d2b10120f946fc8b8510962df44648dab1b2e31d401f83f909ea1af45b685df1c46027429341df9bca30cc5248a711d9e3b9437e81df1bf21aec0f38eb70e5a0d9c3e987d10f822dec04e8259170a212c1f2892b00e2210c05e857b006e2cf420e8ba1176a29d41e343679c462dec6958ca283cf2df44648d97137a36ac6d98bfd1866079a0efc2e31d5a0bd417b82ef17120bac7118f85178e3adc0ef436185de3b0c2eb82e31d5a365c4de82cf00162df44648dab1b662ff46f986e51bde381c2ec86ed0df60bd417b8b891c4630045c2884b1ee63cd45bd8d2b0a4a31d401f83f90656306c5e384911f0a0bae29d8ac90ea906ce6578c3d03662cb457a41e796fa23246d58d971bca1aec35f8b7b1a5623ac54b8c0f05d5077e7e6852514ee32b20d9cb87169a069c17a82f705c60b9c5c2884b195e30f45a48b4316fa2b640d98939092614b432180f503ce0f945bd84771012077c12c881d0a5201c401c81f483bf0f1c3148037103a03d412c852900e20e340fa8c630ec623b20d9c3e5170e2df408f898d10760d2417a82f7170a06cc0ef83490866141429a882d07ae15ec2b3807d0d61077e2f68ab109b2077c3888b8683bf159c2bd8259103a0f5c0b1882c83672e1c177883b170a212c63a8b7d16f60b9c17a834905ee047c44883c7036617b4558838718ee24ec5b289db139e0f5c431882d06c20da41b3839b16ae0e6427f84b113ce20240ef447785ea07440708476931b2e1c26984270bd906ce5c2884b11220f1c1a484330a6a20b414c83d70af622ac20282911302170c1d681b3051922465c280f114d6076c4c041a7995e2d3461e8b4916862df40d38ae315ce2b0a0d3cb4d187a32bc5c28891131a3e8c5c38b4916862df47e68a0709ce27bc19883d1129a388c59681a695870d2443c834907a22dec2bd8b8710762e144258639013a026c04b85350f3624e4296864310122dec22b81cd174206742f98ac297432dec3d58bed0b7a182a519cb87023e1334256849e940f1ae45a68c3d195e) (ReplayFast.packedGroup 6 0x150612c85411142285a1bac37502ad169e48c891b16fe1fe42d349718f5627bc33c496d993a2dfa4a1c4bb03121a5213bc8cb04ee234a0a7cd970296053c08b43f787ee2a42490c77d099524762bd89d707ad243e5bd89db05a9067e3c3819f0efd22ce4598b8691c30f9447048b387ca22ca480c8b5153922ce4598b81159922ce483890b069a243417183d316f622cc5bf873d0fce1fe431c88090c2122ce4838a98815b27bc53f40a7815a029c1b648a38f8a228c27a856c912f18ec40488a2911f2e1c17684c4830f2df40c28bab030d114e0e0845291031d1c521425184a219d242fcb1d0f26260c54082a8902f190c25e897689c3047c270443d880e201c21e480f897a2ac42514589921e16223dfc1670c721efc3e7880f0ace0b8c1778b810b6e2df42bd8b7b0c6218b42e38874901f18dc5bd480180e220023fec33515e51f861718b628f930b9c27444ff952613fa3d2c0050ec9192e620866c8c93092c60445678c720f941a841678c721fec0b34519899a13645c9448b91be1012234c6c509462ac452b43f98d4e23ba0f2c2ef0915059e31c81670f4a07945c78b81066a1f8459687c90f7e1f4c094824f125224c42db8acf07ca2dec2bd840305ce22ac3258335165a23e401c8c1509ea31dc0028857080a11a455885c90c920fe43b587650a32159a325c85f12a201c4076863f8c7e0dc20f2c63716f5059e0b3863716f5059e3d283490fc22cb43e486390f7e1f3c094824f07aa24a45c0821106ce2dec55e86a515ca10d43c380f50c92192c30381e5078e1014173844306a232b41f789c1091e00dc0ae81670dad1f864ff89fd157a2dea3d2cb85049627bc3e487d30f4a157c5968af88f4b18e43d283e5008201c23e3cb2d15f11e963f0834d13de1e943e486390fa61f1c43c8b2d0c022be42c1807100e602045c487548fc327bc3e989cc8f8f21e41f282f512851e9631b8b7a8f472e0425d803501651dee46f88b28e0f2e044da877a89db2e1c17784ec879b02741e647059e0e3c7438286e30e262634383479d85c62e1a239c33115c505f6239817c89ff13fc5c2424396fe093445a82428f330f1c3d5869f14c51e0625a8f288ebf0cc44a0475d80f61f823a7c3c712420a4236bc24b0ff91b165c384d3084e128a20ccb7d0b8e2abc20c423384c208cc22b4009955600221b4c9d706d11876171854681f717242e380fa8c0703ac07280f511362e122facb23085900264ef8008863f100c18f45458a7e151224cc5f50c0618721eec10501ee312c5bd4211970a1ae421985050862140c41686d704222dec1ee82e70eaa0a642d2828d0bee11743628ad900ca1b4a1eec3dd10fa10cc218882d159d08463ae82950a6a10cc218882d09ee141428186b910fe0f7424c82e3165a1d3c108475d852a019429a472d878e101236bc433086220b427b85050a061ae44838aef15ba0f5436b82950a6a019410846d7886610c441686d70eaa241c56742638362068c1e54211970a212c585850116f6170c34c8659096221fc5c2884b0bee202431887851042186c13f89df04c608440d78581151e225c5ca87a503ed1b5e2818505086610c441689970bee2b745778b7b00ca1b4e32c86a510121752362cb0b0a390f762818505086610c441685f707ca0f4c1ee863716f50f761e983dd169a31ba2e0c28d0b82209a18cc57b06321102184c3091b7a0b3c4de8d97179636fa090cb7d02421b4a357c3e513890ce619c891c85ff00dc17f458182a6160231ecc6717090e2e04e838a8b6316c45c3402580220092191c0dd1931079e19181e68c67241c57446058c0a2dea103c1b9040d189e4f58b848c430a143cc4615838e32aa2d2c9f10f8d16264f887808abb31e45bf455591f625c216ac2d516f5151e5a78b86896f0b7425b452f901e189a280cc75170913e66398b8689c72ac4271440f95f2314c57943b58d9a0ed21e7c91b0e590f2e30a8b7a85e30bc444743c58f462f3a1e0cc0316fd0d9e4858c4486a7240436b427f87de14ba037c06f06cd08e606f80eb16561402107c01d003206820e5c023003e068201dc03b170d050601a875c823304643b8828a80b70a8c1d08a94809700dc05e403b80b62df41e782f505ee012c17b82f50ab200ea025cb7f039608e201dcb85169a00ec025873d04b9012e0a082e3170200ec488805b16fa0b9c1e783cb07820d4c03980fd0a4e09643f6802f00961ae459584b280e7157c586807113cd00ee01d8b0d0282016c5be80fd0fda1ae421987108077050414e82e3170209fc31e803b096201cc5bd85c310122202039c14100b62df414e863d01fa2d34146842d08ba1874039854680770b8c5c0827f09f2050402d8b7d05c62e0413f82e707960f141a9813301fa0a741e089ef16f61fb424a820f00762cdc1cc863d169a20243a384f315c6103c14744f996f6050414e83cb078a016c5be82e301fa2d3427c842d08ba01c42a3c7ed0ebe279a27cc39716fa04cc07e8b810fbe1fb4073876b09262e9a207c8170a8d0e661d08a95015e0e621a9cb4d120e26d427c8b7a84ff21744824141879e1d5403e858880b705045bd880d0c6e2e1c17789d70b8e06745b7855d05c62e0402d83c507820f2c1e7824d13ae171c3ce8aaf11761104150886312da09f620b8b568283016c5c382ef05ee0bd41e782e716f6))) (q (q (ReplayFast.packedGroup 6 0xa32103c2f50eaa20b4033869882132cd44b7406987de255a031c20705de05f417382e31702314c1e3840500d2081c1ab82ef188e2ac40be82e705c62e046298b7d078e10142e482b700c60b9c1718b810b4a0a640848123051a1eac2674063965a018c17382ef080a16f45bd4063852221dc4c08005059a24e435483a7023e2734031818280d32df408f8b7d06ae01a41718b81078e0b9c1598ad315ba27bc1ab8c4715622df42e482e317020f1c084812305221eac4c08005059a211c2678aed0d520e9c22781830c86203c3b284fd09ee01e41cb83bb06e10ace15982d30b7a2dea169cc4705c62e041e382e7052221dc166880f074e13dc238406389ee1d940318470858f203c32142b785ce0b8c5c085a505320f1c159810902460a343d584ce85672e0442989390422047c4e64207840e0bbc0be82e705c62e0462983c7080a0adc15942c596562a7a15bc2ef05ce10142de8b7a856727bc62382e317020f1c14882cd05662c2c4938a7485670b8c5c082ef078e311c14882cd074e211c00287ab00260bdc1ce89ef15622df42e482f505ce047c59684cf13021aa40c1876500c60b4c17382b7058e0acc162836f06e6157c1f783bb14ea19b4084844f17810b4e21c8437139a203c0a4814712120fbc1c6420796fe0b9c17782e31702314c5be8137037e2a720bec2e705de0b8c5c083c718a62df451f840505ea0bdc21282d305ce0bbc1718b81078e28fc6158425157e2e1418e8405067e05f42dc810905221f74103884710ae19dc49a83a70f1505f617382ef05c62e041e3840518a630ac51f8425072a21840be88d485a72a0c64183bf05c62e0440782d3052216f45bd43bf98ee2dea18eca4d14a62352103cb810c9611fa0bec5c902fa16f45bd417d8696293c43082e317022afc2af8b8516fa0f1c1738291063a001442382d30cee25744b385a5023e203c241817d0eca101c22a877f15c60efc103478b8abe01a4238c37106de0fbc155866c872b10945c282e705de0b8c5c083c7147e30ac6298b7d080a17241a58b7b0b7a31dc1488c47000a0b4c2f2811f101e11c42378483072a1d922f2c8470cee0e9a212c2e705de0b8c5c083c7080a10944618c7716f5109617382ef05c62e041e38405084a16f45bd442585de0b9c1718b81078e23545c28c2b0522211c33b8291000a2e141718b81108e283c17382ef078e28fc6298b7d023e10142e484d3101624e425184830eca0bdc541846f08e210ac1d3839d072a0bdc5be84d305c62e0417382ef147e2e14423880b1272047c2518a83000a10142e484830eca10ac0be8c45149a293c20380f505ea1094258895b0bca12cc5bf4425884a1cdc3b1878a884b101c212820912c510963bf8425177602845bf4683970a1a0c4f6883d05190e5603c8394941f0b9c17782e317020f1c61584051426283c314866f02460fbc14888570cee01c41d38331159528fe5228a3f11a9314e1e38405155e16fc3ee4c45970e047c3624c2b946e28b446a46b794d6328a1f1cf731ef21ada12dc53704b60f8c33a4c25970a2c2c2804b9988662e62605c2e705de1c624bccb8705c625e2504c3351411290e0d582e485db0fcc521402585160bb4014802488a7114c5bf4c09916a1ac20bccb2f02f1300e08f8035097618740b7815697b727bc5c240b3970200d425d83e905c602ca22ecb7f08ba0e1a5e7c12909812f2e096849e975b2df46d485ff16ad2eae1b08c00818f14cc5c984a3018e2e9a5c4cb0b1709126648d849880df105c037828e96a72eb435d4187830e2df23e3c2410f8d143e243850e8d7b2d4c5c3469b8d362e12217c9ef0d7903fe21780fe8453062407682288def0f9464846f18de21bdc5b48ece92fb25f45bd4aa78b8e2abc36688151113275c42e88891195196e5578aa68c4315ec4eb8349156d0e0649983808ac7184c4ed865a8a0f1b342b140d591ba236c310850701a92de6173872d17012dd65c2884714d2285a4bbc9770bbd2ade3aa83d087370afc55b40af815e02d41cd4b579b662ff216fc2df17012d3e5bd8abd11820a3216fc2df16530fa46484b23980207047114a17942e2e12590cb0d13de2b0a134c26904e22e4a311c623170909060e1874704812c56558851689df2dfc40684ee961f381470d4af9975a2f6a02bcec30bae302a026c04d00ae0e5a477c6c311dd194e3298b8495d32c2c5bc4adf869a0cd456f4ae58a6a317213ec33104f927ae5c08ead14e227aa56cc8030c3d25ee4bd8b8693d73dcc76185d71d9e1bec4f54a618e8e2be22c1cb2d0b0528862af807106d905f6236817c92f7136c16e85468cbb1ae4558846d14c10a1e143865d17d9185e30b8b7a881310245c945f38be625ea504c5491441194e07a8a0918b2194a566cb8513de211c169880b01ea2c52561cb370a9a2be20c3c0f90312061a3b4c0fd0ed205140c2448b8b7a122a548c13f11a92a065c384d105de131253fc8090c2622da068c0d1017529763eb8abe94b30e745fa4a5781fa1fb22c4c28d0a261622521c0710a522fd250bc643184a194a502c6b9164127fe25e84bb10622e0241cc83916f527ae7728c568e3b100438e44f3966e13ca28bc51716f9273655884a2938b1d1c502498d956232b2348cb0f0d21260e5bd880d0c6e2292036c06d158525de62085e691430674305816d0521) (ReplayFast.packedGroup 6 0xcdc55c408790122b02041c087010527ce3418bdd147a2e2a39fc83d0e7d27c641683d48da304ec3688b7c93d3255449d431d96f6171c18e897c8067047c25d80328acb159451849e7812e22b24dfc5db175a365a1cacda9072926e6621876916d23b2a4d9c1290496091203ec07d066e32a24d7c6cd164925de017828e92df0f9429349679c0237b42edc5db17fa27a456a838092c7198430f472b8e621caa470c07111c1256e5c2884716b5255e6118b390d6e24d610d87f492670dc4020898e921323245fe42bd8802007415e827c91fb272c4d989ae918723245ee471d831a062438e489193ea01fc0aa48899616001c28e4357866a15245f3835690930e045ee4821909626d433747f59bf22f72236c8eb08da1af23c8cb7f0c6e142a15fc2bf17fa27a456a8c488eef025c29a439583f636cc4f48bad1b2e31221b2c68117c2365c2ff839484770d9411d45f3921a17ca097c1fb025d1da67738a8a8eaf3b9c59946fd9dce1bf2378ca870de11d165438ed08e1b29c437846c594e23b4235dce1914911ade70c8bc686130c246f846b5861237ca005c30900150b3e1678df08d570b3c6f945dd859e002a04fc09f0bb91a0e04f86ba8d03027c6f745db9266176a2cec9330b390afe15f85da8ce71da45be43f98d860fe2103c331040d18be6018b868c5703dc448461d90922e1a212c0150849180e3418abe8b8303ac44440dd81ba180a2d5cabd0b810cae3a5832a82c714d40b1422f845e2dfa2d2c2ef0351160e4f986b68b0304945cc454592ee2e0224cc62f0931146e2698b1489ff2c2c51044f19636282a26ac4ff17090fde12f83f688d318745c3446789e22dea224c4070962186a143c60d0e8a1d5a142c285050d110e0db8a56846718e4119431995620c62191c87b0b490c760ce869085bf27bc53a42b393de1c4212bc33b063908ee372823a84a7093c5e7423b97561e420fdc2bf0b39076e6fc85e3161d06ce39880e50d8e1a0419141638d72160c5c240c593de2b0a003c00716f501a64d48156800f07ec4cb88c30f0216ac56e8aeb15de2b9c4838c51121a242c1a68b8704ae170c0d985c5023e31142d88b8112aa084424e89cd05ea094c5c2864b03b6096440e800702c61d54416880900ca321c258882109e21e2403481d9035e03141e386aa8367170c5c384bb178a06cc25e8b81170a255442586430a0208ec2e28b851702212c41f8b8705be2e145c0884b0c86299c2808b8704222e8c0048781103a001c404844318c61aa40cf878705661602221c2f50eaa20b464384b1104213c43c4827f055e112216fc2110f020f444cc857b127620240ce423b970a299c25d8b81097a2f1400485c30f0218ac11d810d091e214c4df857f0b1a200c13f809d0ce508ee4dc870d0eee08ea159c2010afd001e52b800684af1ee45c341fb869a23fc4838ae715de2bac56e85ab11860acc40486a5086a12c43c38b87053a03743c082670832047c12b81b3097212b407a81cd170a301c35a844d1262070436b81fb10d1095e5c385b11702084408f87b9033e1b1424e84a30886273423481e109aa1d54266816b18ee24ec43188df012e0aac13f891d072224c459e83ed04ae1512159c29d118616ac575890718a22434485834d0832001e5c38b85023e002429d85b10c961d5416f8ab71702140424e88eb08ce0ff420184b90fea2cfc28d8a670566031c003857e88332df43668418845f1b342e941fb8a3608bc0fd441996fa203420c48c398d22e1a225cb7f0496112a452c24f187d16ae5738907069a16ac46188a516f5230e4e08b810fc22e1a2d5c907069a265c46185ab11fa1f845c348fd97022e1c094830d0fbe2dea2d5c9071186265c486834d013a2d8c1e98b8107de25542d58c9f1709230e4858aef15ce24345bf87f911fa2dea452cb7f0f021f5229fc53f17f509ee13d8b80909312ec5e546158026185241dc445172a2a9446a42df8862140c10882de904701c429481c513cd0d5617183548fbb01c44f347b9869224a23c0cb870f021a945bd86370c720f545c08abd06ce16dc3dc8ace8f8b0d2456781d1040d1ee617b83e506922074294807106e20df41bd8c870a6a288a3c0cb7b0c6e18e41ea8b81183e2cb43dc8b7b0c72307c596829d0ea21e045bd86390c6e0d2443c47b9957a16dc567874706ce0f941a48781103a14a4038843314460dec1b842b384220d2423382b30a3626a408f878b958a123c5d3478186921d5440e85e78baa1ac20d6c3d5170221ec5f4857b0b6d066e0cd81ad0f090fd65c086290bce0aac1fa477f90ba11a20b1c1630bd91d763928aa287f32abc40383f88e6b1ee40d345c596fa2abc2e2472786ce0a32365c0f5174d016e198805a8d330f1c06a88228cb7196c5be467796f62af44244487850e121a325c2ab10960c02319cb8709a6151a312c8ff165e12ca2dcc6b90c65139631b8b4d06d1120e20085b688ff3c4c474447181e603bc40386a711dd0a8e15184bb189911563128c210c2110e678087250f0110de5c28b0d13de31f41488c41007d109641684e4884327c439a822710750efe54888ca87771cc440487c4872b23245be436f8e4e2fda10bc217074a1d721abc529084e145219fcbf7171a2da436542ed85da2f9a18ec3f317e90b4e40886a108410ade5bd862f0c1a2292159c7df1382)) (q (ReplayFast.packedGroup 6 0x2dec2e385c30b7a202439e863b15ae2b8445989970072180c5c081a70f6a147a31dc0e10e7a264a301c469094e1aca189c0e10375052e6008bd31c46380404e8be10702167c4b78d971a7e303c0a5864503060c4a253c4bb05c60f540ef84a689d303845a681bb965a1262070c0e1037613a22a4cf731e2612d461344e9970e047c5bd84e901c20eec2de8b870a0a2c344f78b2d173627344ff44e9970e047c5c380e1103a13a22a3c4c50d7a1ae45ba44f190422e021a1cafb03410bb60e2834305d907563a1842c827f26ec27841238f1e303a08ec13f0246193a070c5c901c22e0408e8b870eb22e045c382e309f231fc180411d823a317a0a3cb8705ba151a043c08716f5047608e85bd16f504760708b81170e04745bd860301c22e045c385c9028e2c341718b87170225ec03189ef169a1cf419a8637023e152425d803507e61e6c4f287a3105613dc155806d007e1d9422889e30d5226840ea8694823b0cf427c811d08d1180e5bd80e107762e045c3811f0a9213e423483010d722ac41558ba90eb9092632e879a8213092408440e181c22e1a240ca2b157d051e04e876081c3051c19e848101c2317408ec4310866125437b40e1828e12042e4811f023a2dec2e381810c06047c0704603886210cc1038c8c828f205c2e48b7b0b7a0eec0a38ab113de30d20a3cb7b07761eac19e811f023a051c35c8431086614d4382882d00be24e45498c410eba2c340028abf0eca1b2a240c5c9090204743018c5c890312042e18b7a890319ac26d8ab116f61cc42de83bb101218ec3d5868b090218345868a5c8cd72dec2e4811d07ca16f431b83bb140e20240a386b9086210cc29a8705105a109415d8a8f151212c4233866b13a9051e08f85ed127231f20a2c2ef035a1ddc64040e187ca13142f682f5028e05140a480e10719180e21884330c051c161dd87048fff0e1c0c0468f8fc61ffc3c6868e902f2e1c2138a088fb72c74425883f136a23ec41b884f0fb5047617b811c8f8b197c30f47c3970e047c2a447999d9618023c8c9ef089e0b1237ccb2d1145060e2e486a90df2060a3bfc3e5105a0bbc6404773984608aa3aecb8505222c3401f4705970a20c458646f5867e3c1a36acdb3121105fe2e486a90df205fa362c5c90dea06440c046b395622e6a338c8c917c1197632e849e8a8f151c5c3442d885a2c3461b425d8e7a2d3412e4603905a254c29a4421927217342108b84835b0bbc0d6460197ee1d5a2e6cb85109619c2163cc6d058d072675b81c88b832f84611454789b6151a0e4c74513710176198894d0f8601740e487548b430f2430045979e021c122a4cb87084e173227ec68b157d12664f78c18892712247d185948873246c3a643bf81e203dc0838436872f21ec39f4305860a2e02191c34907b50c36406897c85ff27bc4448bf8858f310c4af87688457086c59c42279bca255a10fc439095107be038886e83ab12644b641d39b7a36fc0d28a430341073e0ed8de506c106b65c384db1959056675b86c482432d343c841018c720f4a031c063170903f6007877301c101e675c85a080c707540f7822703a603f40318b811156000441685b680c703f409081ad03de03f45bd811f03aa2e041a68227043e2b4c07580df089e2cb44fe885d02022ac43d58b81165a27f442e80630d3e296c21382c680c70f1c14880050bca018c5c080df01d2180a031c2c709fa2afc40b80f50eaa124c031857b072e012403c827f0eca177c0ac412183de000457781ad023e074c0908b7f03822a82090cb7b0c0e2cb43c0880908ce06bc41687c50f0904063cc8b6481fb03f40808c1316f5040611580fd035a04cc21981d5170207bc1a68aef044e087c5738b2d03a627f4090810112721dfc3548bae824315ec42e80df01d62344557880f0cde18a413f884316f62dfc1918a3b02420bfa080c1d5170206b4099843303de0d34577822715a62b9c0e989fd10ba2dec4ef88db11ba22c42bd8b2d10862dfc3c088090a16208c3f487e311462ecc28781cf0201048609085970da908ae07e857b035a04cc21981d5170207bc1a68aef044e087c5698ae703a627f442e88df04562e0446f81330866089c10f8b2d13fa048c31489390efe1aa45d7422b91a22664163830d1086208c5bd878108ee142c3f48bb281fb06b4099843303aa2e040f78227043e217407e88df077e234c407854881fb2dec0f781ad02662bbc596822b0b821aa407e819f080e202461445c1835a04cc2198bae8a93048c31443e1833e2602115c1ad026610cc0f7821f15a627f43d582c7035a003c0f78b2d00020d5c099843304561aa45d7432396fe1e043ea41d583de0d340e982e303aa10cc2a541d5800207520f7c3231702074c00089f105c610cc2a541d390ba03ac06f842d0f421acc4828b8107c201c45bb41ad96f6074c2a481ad084e288a0eac2e307d232420e9c1d316fe1e040d6842703862df455785c7101a27f442e8b2d0d4e2a6c2f48a63182207bc5c0887b16ca0f1c30385cb035e119a0e9c1ad16fa00045bd85490eba074c0ea80a10eaa11f42e0475d835a109c51145498a9206b22e0c5c7155e21745f4844105ce31ea230cb2d08c114465bf873d105d06b65be8b7b035a217455780df0a2231720d6cb7d01d22abc5bd85c70b8210cc0d68001105910e63ae8438866f) (ReplayFast.packedGroup 6 0x6c65c08b2d170e1cf45888b8513de0bfc62f884b16922d0c01f8c2503622dec198803908fe24a41e383670a3d06c6403814b8f66069a0a3cb87165a2dec40483bb028e1f9c0d9812103620f541718639194a1f5408f86c916922d0c3ad8b85161a0cc41e8857b1742052c25d89ed049208745a741b196f6051c0d983bb10122e040d880090fbe2e1458689ef0d1a2a4c0dd8abf18fa24fc5a18a650b7a18b4306856483632e1c5bd81470fce1cf440487810faa18445a68ae70f72018c3fc860d0ece0a1a0b5c1b308fe1f7c39341478e7a2dec40488f907762cb47118b871b2e047c21781471e022e144f7816b028e06c4217416b9f9a05ac0dd8a9f1e6a0f545468b49168611a41a68fa305c618e47618ab107a215ec0a5894917420edc23bc4cf13d105ae5a685ee828f10bc5c3811f0e7a2dec40488f907762cb4588814700122e144f782ff18be2d0c1ea85b105c613e423483310c8a180c31c83d102d603cc2de857b012222845d0840513e22bb402c8a0d022a08ca217c5e31bf2365c4de85dd0dce2dec1dd873d101223e45688e23170e3c4c756846309ca3c0425a842f1e6a0cc46958929057e3b0c35586fb03b612bc60086ff0e76310c78d8f2d14de04d42cb8b850a4a3e142178f3509ca12d47898f0116f60eec39e880911f22b445c3833112523b0c7568e231b2e26f469582bf0d56076c600873b18863c6c7968a6f1ee628447c58f9b0bc637e42ee86e708c61bec25786ff026a1c4c4f78b0d00120f945c0811f11921e04053847716863e8c2cd84c3062e12242ca8f971f123de425488e900ae3adc5138be1189207bc6d582ab09ba2abc4c389af0a0225542bc4477970a27bc58680090e7a202428584770fd217e43b68abe8b2f3f34439442f97022e1c08f873d16f6202447c8b2d169a2e1421781bb0296266c4d1859709ea1012272cb81170e1cf45bd880911f22cb423f84e5170a27bc17f884b06622d245a18c2512520d9c27a851f8c9e147c1468955157a170c2da840508ae30544e787e310be2e52327c7b5102a069a31ec9d7091517ee55884db112d17be0dd8b8482632e044da81308b9f0f444cc893a827f2d1409f4597866a0bc41f2814483632e1c08f84bb066a165a0d1c5fb168a2d2c4da8637134a25642f781b103462b621bcc37914f915865c28a930d8e1b2449f41879906173a01ec331080200f40c385608c7725542e645498d3a23ba1dbc59d0bba176c35586e51d5e118c0ed8c010e1a1cec257854918862dec1dd8ad086871ca43978342858b0b141db462b91fa1dbc5ca45f99766185a2cbc5290b2d17361e38b590521165e12c837489d33b0c63684e8857b0f94198871d031a0624279806d057915fe4048b4e87b310041ec456593aa31ac30d449b86821ff223fc90d0bf10dbe75c8ecb06dd0b2e55982ca857b0af41474375806a0dd2209c3e905360e3217ece0f0f3e3832010c02300421592162c0ef01e22b42161c01900361592152c37f035107c61f2847e835316dc04b8ab682ff029c08f8b8682bf27bc16240a78b92052c07080a7170e0bbc0af81ad05de2f6c26d8b7b161a1cf45a68a0516422bcc48c891b0e3a06a43ff415f924a0cc2053c8c90b92052c5bd80e1161a3f3468d859d0bba3b0c2de85c31826171c6d58db319161aac24d8f350c760d3407d8f850a4a27bc5c38fa3054a3c041f284b500ba34ac7118f730b2e2b5c0bf83e5170e27bc586803508d212ec1ea8ab1181a0ee421b82c300e2135423f8259144a0aac3b580a703e2057a161c29f0d2a016c3b2417f97023ab42eb857f1b2e2a4c23f895b12fe086c1fb876b07460e7c6258181082614642cf867104da0b0c0bf82fd1e25165e07081ba8aff3c042ce85dd0d561b9475684631d862e042eb86fb095e3dcc4f785251f0a2c347e6838117c21edc60089eb0e763c4c62187910b2e1a142c18bf7157e3b2c5348eb71896079a1dcc9ef08d22ac46068b87097600d427c80b30602048c15580590c560a4414f876504b2057a152cb8716f600244f78b0d1166265c325829d0d0a00fc33c869b075a0a445328a6702462a3c32f81bb034e1f8c2bf82a50c79048e5c38b81060213e404889f081f7038431d834d09363cd42ce85c902962dec2e38dab1b66322c2e185bd1d862324586873d1f9a27bc0048b871f46129c26983b915b634ac5c08ead0d8a03ec0c084071c46175c0c683b102462e1c485890d0b9a0bac236412387ca1dac0dd8b4308fe365c091896b0f22245c48a8685157e29945338a390f56226c32f87cd08cd11fe0388b1909a9048e7b98d1b0b3a177435586e508c61bec78084af1e261bfc371838117c21edc600873b18863c6c7968a6f14220f8c254847f17ee3b2c75b812303cd18ee0708b0d05bd13a66218ab30391126e0708b4d03750c4e24d81df07a9052e0a580e1161a27bc388833112522e1a0a5c63b1e020c4c7d18b8709d23cd42ce8b7b0b8e36ac6d98c8b0d56076c2e185bd101217746fc85e30dce038439e8fcd096a34ac3278ad715c200e43018ead0dda052c5bd85bd09d22e1c189864f15ae2b84404873d0072180c5c08c1318fa23e40be846c82972e6c4c08ab10d4a060c3c881891e26052c4f5464f81c22c3416f414b9a3616746d98c8b0d56076c46485e31bf2052a322c9ef14e918ee1898b8709d2))))) (q (q (q (ReplayFast.packedGroup 6 0xf409b824f0b72009425d8374804b1cf401e806f170e10c421980990a0a1d845bd880911f22e145868c3712360eec5968137049e0914053850309ee059c35c8b81027e052c012805f0576019c369848d027612c4224842d0a2627644e585a913aa05b454483f48297275c43e840511b222820a3c2e716f615ec1dd840509162e145868145970a1eac27e83c682772e143d58831157e27fc62084910f4a1d7207ecb4d0fce0ef436481d481f706cc0ea828d0b6e2dec2bd8abd10122302062c4bd094501be01e8beb170e00f409b806f04de1ec2037cb8116f601bc01e8b87026e0cc4494809d018a0b9c43c40c5813a20241dd873d018a22ac2db40c5965a228c4078c7c815b02740f2406f807a02743fd8b7b00de2e1c63284b713ae00f40b38b850e7a04dc0538405101223e425d89cd1196215c450406f96f600f4037809d0ff501be5c0873d170e319401e813707762cb42fd84a300de2e1c01e85a480df12f431e8c7c80b309d418f403d866201645c38b4d007a04ec037842b08520bac37b406f970e00f409d82eb09cd01665bd83e506622e1c08f8b85007a134c23481db170201640378b87007a04ec17584e680df109c0ef8499123a294c526844080b32e1c08f80fb007b1cf45c38b7b015a00f43f38059169a0f5431c8b8502fe01bc5a683e905c60cc41ed857b170a27bc1ea863916862d243de86170dbe189a037c8090c2101665c281bb007a2dec3c087d4807b02b45bd8b87023e00d45c28b0d00b20fcc01e8b4d16922d0c2d8846905c60cc455883db02fe01bc2bd83d50c7227bc596864510122e944a48617033a11da037c0b300dd00f601e873d170a2c344f78059093602b45c380b3006a047c037cc2f006601ba01ec0ad006a00f431c896e807b00f45c280fc807b00f45bd873d0c6e1dbc5bd89d710fa122c5c2813f0c6e00245c3811f028900f65c28b0d0e7a04ec062805913de02b401a8b870976047c5bd81e9057a11443d38b3b007901665c380ad0976047c02c8147169a0504091414785fe2e1202ccb87015a2dec0a380590c720f5202cc0ad170e2dec25d814705c62e1408f816b08d225ec1ea84f9013605fc0a5857b07a20be402c8ba70fd605bc0d3414b96862d2442589ef161a07c45f7814b0c2d07c64198a17111a10120b5c2ff170902b65c080ad170a2a4c3468b0d16f61f7c09d8b8702d618dc31685670a761d5414e893e82d705ac5c2833113de2e0405681f107422dec1d3824917e204ec69581fb0bba0e940d0868d161a00247d187e71d5a1cf47118b871e2613bc6d58db312121ad43728463157e299453382670e7a2d3415685a710fa18aa133c2a91a36167a124c85711b20b320f4c63703d105ae5bd8b8102d602b67568b7b0276388c5c38f131b2e23244de85dd015a09247d18b8504ce0cc41f289291a560afc35586e508c60aa46248dab08d60a1431c82f0850b2dec12480ad170e099c1988d2b1b2e3c4c711813b11923e8c5c282bf137a1aac75685dd0dca118c1548c491b560f945a18b490b8e20344f78b2d0d4e132c30b85f9123a1f8c142868f0de63292178cabd123a013c5f442a99e6a12d4780833112522f843db8c0113d63f3429d8c5d086210cc4168c5a84cf2e141248b8116f60d9c1338b81170a09245bd82a90b8e20341b389ef16862d2439e8b2d08fe1a9c32784cb0c221f8c2fc42a997022e144f78b0d04922d0c5a48b87023e2dec0d387e30f66029c2fc876d157d09b61a785ca84cf1cd42358abc84932e141248781037509265c280ad170203f639e8b7b0ede00245c3833107ca27bc586811f02762cb40dd88090a16029c3f485f9157e132c07a877d0c3215ec19181a905ea10cc07e41e98c72120a0d8c8150ba502b65c3811f17022dec39e8b4d0c6e1dbc5c2813f0012275c43e81b1170a2e0405641b18916051658680a7080a236c46c88dd088a10342c68437090a098c15440ad970e136c586873d13de2d345bd8637028e126c09d80c5027e047c15e8145015a126448d891913362c9c1c3803d0302101c13682750b92099c402861708f62afc1cf83a30a6612420a2c3e505e205145c341478c6e2d341b4406f928601ba09dcb87028e134c0d887e716f6048409d82e113e204cc189413b836204ec5c280710d1a2c343f38b7b02422e1c1f2833117022a4c1248b4916861f7c1db86390c5a159c2db874d127e07c4449829d06fa0aac3aa865903d20daa1dbcb810fce2a4c3468b0d1012115c2b0860d08ce2c341dd89ef17da1942124c68d161a1f542ae862d0ac108767568b811d86175c581413b83621f9c5c3814709a62dec4048121043a0f54189813b194908765bd81b102d62e020edc3311502100417781df128106c65c3811f028e06c42538147169a1f0c2f741b18bc637e46cb89bd0bba1b9c46481470e7a388c5c38f1317023ab423181b11e0212d45c28f73161a27bc5bd8809077623e4568821d1e6a0cc41e38d2b12520afc76186ab0df6076c2578c010dfe1cec3718c431e363cb45378a110492087439e8b7b101223e41dd8b8706622e0408f8147084e1f242e782f505ee0d5a124cfcd1f460f8c25488e900ae3adc5138be1189236ac26e8aaf130e26bc3b18955157e28dc5b2421d8e7a2dec40488f907762e1c5c289ef161a051c2698c370e22109c656899b02f9) (q (ReplayFast.packedGroup 6 0x300411d81da8853232461144259bca28f41d58af8884736f46df81a50ad510861cb8c9a881f2e1c25d812d0159103648a89f7096500ee01d828487eb00cc14743e39d6e1e621e5c21d07910ef65be8dab07790f2678984b51129089e46482268417154c1058390877b232442443a5874a2bc21ddc4b50711069e3dd81a6836706e47d1816d1ee63de40d943b9953e294c220436981f20da21dbcb0b0c490e9662c8af686432454598844e84db1a9c596832104da2872159cb0d05650e1e082826d8e6e09b21c1c6a7155e1c221bacf13096a15f2136c6a7102209b2134c5251709091e134824717250dbe25a8c1686d303b460d435383ee0dc462a836c868715fc5bd432b955a14ba194c79f117d0c963a38834864729ac5cb431f9bca2e4c11281a50d81078640386a7155e078218ec8150e110c0e1d5830280b3136402c430d8ea6245c578411b8496046c0ae430391720d0a110c7470ba1042e110810a85f72df43908bd685a71d2c16942a59bca0a146f68da916fa365c1c082a4856f2dec3ca82b7154d0be66088b8685e32f4c49a86ba85b32df4557845e85af2df415684190b890b361b78f0683ab2df434e832483670c5c0d981d485973dec0d942a9854a0aa43b9894f013d0b1e76182cb061d0af65be857116f50aee29281b0855b217415642b596fe092c15a42ad87922abc23042a984560a92153cb7d0d4e2abc2e38811088d0a966fc8e0116722dac4ab42858b3a26fa13bc28b066e2dc213ac7d902a509be0128b7f013a00945bf811b0895099e2bd89d70b6d0996038863e84c72ac42a3425d86fe0dc212dcb8709561dd2103ca6714ca081c5d0424585b20a42103c6070f8907c661c82a716a907a64648b568077232401d4025804a2e120f2c16b062d06b67bc81ac83b73b0c37d8ab30e19015e5c08ead00ad07567cd859b02d507464a2894b115106e61c1871483670e0c7c641b194221c520d6ca111f19068e78d870282ff1774373416f8bba1b92005c00b0dc905b67e686dc82d73f3436d40c7818e2e1a0afc5f916f5052e18e8b7c828f2fcc152414583622dfa09fc7f90c9d04ee0068936825f004c4f340598aa20162090c30d16f50406075832a81fb04845bf40e188aa2dfa03ec1b900f902b64ba8b86814f1cac5bf409f80ba027a050c4b904b501be2c18b8480cf07142c0405f858e13a202ec5db0d0100f602f828a804b00945c3403b825e2ff201cc4af0e010096012803d00ba0094033803d0d7200e43258b1d05de136c08f803b0d7a14b43428b7b06a625ec52385130fb5017639e8a76807700e44bd8b80807300f401280390e7a29da01cc02516f600f41a98067007210c4219817f10c2047c02e80670d7200f458e864b007e00940bf8b7b13b600e431b803b00de140405681a30aa901be47d864b023e218458e8b8107d200d425d8469060620ac41488cd132a0ca4478884f13850176050805d00de20ac21082950a7614d202ec82d07aa2e0201ec025007a0bbc02e8067086210cc19e877f007901760af825d069a249201ec17f004a2dec07083e501fa00f40128b7b01c221840378ab100ce047c35e83e50d7210c4219833d014e1bdc09f85f100ba285c15581ee81fb057c1a680a7121d00f6070811f004a21845bd89db170200d425d803d060a20ac0bf88cd11e22c34595825d077103860128067007205fc050cb7b13b60b9c1718b810916218435c806f080a09dc55588db11b203841718b8105ce101446d8b7b09160bd417b83e50d7210cc0e88535105a0aec25883cb01fa02845bd40fd81fa0514330842481c31cf45868b2b086e103c304826316860f2c20684870dd2197a02ecb7b13b629ac02e858c80cf06b408f806716f600944308101004a21844f78b2b161a1cf40338b7b05ce1cfc09d802516f6276c03382e710c213ac586811f007203843c081d100de20a4202880f139a23644bf88a1080e19cc103413b89322d0c09d8abd0f9a05fc3428a51090201ba09dc02516f6276c4308b2b02fe2dec245800913de2c34202827711b610340a2858d033a098c40184fa820326640bf806e814f18dc08040a18cd21092037c9db0881019e27c8b80807b0b8c31940398072009401e82ef16f620240bf81bb014204ea01ec0390e62009459a81bb01c230cc5bd806f121e0eec53f8639007a2de4567403996f620240128b35014e0f9401c82ef02fe04ec0af8067069a0b5c1ed403987ca009459a873116f629fc5de80a7066205fc48786390f9a18c41a2804f0f2200e45c0413b87ca0cf456783db0c720b5a07ecb17163620ea033c6390c5a18c443380fc80732dec487862d0c72276c30983cb10121cc401c84f50846234c445866710b62ed4061829d00ce316a07ec74d153d029e4cf802500de047c05340579d6e015c78340fb8c6e202440f40ad93a221f439640a193a601be5bd863705a901765bd82650aee18241e5403d8f3a0bea012c06f0d722e1c01e8025170a05fc02e8025170a03f45bd405d953202745c08b7b09aa20f43ef80fa804b2e1c01e802500ba00941988b87007a1cf45bd83bb101223e454c8843129a24a45c0857b05ce0f1c202817f170900960128b4d03762e12012c06f0d722e1c01e81370a0610cc2188505170a029c01280ad01422e3c5c08761129a051c421402580de2e1c5c2850309ee) (ReplayFast.packedGroup 6 0x212c5c2413d96f603c4079813d03b20f3209ec13d02ee2df44d886eb0f9e0b6c5bd85bb013a11241a48c8702e61d54411417396f62df42dd8251027a26c437587cf0c16027423e413d96f62df42dd8251075e04f463483fb16f62df42dd825102d2182c31b8a46827b31a409483fb16f62df42dd82510382106c387872102d204f44fa8121170218d40b9887488372dec5be85bb04a20eba1fdc09d16f6099a16dc1c1013a26ca128c1c1049a02745bd840704a22aec5be425b87d2114c4a3825b0b7214fa12dc25b094d00b604e8947049a070455d827304d604dc016809d128e07041d68a3302c900b65c083e907f600d401682dd05b614d429f43ad842214fa0b2c24d013a070455d827304d605945c942f191d62e8a158cba3075a12f41584251880e203420d41658a66040629083ed04a1028e2e082f0805b028c1258101005a1b5c0b2855a894f2e4c2ab8afc893f2cb4653447b98861da45b4847a892f2a4c47a88ea84770d8411d4493965a2982242cb0b132e29ea22bc74d12360e9221cc55f15ee10e45c240779506129a03ac07700ea07ca1c9c6bf12a109165338244810b0cc4494407f80fe02120c9c9c70726186a011c90116fd007e011801f03261a5a085c10b03e5046e017818d0235111e1f2836a887b05dc0de87dc807b22d401e4085810a07ca1f1cd2b16f637941158b390b3e0c0e17e8ca085e337945e9830305e10e3e155838d85ea286a1a7c48d0ea90c1e7618306867f346c2c2413997023ab42eb83e2804f0bdc09c802681f72dfc5a680fa85f7176c4328bc31bca0bec1c0417f82fe05bc2f18de5059d0c9e3b8838d017604b40228bde81a300bc068431187b632b455888a6860f3ab437d8484860b2dfc51d89608603125c1a842e984b202ec512886a828309645c08035097605044e482e90d290bee0128da885bb093403280bc85b72e4c4d484bf0d290996400826485672dec41183570c4200041a142a387ca07ba012c177004a2dfa070ca6f09460382142c98b02c509fe02f8b691885058e3008327067d011e225895f088d00fe1988b81008e00fc16d8924808f011c1598b84808f05dc5bf8b81004a2df401f8b8705ba00d44038731060a279414d8047170e10cc2a5403f970e2e040bb8b7f004a0fcc5bd82b70cb60b8c1e983db0ace04bc608809b0af6100c1fe8163007d03865848461118a115c7cb8493062d02e65be86cf14e5011e25d803505ba05dc5bf8c8f0622187424f838f0da2038201fc17716fe00945be8b7b0b8e20340ce8aaf17020fcc5a48b4304fe144401a84bb13ca1e8c5c2830505560a6c4f78b0d17420cb4096861d0cf200fc05c89dd1142138c023830684ff2e040bb8b7f169a0d14171809706020a6c207426f9316098e22a832717b1094e01a82a283ab28a413f866e82ef2e1c2d28b7b170e098c153812916fa0274127843d02ee2abc2e381d513ea2e041df417784c62df45c2826f155e1a9c5bd82a7050a098c5be8b7b0b8e196c5578b8702520274127843d07ca099c27b84410ef62fa462984f910ae0d3c30387bf02ee094c3c44285970e04a45be809d049e10f45c083e905c62fac01a84bb112227d435c8a1505f62ea45c8426f866225e45c0826316fa2abc04e8b7b050a09bc1f2884309ee24ea27ccb7b0b8e099c6168a2889ef0b9c43e8350890b235c5c085d71926087444a848489cb2bd41f5834d10f10eee7808bd90775091632f824489b3184c597889889ab183c2c444c38a4a1182174c2e9142912de624822a885b2abc5cf405d885a01740e588af181d12be6d48c4916a60f741de44a7894e2e1a255cb7b13ae1a1a254c1c30f9617da253c4d1111d128e78984b51799027e68d809e84c7098c3f98b8684ef105c13b426f850a2abc45d426396f62e1c13783e5013a120c1a88a990b6e0b9c5c088ab04c509be13782b31709098e04e8b2d0e6e2e1c09b8025153a08f44c481bd0df230543aa82628937039c0cc4269896a3c4c30083c914de04d45ec82688933265c4c944919d8631b423f448b921a242c2e2448594de2f64245438988a23c5c44a86e3136e0e240f2c1ad03c909a678b89b7090907960f2826889173c5c4db8135090907960dc81e4890b2c2438b816d062e05ac235c46108d6121446241e582da11840f2448994de121e5af8460872715ec1c942b796fa201c55782b6890b14947ba400b801612060f486b48457170411587f50d6d008601082c317390eee392836f07750d2e44a836f0bc20d2a23fcec3088e112c23dcab311ad11de761898b08ed115603c86f4885f10bc58f8454859b3b0c16644778c022acc19f436586ca2acc215438797b22acc37a434b9e022f62156cb7d1b5623242c242a99bca0aa2142c0ef070d01861a581bf00c108865bf8b4d044103a606f80e9055904be006812e83d316740f48284872b0e540fd86d488d73e7464444619f36322222fceb90e8905b67d1816c88af3e8c2d141a38cfa068a22ac6fd0345114625781a2889719f437f44478dfa1bfa222c67d0e0110be37e870080bb01743db442d97c21eda19fc33f0ead10ae19f8f0886cb2fdc7844207840e2dea154c36505510c4e1898b86877b27cc1de422786ca089a07dc0fb16fd04ee4618b528203003c09d40e581ca04021b2c03b06c910a601d8dab0b3e0d942148b7c8477))) (q (q (ReplayFast.packedGroup 6 0xf404e829d0b5600dc4b7403d8eaa019429d86b103fa12c459687470f0600f44cb85ab0b52026408d83c48133205432d408f85ee0bd445a809d056901865be823f00a2069c5fc405193821f7c4cb403d853a1a842f38754805323245be8b87005202841f2803d171602740d28dbf1b7a06ac19885b700c20d4449884030eaa2e4c298843c807b2e1c19880510a6204a40478dbf1b7a06ac01e8029013a26cc13885371262091a01ec8c916fa00f4094808f062a1f0404e84a9165a1a9c0cf408f837a06fc3aa808e80a32e140288b8713de00f421e809d09520f94038802d02ee36f459684e50f521d540a182dc811f00a404e83e506a1014614f81a100e20f94198804c805300f45a6803d170e00a417a816080532e1c094805118e20264014896e80a32e1c007813c807b2e1c0168129007a027426b403d965a2e1401e834713dd00f601e81c3165a0e4c0388331041e072c20b83e506e100f6016833100e205dc4648b7d04962e1401e8b87011e157c1f28acb009a0142047ca85122225346058b7a809b2b2c05a84fe807b2e1c198807102ee092c1fb80af02522e144f7824b034a36fc6de81ab03f214c402684f3007a0fc406b8240807b013459b81f90abe23245be85ff0252083c0e58417170a27bc198807104960dcc15580d9000a29a45a8880b034219e423c846f08ea12f407a8665024e00f4047865481b323245be88af117a0a4414f8250815f02741f2884312620324127404d83f214c42af88c916fa0fdc094820f0396105c0168177170a27bc1988071049606946df8dbd035622bc45e80af041e072c20b833101b223245be85ff049604a40fc81eb02aa2e0429883f7066206946df8dbd035622bc0268173085a2a7206cc3e5152902be0cc80f501ce02bc298855f11922df40948b8513de092c0d28dbf1b7a06ac1f983f117022afc5348bd10abe124c3e38aa101b20ae41ad40af86e60aac33c87ab14d20a7c5e888f7015e2e040b9842d153907e610781cb082e0cc403883e506e10136057804d034107060e081f884a304a454e87bf1b7e36f42d98b7b101a12aa127c4030845014602881a083f3070c59683a4819314c40fc80c906e107be05a81ee8423276c42a41e387262b7c1b841d58e8e124c56f8aca833714a419a8370831f2e144f78b5a82e70ffc2044167965a2bc424f8b82807b026419b803c82cb00946f28d2b072a219446483e282c32d345bf8b85002e0044016809d07ca0e742548b2d0b4a058435c809109fe0faa0b0cb4d16f62dfc04e8b7f002e00546278b81195a2ac44eb887d0ef6093c09488eb170a2d1c5a0801100021304254823d165a0cdc0b083e102021a7c491416197020e3465882ab16fa07540a8c0d5104904f65bf8129120104762998ba682331adc59c83030d0504065bd89d7083a066c1e740d386e20104028898e817f093404e80bc80a721342d5402d970e05dc0e0824d013a00b419e852907ca30ec0388801079a0a8c0298932805b2e140698b0b017e2dec0168b7d0b8e04745578129023204044f7411998d202fc5bd802d16fa171c08e8251013a0a4413387bf0339040608282f105ce0bbc17185cd1701034e04e82111702258205fcb8516162dec0168b7d0b8e09445c28b7d155e27bc53581e30c9619e2033c2eb195900b601683e480c70e5401d8dab07ba171c1fc402d8692093404e81c1157609cc1358137005a0b8c3f0825b170900b65c28b81005a2a4c5bd84530fbe04743a18b070f021d1c03185f3051900b60e0834917020eb45bd809d123a093455d827304d604dc3f9845304a2059c0a88b81023200dc05f80f708a6059c425809d09ee07041a483ad16f624743f98137023a09444da8707005a177c2478279151e236c08087a1140e1eac34f850d027a114c0b3824d013a070455d827316f605840c8818f00ce198c3aa867f0532107c5da828d021e034a09ec78b01ce1d5464384b10e8204f43c4415192620f4c2998165099a063c5d380e70eaa321c2588741030610d209ec5c3148104660e08349075a093404e8abb04e609ac09b82dd023226d401682f70eaa039c29a87ed02c21e2a08cc93107a614cc17b82f5023102fe2298167013a2e0427b81c106920eb45bd891d049a2aec139826b026e047412880bf08a6059c5c0809d09ee2dec1a4891d04a204f41e386070c3e19841e6413d806e2e0442581c106920eb4126809d157609ac09b866d0c5226d425e8931020214640628210817f02fc496813105220f1c00287650d2a12f429984f1126104c65bd860712c50476128824d013a2dec07880f3027a114c09b834904ca2e140b3864b023a16f40a8813104ca2e143258349049a02740e0813d157609cc135813701de03c41f483ef07be0fb45c0802d078e0eb4173853313522cf434a4151923a2284428860b096205440ec8c8706b225945c0802909ee14d4314880f119d04761328b850c9604f42298167069204dc128809d05de24a44738c8109b60fbc35e8837023a0abc4ce860a8263099409e824d013a070455d827304d604dc0b9813105b60d24171825b17090b6e5c0843a82630d2404e813d02e603c412681c1157609cc135813701de04c4171825b170909961a48177049a027429483e504c905ce04e80ef01e22a645c083c70b5e05cc5498b8482e7214c27b83ef08ca) (ReplayFast.packedGroup 6 0x18343c2400d801a007c523400d803e003204cc03304a500b64048747165a002434c8404801b0cf406c8101012e14d40388529027a0f941b8800d05c60bb41e8837b0a29003600680710a5204f419e83e506e20e9c25a80d90202025c29a8131005a388c79a8ec31e0203846fc8d2b03f605fc5968b811d5a175c23186fb0132040404b800d004a208c3aa409987a20dfc1bd8f130a2a324c5c28f730dc627bc1248a1901320c8c2698cac813300946f28d2b03f60b3c58785251702175c756802d1c463b0c7808b7b1896346c01d8b2310ca087459c83c911ae29bc0d8809901fe3e120a1cb7b0c0e1f943c24101867a03640388529027a0f941b88acf07ae20741bd837d0a2a040429a413d827a2c2c5c2413d970a00340a181c5038e141419a852916f604f4404878105fe317c4f78b4916860f9440e807101b22adc3cd857b097a081c32182ab06f20dda0a1c259066a00340128529027a1e0462f89ef00e203640fa80f5028612f40a282e317022afc08d88230af606a20a2c12f0a6a1e6a0a1cc5f13de10fc2b78b8102360b8c5b0413d805a2dfa084c859021104c60f7837081ff109c27380ff0ea904761698abc801b00345c240eb88320472006cb7d005a2dfc403801f01d62e0400683d516f6026c2e385351822206a095cb7b16fa171c0938807068623b43678690824f141c5be40eb803e00b45bf833d01b203ac00f833d01b22df417a812706ae03a2093c0e1005a2dfc5bd82f5024e007c19e80d901c22df40168b7f100e1d1c14c881506ae0b62093c755053a0472075cacf025e0f4431c85350af632b45238ab116f6007c19e80d916fa00b45bf88070b8e1864306812716f6171c07088070e8e2cb407580df01d221ec1598c1d11c5049e40a82bd16ce255208ecb7d09ba171208dcb7b00120bfc4048b43040d040604b861481fb2df45bd880d02950366007801101b1038619e801f0a76317457284310866036617b86f681a7020406940999e020f245ec80e0811b06bc233400d801a004c04b835480cb2dec2e38b010c0a0e5c5c0401f803e2dfc0948a9d00ca26b44d381c117090196032801f16fe2ad4094809d09ae161c2038b7b011a026400f8b7f02522a740de81bf0eaa00b404e8bdb02ce058401187f0811b2df422c860701190266032801f16fe04a454e81bd037e1d5455a8b2d013a135c2c38407069a2694483891907ca02840388393128e0dc408083a3011a28cc434408d965a2df45b786a7155e2e140958a1e80cb007c5bf8129153a06f40df8755013a01941a6899113460f9403880ad097a1fc405f8aa9071e2ee2032c01f16fe04a454e81bd037e1d540168b2d013a135c5c283a502c2008c3f8401f803e2df45bd8637169a023404e809900ca27f4059406580ca03645a6849e8173157c27f80911031023605c8401011a1d7a05cc0d900ca2d3405c86b9093d02e65bd80990c1a007c5be8b7b101a18dc25589d701fa02e45a6808d023603f45bd801f16fa171c4068aa703b9046e45d8b810236221c589845c82372dec2e389d7145e232c11888a081fb007c5578b7c81f71d4411740d9803e0adc5c2874701b210c421983490efd036600f8b7d16f600b4276880d00ca0264046898d0d5a2dec01686d10d9a1b3c17c88eb08020d245a6860d0c6e0bcc5c084d5096205143eb8513110620f44318391166e181c2a685930ef208041958c6104ea297a059c7470c1a0512032c09902ea268c4d3899b003e2df45bd880d0e8e246403288150b4a2abc15e40af81ea25c204cc01f13062df2046c01f16fa260c5bd82ef003e18344eb82e716fa10645f485c4804f026c0134065969a203420885f480b707f429e80e7082e09f4145808d1529007e5bd8099004a02bc02d82a305560f94016874701f601c40cd876b0a522b8c05a80d7097a007c0178259023e057432980f5170a023c07e880913c2000c3f887ab0c4629a43038b0515a601942828431103207dc194878880cb181c53289ef10121d1c5968b4d18ba31940cf878911fa28e45158a35040214bc287401f815e009403883e500b6066c1cf83a30a52028412c811f082e03b4040808300ea007c282881d0a32131202dcb7b0e8e2cb45a68b85074a02cc03280af07ca2d3404c84bb00b62e140388747165a27bc4a881d515c61dac06b40b3923202cc11089a31336264403288090c6e02bc1f280710e8e2cb43f88b4d0132047c5c280d9169a1d1c596839281b32b8c2238371055602d43b580d7097a11945dc8153158a04343b880e708ae163c17487550516075c098809109ce260206bc259023e150c2ec40b3932201940578747165a2d3404c8393013a0f940388259023e2b8c2238371055602d43b58541097a012c23240658c6e02bc1f280710e8e2cb45a6825901f602745c283a51232246c4c887f9114a012c4408b810dde1f7c23280650556111a057c907169a2e245ed851c81330d341a48b4d17b6127a047c259023e2e0404780ed02a9023e5c080b307e9019621c895080c326a408e4007800e2e1a029c4071012090a01ecb810bae3b0c7568f130e76112c25a4007920e02741a68879069a241c3f08b81013a093400382f705ea22d45c28b7b00c2241c5bd82f705ea22d4173834d0fc22e0404e824d02ee2434485808f007a243448589c100a62dea01ec9b3080e)) (q (ReplayFast.packedGroup 6 0x37e468d859d02fe388c6f28809037234ac01d8c0106c6076c7808c93165a1e1c79a82a70d4e36ac0b284e9112a0172009cb7f0e8e05e425a8f131bf2346c2ce817f1c462e1c0f7800b1bca20240dc8d2b007630041b181db04f23c046498ec3165a1e1c0708f3517023ab43ef85d70e7607d45c08b7f170e1d1c0f78b2d10121e14303878701c21a7c52a86a5149e0f1c00941f59f0a0b5c35382651b5607d20eecf7303b909e65bf8747165a20243c380e104f22e043ef86a506ce0a3213ccb7f170e06e4171874707ca0cc4596856707b615ec5c28239023624bc4fd41ff8c6218b413641e587d20b8c1988be50c3107463a38631001900ee68d803a834b3b0c75688d71e263dd45c085d70fbe2d245a181b91e6a1d1c596873b007a06943718a6f03ca128c5ec8f01132e0d9c14680e1050e03540e841ef83720212071c0e3051506e600f8b8682eb05d410f872303720e140ff810682c7058c23b4197992612445838f00819f09540cb80cf03dd09de1e4805c84eb105c2844221870e117c13f836e82d73c040b5898b06de087c1dd822084e7180411740ff86de0172006c00d01fd09c6006838880a70034029426f801a124a059cb7f016509b6006848484d3003418341e5801a0792132c00d04d1098e0068498836700340d9425b801a1032129c00d0749094600683b6849f0034186424b801a0b7a123c00d0b41066e006819a848700342594241801a2fe211ec00d08b508e60068902846b00344c94231801a2bd2117c42f03f9088609a8220844f09ec10f422196121c5c2358106842710945c541a59d862e0475685d711ae069206bc76501ad06b60d682bb0986041a0ffc2cb08c1075e6d583951b2e075a01dc1fb059e0d8458783030075079e5bd8abd121d075e5be8dab119212da0e2cdab03d107060528844837b2d341ea41bb83ee27c2096c64b025a1af43214155955e05520d8cb2d0e8e29fc0b641ab9bf2259a0bcc80902f1059e31c8c94819b033423341279e260ec444a40fd839200e205ec82d017901f613d8365094501767b98a6f06ba3e145c28f730a4a075a01fcf1309d20f2422881bc802725545b2400b970a002c0bb8b7f0e7a00945be803f0d861f9c5bd85c7101a1f7c2778ca50c5a099c43a400b9b2e0884005812f05ce004c5bd400b84b201c45c3822107ca05dc5bf802516fa002c02080d1045e18e40908017067615ec55b400b80162e1c11087f1150605dc5bf802516fa00fc02e8cad15622dec2e3880d00fa2b241ce8ab70dee22b42bd80010c7218640ce84b1024e0884005805d170e1fc45418cad16f601f4564839d156e15ec0128b7d0b8e00fc18c86f710c60a4c1558167161a05dc5bf802516fa1b3434289f9046a03f20b3c03f04422e1c3f88ac9073a2adc2bd802516fa05dc5bf880d0b8e25544a48226824f0af44678605078e0a842a9827680fb00945be817716fe20342e38cad15620f9439e803f165a049c0ff81b106620f44188857b10fe21ec1a1405d80162e1c1738755159205dc5bf802516fa201c0068b2d0e7a2abc4c384590d4e084c0dd8b7b0f261e3432685e913be273c5a1871f0381002e03e82a104423e140bb8e23004a36a468d83811a562df42408b7b00ba300401f84eb03563ab4761873b13de14942eb800b08c61bec79a81cb02ce34ac5bd802516fa2abc0bb8e231b52079c5d48c4a82cf235c30081dd1ee501f60128b7d155e2dec0bb82211f0a388c6d48d1b070234ac240805d1802059c01f84eb03563ab4761873b0bae002c23186fb007a3c4c4f785251e6a303c7b986e30e26041c2308b5f14de069446b81e7117a09b2009c221007e00945be833102ee2dfc4068aaf170e1cf4009809700fa06a445581c4845f1fc412c807107ca00bc19341ab84421fc40388b8707ca05dc5bf802516fa12ec4b0803505c607dc5128b7b0c72025c1ce8ab71652171c406857b0616182c0ce866703562abc1964227804a2df45bd85c7001a05dc5bf802516fa00fc55789ef077103f65c380d902ee2dfc012812f10f22a0c31c8cad156203f20d2c6010349088600f8b86842705dc5bf802516f60b2420c8b7d0b8e00fc220885d068507f678084b50071029e01280a716f907e60208bb083ab06dc52c855880a72cb40ea4049809217540298b7a83ef09640738a0c83eb059446b418d84b2063460241ef84260a0a0eec03d079206f637181bc83af1c4c0eb414396f620240a1862d083906f638981bc83af121c083406984b2047c01a84bb00d1071e300847b11ae3c045838ec2837b12240834095812a0b72069c0d306d905b647f89db09b1005604a80151811052e0de81770295041e083800d02d9071601f86f88383228c01f41bf812a0b720c9c8390325017615f805c836313d401f407780ee2e1a026c071009903ee5bf80fa808f011c23f413d844e04f20d5c03f086d05861a08160834b0d2c1e4419b93fa08e20ccc177149505d613182cc82e70a1423b416b84de0b320b3c03f077d029e0bb80a682c30aac4978a9482ab16fc23840a39bca028a0a9c81110e208f20a5c24b0935051668d8428827b36a45be859f0551041e0838316826336ac5be80251bca0c22083c16b00190406370870881ff1d0c24c40f781ee041c2a440a58c7202945bf408d96f6181c0468784801b00345c340e19012) (ReplayFast.packedGroup 6 0x134043839310123c04711800d1b2e26f468d85db0d56073c6008df902fe0d8c1c080d50de2379405a850b170e2dfc3a38b2d04a60d340dc80e107ca27bc137804d160a2bfc04383931e02388c0068d97137a346c2ed86ab039e30046fc817f06c60e0406a86f11bca3cd42cc810f16fa2f24464806d16fe2024043807107ca003412c8747165a29fc0bc861304021ccc3fb861b098e06bc068822d0f5d01b678984b500da324c69580d71ee61b8c08d812e816b0c8478984b500da324c69581a117ba046c22f827f079206e479a805c80730c1405a8ead039212d401c83c900b9014e5bf88090e8e2cb4129834d010e038403881b9170e003405083e51e02388c6cb89bd1a36176c35581cf180237e40bf8363070203543788de51e6a12d4695811d16fe2e1c0708d2b001a365c68d8df90702021c06a8de502262e1c3688b7f0e8e2cb4129834d010e038403881b9001a02841f28259029e12b406d8639022205ec4b785b70e9a03040a6840300a6042c31f40db9a3600346cb8381010e03540708f011bf2388c5bf81b90e8e2cb41298b871a5623246f28bdd02361b440a789bd0bb61aac0e78c011ee612d4404817f06c61bc479a81650a16021c0068b7f0e8e2cb4129834d037203845c386d11ee634ac25a8f011c46365c4de8d1b0bb61aac0e78c011bf205fc1b1838101aa1bc479a80db01be16640878115021a03dc25e84bb1d5a03f437181610502042419c891f08160cbc39982890d5d0586711800d1b2e26f42ed86ab039e3004780838101aa3ab40e488c916fe1d1c596825300e206e41f28de51e6a37e411b8641055605841b583a112a22fc450c8a01055a0c3c7ca8455043e0dbc53781b282cb0c847898c930dc604ba089cb7d095e1b340b28747165a094c0dc8639157a044c24185b7044615ec1d9416593de388c0068d97137a176c35581cf180237e40bf83630de212d47808b7f0e8e2cb412988090d9e0c847898c930da206e41a683e51a5601c40508f3504de25440298aff160a013403683a30342046c22f827f079229bc09a8165034234ac5bf800d04b2365c0dc8f351c462cb46fc857b080610047618b730d2604844c5817503e203445ce82c682cb16dc0ef815505de13440b284a0823b28ec182844d090616dc5c08ead0c6205ec76184e9080603f446b874d0bae09bc0298bd9009a0dfc0e98bff06de3c4c5ee811b14de09ec09a8174816b2cb45bf89c50d521d1c0bc8253122a245c404807107ca096451d844d0c6204740608b7d016a020c11441659ee604ba0aac1b91e023cd416684a3035a3dca0a7c747165a094c1a680f6825f06e479a84bb1d5a07241e48a6f08aa128c0d6411b96ba0c0c53c410992d20b5207bc4d300e20f9412c85ed0a861ae40ef89510c7d03865bf8241170903566f2800d1b2e176c71182a5119208aa043cb87001606e4042400d801a2dea009c011002e0bd4456400d96fe1d1c596880900260034353819f02aa26045c2400d970e07bc71181311a3636ac0f481cf18022df40128de500262dfc0dc83e5170e1d1c6fc823b02ca021c78984b50662065c06a857b123a18e43ea81a907a20a7417382e3014e2e040d287df001903565bf8b8716fa00946f28d1b1b5607a47118131047637e40098165010e12d40e78c011e26065c3a38b2d014e2e1406a892f047103565c289fb03a2046a053cf0109d20f240dc8f3500b9021e03883e510121d1c5968a7f0c262ef44ed8331014e18e4046890f010e170c0d88291089e042410883a70075029e3a3886103720f5c1bf80a7122a066c4fe804f037a19ec26f8b80814f276c3a38bbd0c262cb453f80e1028619dc1b88a9502cd00ee1b8855f031d004e0a78b7f014e2d245a180131bf2346c2ce817f170e388c25a81ef001634ac6f2803b18020d8c0978b8101aa061c17381ab038e171c4048747165a1a9c0aa8aaf033e03dc2b641c79e0208747618ead1702175c0ed81b91e6a3c4c7118df916fa36ac0b288d717b209c47b941ab830e0b9c5bf8b8703de04bc5c080a716922d0c00980d5165a27144ed8861149e23520c3cb8703720f941a881df09ce0a9a0b3c2910abe0aac0c7412f970e06e419882e305c204bc5948187054d053e0dc8b870662053c17182e1025e2ca40c382a6829f2e145bf874717021f7c00640e193b623fc3098747165a29fc4048abd0cee023444c40a796fe2e1c0dc87d50c72029c17783d8816b2dfc4048747165a094c3a6834d064209bc1b883c1009a09840fc40a7965a2dfc3a387d50c6218b405380c102ce37e468d859d02fe388c75684631702379416780710c7206e41f28b871e6a3b0c2eb86fb016a22145be8dab03d2073c25a83310b6e30040b2873b038e235c22280e116fe1f543168631048d0386780837117b20dfc1b78375094604d45c281ad1ee502d65968b7f0e8e1f54318862d0182059c12380b4818325443a68b84816b0cc403883e506e22dfc3ea8639014e01c40dc83e504c2030402a8f0100821ce47618df91a3616740bf8e231d5a118c5c085d70df6004c6f28f3507ae0db405a8d2b045a0a3c01d808300ea30045c28f73029e08740d5811903fa235c37180e082cf2dfc03881670fa903865ec836f14de06b41bf84a2802703845c38013054e134c23440e184f22dfc3a38179170e07bc00584b51e26)))) (q (q (ReplayFast.packedGroup 6 0x191c5f4802d168602ca023c057094500be02080191b522e1c01781df0786139a017c019001a36a45c3804b16fe00646d58807165a1d1c353819f130e008455781b91b5200345c28f730bae15ec7118d97137a346c2ed86ab039e30047618c6d003637e40bf83630de22e1c0128de51e6a100c1fe8b7b1a56171c19284dd08823c4c42e8857034600bc40a86e3032207b44f48c4b01ba1a0c761811f09c22e9c75684ad0972235c1e48225008d012e5c0808f00d63252023ca6f16ba01f40d64041803200845c28e23001a365c4de85db0d56073c600801b1bf205fc1b186f11b522dfc5c38dab100e06e479a8747165a3e14074835f13de1494353898703c2132c2df8b7b09ba00240178815041a05a401c80410af623b406e84e103b901060dc85b6807318e46038b4302bd00be55786a7100e171c26e831c80432e1c0dc80848037006c76181b9010a2e1a00dce23001a365c4de85db0d56073c6008c6d003600345bf80191b5200947118d97137a346c2ed86ab039e300402f8f0118da05cc6f28dab100e1d1c5968df90c7202345bd8d2b170e00bc08f82591c1a0eac54b80210c02235c7568033013213840f585fc805f2d743418d3f1a7a28f4333808f0bae2e143008b0b0c96235c75680af09c1006e4b081388033388c0068d97137a346c2ed86ab039e30045bf8747165a37e41c080871bca035401c863916f634ac404802f1d86023463683bd003205cc08d88c90095006668d80871bca2e1c0068d97070203545bf80390c72006400d802f00823c4c71189bd0bb61aac0e78c011d8631b46fc817f06c61bc4029804703460b140fe40539a36021c6f28b87001a365c1c080d516fe00e431c81b90032006c01780411e6a014c02a8b7f001a09642a18b7b008a2e1202ac12714de04d402a8df9001a365c1c08b7f037234ac6f28b7b101218e43a38b2d011a0ef476180d51e6a388c03688c90236262c03e82e30c660172036cb7f03722dec40486390e8e2cb40468ec31a5600346cb838101aa3cd47118df916fa012c4c5807d00da07dc4f882e080db03a40754055970a06b47b940539a36021c6f28b87001a365c1c080d516fe00e431c81b9176e0cc400c801b005e01046fc8d2b16f620243a38b2d011a0ef404d8e231e6a0f24537813500a6072c08d81551709014e7808259082e2e147b98a95035a128c02b81f7006a104a025cb7d070237941de8213023501163a38b2d0472106424540419bf200346cb83811a562dfc5bd88090e8e2cb404683bd1c4626f42ed86ab039e30047618c6d02fe0d8c378825903723cd44878c3314fe21142de8ad116fa2f540d8811f1192150c5ae8c0f131611dc163827302d63e140be80ac805f06e41988929170d006e5bf81b9007234ac5bd83310c72388c0068d97137a346c2ed86ab039e30046fc817f06c60e0404380d50de22e1c6f28f3509762e147b98ead02b2006c05481491a7a36f409d811b00f2058c11786e31252007200dc00d1b2e346c1c0808701aa2e1c5bf803906622edc31c82591bca00bc0208e23001a365c4de85db0d56073c60084bb1d5a05645c08f73170a2dfc5bd88091a5637e40bf83630de20e040dc8f350e8e2cb400d8ec30bae023446b82730c020ef4371804516fe2dec4048747165a02343098c3314fe211442880cd05221e945be4045879229bc0d6807d16ba046c1d588c917162df2020c0bb00e100be711800d1b2e26f42ed86ab039e300425d8ead02b22f145bf81b91a562dec19880970c7237e40bf83630de209641c08f351b7a05745ee80e7023620b43aa807902c608bc4948f730dc63ab45c2827b08560dbc537805d035a32c403e884516f900767568b7b101206e479a8747165a09ec046842b06de29bc0d6807d043e243c53f8f010b7a05b200dc1b9125100665bf81b900722dec4048d2b06622edc04d80970c72388c0068d97137a346c2ed86ab039e30046fc817f06c60e0404380d50de22e1c12c8de51e6a006400d801d041e00bc44f8bdd16da117c022833100823dcc5c282c300062dfc0dc8b7b101218e40068f350e8e2cb47618477011a262c0d8827307921b8c537805d035a077c03e803305c612ec25288130bd50116780807104fe034405d81fd008a2e147b986e300962f1425d815d1d5a039c22a8079156e0dbc2bd8a6f00ba187c0d680770c2601f2025c1b901ae055c5be8125156e15ec0904041837224a201ccb7f1c4600346cb89bd0bb61aac0e78c011bf205fc1b18381010e03543788b8703723cd43a38b2d170a3dcc01c8f0112c22e0475681c903fa1b8c025805700820dbc7c28a6f035a128c1cb805318662dec0a18a7f02f9014e0dc83e506a1012e0dc8482808306e479a805706de29bc5af805280732cb45bf8747170e00e45c28259037208e41a6890d121606f45c0813f07ca01c449385b7009e012c124857b1156050c02080e50521014e15d8107177e1182020c90d121604fc5f14039970a2dec5bf8747010e03840dc8f011c4600346cb89bd0bb61aac0e78c011bf205fc1b1838101aa1bc479a805300722dfc3a38b2d04a60d340dc80e107ca27bc137804d010e01c41c98371170e003412c86d100da18e41eb8041018602dc02a828f0746100c04180ed00ea01fc08b815b011614ca036cb7f0e8e2cb4129834d01c20f9402989ef04de) (q (ReplayFast.packedGroup 6 0x1c00980030af6002c0388de516fe2e1c7118c331e260cc425a85b7046634ac0d483d1072a14e4171823b06c2324c600805d043a049a01bc7ab006e0c8c4c082910efa001419885b70c7208cc65281e50c3606a45c081b7026614e42f28847159a003401d84bd008500de0128b86805b2e1400f89ef170e2cb45bd802d10c230cc309803710da2dea01bc025173500b60038f13006e03c400a8b87003a2e145bd80f318963c0425a8e230016379400f81311b5634ac1ca823b19260d846008b7d0436346c2148b39005a029a01bcb85003e2e1c4f78b2d004a2e6a017c21d00ae09c2007c0070a762e1464187ad092e03d4329800f0ca100b600382eb15920082012c00716fa0bac56480218022008200fc007002227bc00e801516fe2e1c5968aaf003e00940088007155e1a9c5c3874706622dec2e3870913de2cb400181690e3605c4016800700220f945bd85c700122abc0388a6d00720da42db8417114e013c0f1402d8996298c2a982eb10c6159c0c9402597360bac56480219962323200fcaaf0d4e145c5bd401d802a2dfc00e8b85008a2dea00ec0070022007429d834d002a2dfc5c38b8504822d0c5a4802109a600942bd801f053a133c3aa8ba10acd007e00a8b7f04822d245a1890b121a1d1c596801f04d900960088007170e0f4455b8495088500860038011170e14ec0108025053a1d546588c8c804b001c010801516fe2e145c3801d0a7624343a38b2d04da0a5454180668047001c0088b8513de2e1c494853b053a1d5455b857b023e139c65881231506077c096893d146e28b44c24021800e004400a8b7f170a09045a48b4313de2e1c00e834d0a76242c4868c510e8e2cb41918021000e00445a48b43170e14ec14e84cf0eaa2adc2bd82070acd0086136801f07a22adc17382e302662e0409f8b7b170a27bc5c38abd0fbe16d45da8291006e0ac200fc00713de00545bf8b2d0af62dec55e85c31742248430c401d802a2dfc3a38b2d04722e1200ac007036a2cb45c380150da22a743d887470fa2080c0388393033100560038b8716f61fcc32d40139e6a004600f8b86801f0aac574400d800e0a3c44e8216800f2e1c0068b7b013a054c0038b2d001e008400f8a99170200540948011170a094c009802316862d2400e82e7004a2c2c42581a704621ae40628331005e0fbc016402f970a003400f8a9917020054094800700222cb40128b0b046227e44fb8b7b001e004c0118253034e171c00e82e70fa21f4c04e891d068602ac01b8526805b05443374025801a04a45c28007001e004c011824b06620f94006817700e2007c5c2801d001e004c45a824d0abe01cc0268473010225dc04a8754803b003404e835107c9004e006801f013a004a00ac00d003e0274009800d16f602741268153003a171c5be813700222cb40038b8504a6003c01187d3011a1f4445a801f15322e0454985c30b7a0f9419888e106a213dc43b88b701ca1a24258860d127e00540398754803b003400f8a99170200740078b7b013a054c0038b2d004a2df409b801107ca004c13384f7004615d45c28253168600b2012c01f001e003404e80250da21b0c0118012804b1a9c006801f15322e0400e8b7b013a054c59684dd155e0a9c1c181370e161c3c008819f0c7610545c24021803e2cb4010800d16f602740a9802515322e04558801d001e001c1f2801304ce0c0427b80230ef62e1412983e10fa2146a012c00d15322e040108ab1001e2dec04e8153000e2cb43538b7d026e1a7c1f280130662099c42184f7004624ec2ba808d0b861f4c316823c80432dec0e187470022244c368865a803b00342d2401183861d1c54e400f85ee004400781b91919006e02b836e800f2e1c00683e5013a0d34126801b120e24ac0038345129a0f5c06c80130af622d400e823f0e8e003404e8b7b02a60b9c5c083e5165a1efc0738b85011a1d5400a81bf096200dc2a288b7078d0076006809d16f6054c45a8b7d0b8e00743df80e7069d007600688b5013a17da00dc00d049a0d340bb807107ca007c06c809d002622d406483d70af62534596893108062dec0a9801b0bee04a41fb86490f7e1d1c00e800d013a0d3400f80d9002622d400d85f70f7e04a432483f7129a2dec126815307ca0f5c201893102ee01c4064857b05ce2cb42e38949091a02fc3aa8037053a052c07388270112031c54189aa803b2df413589a900c214640738755002a12340c1804880372dec153801f001a2e1404e834d068a2e04549824d02ee238400d894d01b2004c45a8b7b02a60f941eb8403126201c4064857b05ce2cb409b823f071609ac3a387df003a157c29b851900422b845a187d30fa202344d4802d0b7a060c43b84c911ca1a2449f40218e8e2cb44f78950803b003404e824d02ee034a00dc5a5170d00662bd833107b5003600680191b5237e468d80251bca365c56a82fb0036388c5bd8d2b0231006e0dc802f0b6e2dfc00c8dab1c4600346cb89bd1a36176c35581cf180236a45c3804109a606e43a3863903be3dcc00d8f350042070408f85ed097637e40bf83630de200946f28b85100e2cb40468b7b1a563b0c75688d7007a1b8c00e858b09622e0425c84ad0b8e0cc404b802f09ce2adc17380e7031a012c2b482fd152e16445ce8c0f01620ea418d854f063d012e5ae86831a7e) (ReplayFast.packedGroup 6 0x1c5c38039159220b2018c005053e0f743038d1b08ce10a43308b390176017c01881fd00ae03fa01cc02f170e00d40108b7d187a2d245a18017003a003400a809d1c4634ac0fd82cf170e00d40108dab072a0d84600823b1e023c4c25a8c9300562ce400283dd0289005e008833b170e0bd400b8b7b014a01c41f2814706662a545658b2b13de2e041558091046214043cd896b12ba12f423382490c8620fc1224035805e1d1c603402b801e004c0068f730dc62e145c38f0100be0f24537805d035a0b840234029805e2cb43a38252804b001c01482e100e214ec0128261159200aa012c02f00222dec40680250d8632941ea402981d200440178b7b101a00943618a990b8e00842b98029157a1f52014c02f155e1b0c35181010769009601783e900e200840fb8b8504b200d405e829b15d227bc13740218006009412c80210c5e00e2010c00d1a5600946cb802900763c0402483cb001e001c00980150076009478080491e262e042eb8d2b03f60b3c0b78d97057e0d8475686ed0df612d4649800300ba2b241758021007100a600e8007002a07ec16782bf06c230045e98e2300521fcc1cd85c0809300345c084eb16f500965bd8025054d010e008833107a20dfc4b94025802200bc61e802505c60cc41e8857b00810096017800d16f6203468d8d2b00763c045c084eb002a003c0068013000e2e042eb81fb059e05bc3f98e231d5a118c37d8f13096a324c0128c01043a0f2402e8ac905d60082012c015005e07ec167836100c60414002400396f6004400e800d005e00543618d97137a0b3c01d87d11c4630c478083311a5603640168003001a00bc1988b8513de171c3e68c3107ca2d245a189db0e3221845958c0b0c2e013c03281df1405000e0128b3900060f7404f403b805e00ec36786cd132e30f411a8b84807700ec0178011000e14ec5968c3d170a2c2c021802f000e2dec2e38b850fe6201c5968c3d16860a74564844303fe1ae430880050d4e0e0c265820517660672021cbdb04860d3455b857b008300bc5bd85c7100e001435388f30b9500ee32d8b7a8073196c5bd403784563004134402f800e2ad45c3401d8436001a00acde500170034005400f9d8600360088b87066224a2002c01100062e1c0424003802200545bf80051a5600b40068b85001e157c125800b0e8e2cb400e83930f9a009c4f78b4300062e1c19880d91bca07ec1678f011c46009401b8b85002a2dfc3a38b2d001e00741c98b43000a1f34001855f049612d403883e51e02388c36180390026002c6f28d2b03f60b3c6cb82bf06c2300411d8b7b170a27bc7b98b8701e203cc2de8c4b02123c4c01d81d91a36289418d813d005d00ee0088007165a182c30d80190efa0bac2654039800e00444f783e5170e2cb43538aaf1302298c56482eb10ae217400c8021025500de0eb86df0db21942016c395057e36ac3618d96804b002c6f2823b06c23004012402796f6113c2e18108804b004c00384b51e26324c29d8f7309d20f24138805d00ae0bac5418797081d000e0088007002a2dfc5c3801d16f60cc406c800b0a76002403883e50f562fb410380030b7a158c30d857b096209640d48399036e007e295805a801f001c00a801d16f60cc40058b87000a1b440388b8507ca0db41b88473003e0a9c012800f14da0da2007c2a700162dfc3618b8706622e144f78011000e0aac4f680f9042a01641cf83a30a761b440388b8507ca036400782ab04be19d40f984bd0ca5003e0ca802704aa14640078185012208240714027800e0aac05c81f3092e194a012c005170e00745c2800b0da22dec198807107ca0db41b88473003e0a9c1d382ab13de105c00187ab13da009412f867507ce12f45c08c850e9d00960038027019e002c1cf83a300e22e141f28519001e096405c400f995a0bd4007401f800e0e9c155853b13de0f945968141158e092407680e7082e1d5400187ab0522194c2368322801b00547118d2b001637945bf80050d9a2e143a181d7003a3c040fd82cf05a20d8460084e904762dec198800d00260054711800b1bca34ac0fd82cf16fe00143668b850e860b4411d801d03ae3c041b08c0109d207f43528b7b00121d1c596839316861f3400f8011002a2dfc0028747165a0e4c3e68b430abe2e140e68b7b083200244f783e5170e134c2348b8100de2afc1e38a2d146e081c5b282e70031007e267898100ba2fb42de8839079100360088013170a00545bf801d1ee607f437186a508320a745c3807107ca3c0459680d906e20034269846900ae0dbc53781ad028e128a006c013000e002c0388b8507ca3c044c0805d00060dbc1a981d500ad0016009800b1bca2e1400e8f01002a2dfc5c38e23003e2df4098802d156200143a182d108d208ec1b08c01043a07f469581d700ae0dbc012805c800b2e1400f8b87004a001c01c8b7b0c2600545bf8037005a2ac45c2801f16fa01c44f783e5170e2cb4191811f04b211a45c08397157a079c33b86570b920a440688181000a06240064039802a388c0058de5170a007c0988dab170e0074695839506c2300478084b51e2608ec649802d15622df40128013096a3c0402e889508d2087201bc011000e00b46238b85003e2df400e800b00e227bc1f2801516fe2e1c596857b1162231c01b81311b563c045c380250022))) (q (q (ReplayFast.packedGroup 5 0x6a00ec00700160f9403883310002096456380ed0c7d002600485251709002600f8011002a002c0178013001a000400e8d2b03f60b3c2db857b0e8e3c047c280090082365c6d583951ee60d8411d822b014600fa00fc00700222e1c00083e505d60d4200ecb85186600740018b7a803b365c004c02f00161d1c5bd8d2b008220246d5800507ba0cfa001c011005e1d0c000807107ca2e1c19883d7068a0dfc5c08acb0842245c1254001800e2e1c0188003001200045be810303be026c04b8ac90fde1d54658401b801e0034009898b059a0884537822703590006017800716f6276c2e3860500022b244164009805e00c404e8e2300121b0c00b802f001e004c0068011002a00c400486c31a563c0404e8e2303f60b3c016823b096a3c4c6498b7d1ee61b8c5c28b870006134c1b08c010da2017c1e48a6f035a128c1898056802f00bc5bd880900390026017800b000e027401880030aa60cc45c381df16f6029404d809700e20f9412c8ac905d620b414b8001058200242e3880d004203ec3678343032615ec068820b003d0026017800d002a001c5c38003159220b4780809d1c4634ac0fd82cf006200b411d84b51e26324c1b08c0103ae00aa001c3e5170e00240128b7d002e02740018b7b014a1f5200bc1f709c200cc41680ed04e900260178013002a0034004809d1c4634ac0fd82cf006200b41b08c011e0208741e4823b096a3c4c649805c8013003c00a802f002600340018039013a388c69581fb059e00c40168361180208ec5bd8f01165613ac5c289ef072e093c3fc81d700be07f43a3805d006a006a001c015001e004c006802f16f6002404e8e231a5607ec1678031005a0d84600823b170e3c045a18c3d00061ef45be801d00be2e140fe805d0792005c0098015001e00340178b87013a388c6958031005a000c3de801d1e0207ec16783611802017c11d81fd00ba0dbc02b82e307922cac01c8b8513de30f45bd829d03ee108448b80430461005e00b882c807300540068013002200bc5bd80091f0a02747118d2b03f60b3c018802d06c2300411d8b871e022e041718039168630f400187bd0eb62df45c28f730a4a007401f8b2b0086005c0dd825b0462245c3fc4039970202745bd80a5170e2e144f78039053620b43ea81f6807300bc5c2833107ca13fc137401d803a00546958b39000a0f740a24035805e2cac0188b8703360e4c01a882d170a07dc4f7824f0ff100d60388256806300bc5bd8809170a001c005802f002a0074007800d002601c41198039105a14e45c38035004202747118d2b03f60b3c6d5839506c2300411d8b7b014a0f9478083310062) (ReplayFast.packedGroup 4 0x1d54656401d805e00241258b8480372dec0008b85001200bc028824a80132e1458580008007001c0c58765135201ec17280cb01250006003802f00022e1c3a380031c461fcc5be8b7b04ce0102001c01107ca2e1c0008b85000623245be802100520d341eb80a10806007449885310845000e00180090036007a001cb85004a365c0138b7b002a00bc008800d000e004c5c38021026236ac5c2800107ca3c04695839506c208ec60080031e2612d40de8351192608741758276804f00bc3a38b2d07260072012c007002200bc3a38b2d00020f945c38025004200a41a683d70af6009c6d487f3003a2dec4a885c70b3227e44fb8342804f34ac62440259b5634ac624401f8022000403883e5066209742db401b8012001c008802f170e00045bd83310a76157c5968b8504b621e43aa829d157a009c1254009805e0054006801300022e1c7808f13096a34ac0fd82cf02de002400f8f848013002401081bd1b562e0475683950bae118c1b0803680130044017801d1ee62e1429b8531170e00045bd88090b6e15ec19889311a56100c25a8f1300121d1c596807107ca254401489f913ee2af400d80250b8e2e044a4834312aa20542d688408037001c0068015002607ec1678b871e022df46d587f3072a207c1b0823b045601a46008c930dc6)) (q (ReplayFast.packedGroup 3 0xc35c853b165a090c1a68747000a134c5418023052a098a002c009000e00bc000800300161ae43f98e2304de00ec5bd8015170a004c0178001001a003c1288131038a08ec1b08c01007a2cb402e83231d5a1cec5c085d71e26202400280ef0a462254300801711ad002e0048011005e2e1400086b904de2d245a1874707d20b8c1ea801916f602940ef8809000a081c0ce84cf0b86098a001c00317020b8c3a44003800e110c08f853b0eaa23ac0048b85000e002c0088001003e133400d801d13de110c29d875500b20d3408f884b167e12741e884b907fa08644958ac7191a0a5c3c585310005007e00384430a76) (ReplayFast.packedGroup 0 0x170e000c5bd8b85005e01140004003800e00bc0048b850002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800000800000800000100000000400001008a000000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800000800000800000100000000400001008a000000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800000800000800000100000000400001008a000000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 85, 87, 91, 100, 122, 156, 183, 207, 231, 234, 243] 0x804800000800000800000100000000400001008a000000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
