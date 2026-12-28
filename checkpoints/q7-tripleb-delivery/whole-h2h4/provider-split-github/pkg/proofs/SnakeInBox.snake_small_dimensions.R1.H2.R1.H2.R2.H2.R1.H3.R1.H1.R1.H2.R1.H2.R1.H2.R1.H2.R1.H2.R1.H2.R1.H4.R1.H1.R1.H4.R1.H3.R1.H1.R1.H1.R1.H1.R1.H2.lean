import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12581a)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239462865)) (.fork (leaf 0x13e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1288a0)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6704e)) (.fork (leaf 0x1d22e454889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1422644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdfdb836e)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3a473867)) (.fork (leaf 0x1a228448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb355f2bc)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12a824)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x1622a453889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc05792f0)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcf597242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc838e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd65a5348)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11d80a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x142854))) (.fork (.fork (leaf 0xea19422825) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1622b45588d) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10915f) (leaf 0xcd593242)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644a889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba372)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43a839) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd4da2246)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c63867)) (.fork (leaf 0x16625449883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xeddd4254)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c428831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x131832))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd159b244)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14224446889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb155b2b4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x112a23)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe9dcc252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x120890)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444680d) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844f899) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x101163) (leaf 0xd85a9248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a1f41e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbd5732e4)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0x14622c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba16c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x121812)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da394628a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 62, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6b056)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b22644b889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe05b9370)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x106605408))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2844e895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431823) (leaf 0x123896)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xecdd2254)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x87)) (.fork (leaf 0x1d22a453889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15226444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1d239434865)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4d897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdd5b3364)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x122894)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16629c51883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1298a2)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x13a2344580d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10e1b1) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x124898)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb8569236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10a13d) (leaf 0x20238460881)) (.fork (leaf 0x1111a7) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c6985b)) (.fork (leaf 0x18628c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4781f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5288d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xce595242)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe75c738c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22844c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc6d8623e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0x102a03) (leaf 0x132834))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd5da4246)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8)) (leaf 0x3a0380688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5b036)) (.fork (leaf 0x1722c454889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623445883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b736c)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x106a0b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb255d2b8)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xeadce252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xca58d240)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe45c1380)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148860))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0xde19c2782f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbcd722e2)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239452865)) (.fork (leaf 0x15e2444788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623c45883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe05b924c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x106605262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744a88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x123816)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a8a4)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7)) (.fork (leaf 0x1722a453889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x129822)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2744d893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc7d8830e)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da394568a5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f42e83d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x124818)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c698c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10613d) (leaf 0x2023f470881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11d88a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b124a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcdd94242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2cc51833) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c7250)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1722844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12781e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd55a3246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c53867)) (.fork (leaf 0x16625c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xee5d5254)) (leaf 0x3a03c0700d119c33048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 6 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5a034)) (.fork (leaf 0x1d22a452889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b724c)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744d895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd1d9c244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xea5cd252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc9d8c240)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15a2744680d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844f899) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0x107163) (leaf 0xd8daa248)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb9d6c236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a815) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbdd742e6)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x121892)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e891) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b235462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x79072)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe0dba24c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43a859) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5602c)) (.fork (leaf 0x1622a452889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12681c)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224447889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe95cb252)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x120810)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141852))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xd7da8248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c69853)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5)) (.fork (leaf 0x15229c52889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbfd782ee)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x13224444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e26c4581b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xced96242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15629451883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc8250)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758723e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2444688b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43a83d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd5da4346)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2b452825) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa)) (leaf 0x1121d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc31833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x6604c)) (.fork (leaf 0x1d22c454889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623445883) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdfdb824c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x108177) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd259d338)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16228448889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcad8e240)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x128820)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbbd702de)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12c828)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a410443d3944a216c56a8854839332640e48c9a875b0eb451142af855e28821e6c26d04ce080a1e5ca1901ea0fdc15f41cd90a6073442c43c9943a272c38a43c5934e26321e1c2130bc218c42ec43c1944a1f2442943bd90b62b2c42c43b782e628621dac45308590ece22a89d714390eae43183aa87630cb418a83af859e0b4410143ad873220dc1d5c86704110e8e1ae89b507390e7e4dc89a708690e763db890711a10e6e3f987f704090e66511883303ae20da1cbc4450de50e4e16382c304050e4613982dc859b0b341658202871f0acc15c820687133b0476842d585aa33ea1c2c2d519f10e0616a8cf686ff0b5467a437b85aa33ca117c22f18150dde1178c0886ab08bc6034351845e30121a7c22f180508e611c8bfc869b08e45fd434b84722fe21a4c23917ed0d1e11c8bf4847f08fc5ef4345847e2f7219ec23f17b50ce611f8bd8866308fc5eb432380162f3a182c26516f90bf61328b7a85f709945bc42f784ca2dda179c23b16b5097612e8b4a85cf09745a4425f84be2cf2138c25f167508de5968271046e2c7a172c27116350b8e50a84ca85c3284425e40dd941e0372038ca0f00e10b7e4d385050df90b76192831485b716f42df8a3285b3343468782d78f96289216accef000233c215fc16f143103e650980f701f10af650c804f144100ae50f828700560a3a152cb5316aa09862838a1a84b71474512423f97a6084c5ea423997e22fcc07bca1901ee182450e423597c2298c5f14233981a303c094c129143108be5ff8223180103865e08bbf14ba2e5a05fc0bf1755002e0058bbb175608b4005826304ca2eec0708b6d16fa2e3c005826504762eec0708bbd17462e945cb8b8b16f60a945b5422d9702296c5c140e197562d8c5288b6480170af4070826516fe098c5b8826116c209745a88233045e08d411c823f045a002c7678ecd15c1002e0058aee845b08b457e423f847e2c1a11cc239162908d611a8b24845f08bc59a423384b62d0a070c26504c608ec12e825f17262e545c18b7d16da2dbc5b28b5d16962cf415f823704662c7458f8b19161a038458542bf965a164c59442bd84ca098c11d8ba717522e5c14f8b8f16fa2dbc152cb5b16a6293c5aa429f972e2e0452b8b8284e309c4584820b161509c61198b0c84cb2dcc1108b7484c708ec1308b5e8477098c132823b046e08cc5978b3116522c7458f8b19161a036c585426584be2cfa131c25d16990986130825f04b62d02130c25d169d097e59b8003167109765a2820d168d096e117823b166508be11a822f164508d611c8235162508e611f8239160908fe11f825b1d9a3b2c56f425b80162bb211fc22d15f508ee1178237164108be11a822f162108d611c8235160508e611c823b1d963b2456e423b80162baa11cc22d15f108de1178233161d08be11a822f160108d611a82371d923b1c56d423780162ba211ac22d15ed08ce1178aff046608d47628ec315ad08d60058ae4846708b4579422f845e08cc7638ec515b108ce0058ae6845f2bd4116ca1315e1002e5078ae28013002454e800a8457002454d800a8453002454c800a844f002454b800a844b0024547800a800f002453d800a800b001452180068447001452080068443001451f80068007001451e80068003000451d80028427000451c8002841b000451b80028417000451a8002841328545088a2e840f284c5078a2c840b284450a8a2a8407283c5098a288403281c00541ff9406002a0fcc9dd001507de4b7800a83e31f7400341dd8fb2001a0ebc7d7000d07563ea800683a71f4c00341cd8fa2001a0e2c7cd000d06ee3d68002836b1eac00141b38f4e000a0d8c79b0015067e3108006833b186c003419b8c32001a0ccc613000d065e3088006832b183c00341938bae000a0c8c5d50005063e2e98002831b174400141898b9e000a0b5c5cd000505a6296800682cf14ac00341658a52001a0b1c527000d0576290800682b713ac001415989d2000a099c4e7000504c62708006823b136c003411789b2001a084c4d7000d041e26a8006820b134c003410389a2001a080c4ab000503f6253800281f7129400140ed8942000a072c49f0005038624e800281b7126c00140d9800e126400240d7800e125c00240cd800e125400240cb800e124c00240c9800e124400240c7800e123c00240c58006123400040c38006122400040c18006121c00040bd8006121400040bb8006120c00040b988f6002205bc477001102a62328008812b1184004409388260022048c34f0011023e1a68008811b098c002408b84c20012044c25f0009021e11c8000810b08dc0004083846a0002040c22d001101fe113800880fb0424002407b820e001203cc103000901d6080800480df0334000406d81920002034c0c500010196049800480c702440024061811e001202fc08d00090176045800480b302240024057810e001202ac0850009014e0418004808b0204002404380ca0002020c063000100fe02f800080770174000403580b20012015c057000900a602a8004804f014c002402580520002011c025000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe0417b84e719b50bde2688ce885cf0dfc17384e719b10b9e2688ce685cb0b941aa809b17d20d2a172c23318290a96152835106920ce45f342a58466304a138c2f709520a94173827105ca134a2e2c5f11435170e2f286c90a59126638086ff11ed0d6e11589e31409033e109835b01aa033a240c20b09311136109844c88e31204513446f92062414238846e847b0004123835904791706109812101e2033a2dfc20d080916f610d87968b7715dc552857c8b73286c37d8aa70df110d621a8a26886f10dc51341cd839a28922ccc435144d10b62168a268b2f10dc51345958e3a28722c9c7191439164637b8a1a8b1b1bd450d45878df6286a2c0c71b143915ce38b8a1c800f001c3d142e985d2288a2b8c0010f5d089e11389788adf08a44f0456d800a1f7a23ac22b08e914c611085308ad7216c512456790aa28922b0c85d1449157e41a8a228abb03dc50a860a8ab7000411e4559906e288a112c2251171153e10980ce85d70bac51142ed85da288a178c2f114450d4e112835285df0bbc51145338446188a033c20d00cd0a1e1438a1e8a5f082c016417582ea2862142c285143d106e113841a82e305c450c405b8006016a296c2130bb106f60de8a1c8463001c11841bf837e2872154c2a914410a3e1478a1e851b0a3450f42898512287a295c22b14090ac61588a20854f0a9c510452990b22892293c853144914964c78a268a47264c513400980122822284c98b144d13c63798a1a88ff2654513442f9322289a1dec98d144d0cf62178a2685f70ef4512425f841a13c2116c00908fd026e19e809b17922efc2db8bc08137142417d8bab045a0bec5d585090136097c5ce8b8505ee12a415282e704e2134c1728b17148e2c62116cb97173608b412f409b9702026c5c145219b6a11946db451f8ebe14142bc451d81de0afa286ca1901d205f40bc436186c2080a269c4d316550bee17d8bb28987130c74a450b89863a4a284c2fb17690a961528b56895312a45b34507830a286227bc963129913d650f8037006a0a22279ce6f12d639c2277cd610576358a276cc990e56326a275cdb510d236da044ca1f050e022414444e9800a081a273ccd50436334a272cca71952326464d8c8d14ee3212271c715143913861898a5506350a2e1458a1e89bf287c1478a45051505de0bb8a1889bb26844cd8a3289b70c64542831289b321944308a3289af1fd43fc83b5876a289a26ac31f06760c6a1e4ca1d0a360f22256c3fd02220f1a1a1c6310c6e081210dc21b0f222872191c1fb03d10bf60fd81e905e706bc0d68202855b0d041a1829f8a36168a132c2f910d2288a131c2ad144108fe3228647040908ee10584ac8473286c37d8ab50ded08d650d89a5045f179437940bf943a17f43928718801708d426a822f047209745f7823f05fa0bcc005823b04c609945e78bbf17a22e0414f80bf17062f042ad8b54817f2d6c5b780bf17062f042c08b64817f2df45b58b7b17222e8c05f8bb685e70bcc5c5832301c22e7a17ec32301c20bf45d18bb900162f4226ac233183108d66168c2b09aa08d460e44d584ba2fac1a68377068b08cc60b425d868a135417d8bb904ba0bf45d244d5979a0bec5d98bab17962f0452f8bbe85f709745d08b9f053e097e11b8b8684bb08dc1798b8c846f0bec26a84d704ba097c269823689af0a945ac44d589522da2269ca2114322ca40288b2689a333840038ce28997346c0028d1c8993288469482811a55131e6f784131be1131650f8e6507d6399a261ce91090e3a3a25eceb104563aca182ceb900123aea17ec2f317220c14254826316d90bce17e84bd054a0bca25ec4a916d506e60dc8a1c8973286c4d284b58bda1bca255c0eb02fa05da254cb6304b62d92253cbbf1782172c2e2820882e712cc2ba416f943205bc03c8172894b289c4d286bd13251286000826f0941128e12482e88943091c11e449f89fe1bf224ec6f91435117e197832508be15e224dc9591295126629a84b30959125e07b825b0e2606e224ac5330a6a0812249c8d315922352248c8311445123e3788a1a891b287c1f5802a8917326464d873d143507060e08a1c886710cc5134489944e271c4c54487936e286a0aec5a702ba12162d88208890702bc1a083168903268c4ca409d813a0284101447d86e60dc4101447b944620dc564883882bb169c0ae85a288f30e3c144447783d207cc53c875688e720cc51144718b8e1724519446f921224144818907041217042e18a3288d7390c4858e4488d3087408681ea88cf32640e88c9a88cb21e4439820888c729940ba446190ae289222fc50114450aae1558a2088bb312462f445b90ba2aac42b44599076288a206c357081911563e48204889b178c2ec44479cf2089c73d444594e607a2218c21507c510ae51288ad077910a618b8a8b0625109e6c28d9a884737f41128dfe882f3a6c20b441f951a10d220cc71f14390fc61f88ea4882f0fc47514415920a240c519441391662892208c5390aed103e4e189bb146510362218436881727242fe88f6880b14cc27843ff8bd2082207fc40d01fd0fee50c83fd076d0fe643a8a3287e33a7c1148ea087df1b6c36c820487c320341f043ed8b462ab42d243e98ec614dc2ba43e3834a079a1f0c80b040905e60bc8a1887bf059c0cd820887b715d4556857287ab) (ReplayFast.packedGroup 6 0x1be61228a1e866f1be419b8a1e8df3229451146f7806614ba1f6c51b07d91bd60e988f68de710ec21c46f18a361c82377c45308711ab610a86ac854b146c293418b9886062c62242379862172a070c23701c20a92375cd6b0dd335046aa42df8bce1db416f46e79c86247c72246e59886061462246e3944a0eac22d82fb0f8e1444104445b88b62892370ce231c6d1b761a283768db731bc63b46d984b2149a36bc27f04f2080a36ac1a10346080a367c1fb021a07aa365cc990e6e326a2edc5db0a591b1e39186c68b2b287439285948d8f1ca451946b59b5a370a359ccfd04a233fa358c21d0d5b049c0f346ab809a19b212cc2590ab51aa6052832d062a09d413782f28d4f0ca418a46a59c4e1a8e71d8e4e84cb099410346a18c7a17e41f885ff068a105c1bb469f83f611a234ec72704111a6e13f827905e51a6618c8a8906291a5e63b8c8c8d2b289428d8529039a0f542d4469380020812348c4f904bd1a3e467819d11ad07b60f38a6b03d91a362d68aab0b4d1a2e2d785110b510f461e884ac8d13145c12f46878a0a1db42ba468589e2058c24e46758b5e13fc2bc445f8cea2872051c32d0b5e117a04fc09f0146080a128c7b904a2288a341c897113e1052340ca1f07ae00e414345958bfa165233fc1a50ca9194622186508cfb26d450d467b851229fc146462f8c5e113233cc5010b5e15e233bc5eb0411077646a81dd119d16362f5858c8ceb143c393841988322ae42c04655814a1952339c90712120822231ca1908c60eda328c48707790d8613980a30ca10d7e1af83608ce3272450e466f848a156a336c02f0146043c297440d881a289a335c757034a1e1450e41ab835606a41014669943e00cc32d46678492156a332c247040603541b281a90cc703bc2a7465f86de0db4101414d829a29a40a7465d82fa0604103465b943e093c1f282868cb30d9432bc4430871195610a81fb021a07ca0a9c0370302054a328c031025614ba327c54704bd192615d8a1e8c87387c71c46419c3e38ca1bfce0f1bca0dfa31fcdbb1b9d18361a48daa8c0f363c6d545f39b1e36922f8cd671af917be16c8d508bbf34f46a844d19a7a355a264c4d10991176664f8cb28baf327c65c45d5869e32222e9cc73191117466398c8e868f0d1c62f404b809630ea2e7cc21187517360258c348b97308461a44e789ce39242f98e3089cf131c2f98e34898f131c27385f11c21131e2638e2089cf139c1bf85ef1bcd139e26585df1ba1132e1bd85d91b790dee1a485d71b4d0d261a485d51b210d2617385d31afd0b9e17384e71ad10b9e16c84cb1aa50b6616c82e706920dec68242d985b234fa173c5c905ce174466545c98b8e173c65a45c7880a17346504405869e172c645434f869e172463a434f868e171c630434784660d3c625423380960d1c61b404b866208cc611402d801e0034105804b079a00b2106c80d09f2083436685170809133e4ec87c0898b276430644c393f21e6225ec9f9099d11b64fb87bc81bf11b406f4237846e181a152c237175e0a942628bc6866308dc19884bd1761111e22384c28bf717ec2614601888e180231ec5fb0c0118ee7208e548c7338fc72a46379c82394a319ce3f1ca518c670b8e2c8c5b385c715462b9bb60e12314cdb31b91189e6d88dc88c4b36cc6e346239b62371a310cd851b39187e6c38d9a8c3b35746b9461b9abe35ca30ccd5f1ae9185e1aa8d4885ab32fc16a461599820b52309cc971955184664b8cac8c1f31a463f460b98d63202005c00b18ad18260058c548c0f2ebc19842378c0e08dc5c44607970a2e72182cea906090dde7538304869b3aa475643459d4e3ab204dc09b187d0b9604d8c3c8017026c0058c4084bb0b94612409b8c0e0d141bb834d013609745f6460785ca30a2302c2e5184d0c16755830487e33a741f844c39d1a130a300ce8b0985142e744850a8bff3a1c28544479cc6111a2fdce61088d134e72f84d28bf3397426944a99cb612a22face59095117ce70e84c78be238321c2cded07090e066f58380884737a421184c71bed108e2118e048be317bc2f88de3098e37ca2f8c4231c0117be6e685df9b7217666d185d79b1a17566bd85d39aca139e6a784cb85b234ea1aacd0b06a90d4668483508697341c1a544c99a060d2216cc37b0992132c68082d91a21132e2658d1e8993132469642d599a20b5219ccccf06710bde66682f689a33324173437b8ba20dec2688cc709ce335a268c4d119c9174665885cf993a173664385cb98e2172662e85c7988e0d3e61983478466307a198cbc5054908ce2628233069e0d1c5f28bc3066108ce1198c10898b2eb425ecb85173109c658c827087132c5c138430587120c1425e8eb6860b0c1475f43898712131425e8eb4898b0c1475e4447888e39dc2628e6c888f111c74044d389a639d42628e6a89a7111c73f44a9895239cc2628e688953111c73e4385870a131c6fd4385884638221c0c381098e37e21c0c4231c0d0dfe1bf84c71be90dfe2118e0286ab0d541bf82d91a310dfe2658d2686ab132469a435186a20d5416c8d1686ab132c6924351899234ca1a5c34b06a20b6468a43518996348a1a5c4c91a610d261a4834b05b2344a1a5c4cb1a410d262648d2e85ab0b541a484e719bd0d262688cec86730e1419c84e719b90ce62688cea85ef))) (q (ReplayFast.packedGroup 6 0x18b217bc2f706950b961728c508137026c62946318fb218c24b7c7d91c510d562118dbb1ba90d461a886b306aa352a47ac3511a8d1f6e1a88d448847108c3ed43819bb20e02475c0b111e910262048a188eeb1dd450d487f819223aa3e2c7c510fd1c5e13c82c30e2d232e4658a1a90631fd4418458d8b1a286a4b6c3590e2d1c063af8700922f14dc3be85b30b4d193e36184fd0c9d09ee13d89168187031406142cb86da0b2a2a4c8090a9100be050802e8cf719ec50f496b890e25ec219407184c201c23ddc25114221eea2e7c6050b9d25a610d878503d5211e35d88468ed3105423787690af115ce2b98a1c92cb085c50e49618fc61f8410249558fe2196451389ef134e24fe4e3847e885f269c2174933812628c2495c6c50779247e0598314923b11f42ad491b8bc213c23deca270fea271c3de491786d21bea489cdd707012446026852e921f0f9c23a490b959a1422480c1030af51dae51387f5134e1af43b548f58166080a479c4bb050d23c619f831a91d719cc2f588d091d3179429648e5943a085407781c091c3241c3e388f891bb17b450d487d8fe61f2443e48db8f420a3a466c9b30a55232e2ee87250b0d20c64d386bd106122ee06182048cb30d8c1b282028caf195c32c83630405215e50d885709e1211e27e88468f070d0418e40678162019a061c0c3017a1ae43c140a7814e02ac101462b8c5618b245cc233068e11743728c2e85ff0bfc51284eb144501460288a18916f36fc45ac7db1ba6108a459c579153e15ea452c7850ead1f9650f87e5051e1e8451042ff9b6a0bfc6db489d935e14aa440c51b144921fe3d9857090fb1ed42b8463f8c7e0dfa43dca3107e6060c1db48798fc208fa419ca19024e20ca43ac645128d21ae44d889490d3055c524815490bf1aec28c869090bb14fc27c86bb108d216e08a8119040521662f68959119d215e561848e85030a0451048558116081a429ca1d190613b46468ca28d4b1f6435244ab8956286238dc71b1445214623381c9146121362f488ce909720144048204908f202428c825e85970b2c422c24504ce1bea421c9a50f51139665484e519063232420c1ef14a6079a41dc67311f911c64e38470813b080c04e852e9073326439b8c9a906f07ec0a844f5943e0a2c53e82888113022427a8206906b1f64713483387fa0afa176ca7d05d920c64e5899684a3094450f44e38f0a138a417c75f143520b63af85050ae920ae36289a7132d20a64688ab311ad11e650f826b08f120863e48570903b26944cb44b98972286a344c9c7132d12e636284b88c130ca416486988a93152434441a78c12069c50e44858b5e1212409c5a7155216aa408ca1f04960a3a028c0511441020629d857880ff020403f83b690072864075817d02e9200651189a70e39116651184590abd09761c48c3114323074372825d18723132350c4f30d4117ee27985fa8c571e5c315437f9c161e5c1bf45f589e617d2263c3891c161e5c13886b3098e38e2211c797084518161c4860489931acc26442d987121acc13882d91aad0d2e359834a8b8f0e2413885c719710d4635983508c2f1acc30b42e587120b923efc38904b9012e13883890095026e1c4809a869309c43598389069236922f7c27107121acc2f745d5871209c42ea4405871209c4202437b84e21acc1c4837a85cf09c41c486b305ce35f22e6c271071217322e4c38904e217223eec2710712171c6594347871209c41a34233871209c41194331871209c419840e1871209c4070434f871209c41a78c8e8c1f002c307460b8016182a306c3890d6609c4306463d89e618f2223c4f3088d1806279860089a713cc26945f989e617e2318ce0b0c6118b6705862c87031e5c1c043858f2e37741c247db9c16384a3ecce0b1c291f5e29e854104091f56079854e8053053c01481548fa704840928202825f03d40df412d825a04bc10147d18d8a1af450e821503dd1f3e2728c6d18ed1f364a9895714651cde39d873704111f2e50d86b70e4e08e23e0c8a30a551ef64d185248e37226c38d47b984de09d410147b1944e1b4c4e585088f5f144c23047ad978216dc5df47ab970214ec5c147a98ce623523d3c21503dd1a7e721869f1c891e961388389068e30c23d1c2890f430ad415b8a308f3f0e3c12a82b089631304258823a8f3b286410a80f502ed1e6e6a68a211ade35c43ccc4ef1aaa34dc6a047959ad635b42778d370bbd1afe1f885ff082e1e522b9c5731586138a304c6bf1435002e1c48609001630bc372400b85ca002a1c4cbe10b8a2f8a138ca1f071200f413846b38d66287a3cbcde1066e377a3caceaf060914562a4851504bd0fd608d83f5078d1e4e05286a6805f0464017479183ae07142b5469f923e24741044097812e1a7a3c6c92111fd1e2e4e489968deb1bd447e478786520c722a6c5490a9a08123c1c2050c060f0a3c0c9ef132d1de60eb81c50ac100be017852e8ee316a408285a28ed7289c4e585248ecf098428282ee8e732a8c2bb471f8b6616d4519471d94461ee438dc50508e5116655284588b1b1c6c551858c8a1f16bc28785a887ef0fdc1e345bf8a2a16fa2c6ca1b0e4a163238dca1b0e4a17ac24e47198b661da42be471784921bea38aca19009a286420180f5024a0afa380c77503d604320cdc4f10336164237dc2570ab5) (q (ReplayFast.packedGroup 6 0x88410449dd8b7600f44e0ca8f0af124ce3fa8a2491731af44e485248f57000447547a594c20c6a379c44b0de51e5e0fa820f03dd17be2f785f08e3729d4102453f8a7e217a108c1f5042207ba2dfc6bb0b7d1c263da871a8e0b1c2438288f68d67146c4e989b6812717fc20b408f8126023a350c28705160244499408f865628c4047831a8877289c21d844b0b31187e5398a770c3d132e53b8a06884729dc53989dc8713299c3d588b886ff29cc53387ab084509c653987ab14ce27041bf86b304e20e242658dce89e7299c3d587a489cf29dc35044a994e6299c3d589c109e60e2470587970d6609c427384a8898f29cc53387ab1382131a2f8ca730be10b6653387ab13820b622e3c7ab14ce171a310ca730c41109e539842680971eac025434994e61eac53389c1069117be3d58a670bdd17563d58a670ba910163d58a6708090dee5398a670f5627041bd45cd8f5617322e4c7ab14ce17223eec7ab14ce1f721a3c7ab14ce0d1a070c7ab01c11176533845c869f299c3d5834e8c1f299c307400b94ce002c6348c808c1b29cc53387ab138218321f8ca7707e1105e53b8416954f29cc6c04aa594ce319a551ca6718c52a865398d828ca700f4329814e94a3287c528828e952b287c3af851f152a16ea53ac60311ed165e513859714ea0cf254fc19b07592a7650d8505136a218c5364a9b86060a1a52cc31514b20c6a528c33714a10c4e1a080af06252a6614b828e91b70cac46d469d8e4a1a72016c03300592a5e282875f143e14dc242857d0a3e2a5601e8a8f866e0a1a544c0d50a9d02b601980ac833b2a24247819d032a28b2546c9f50a8a1d5a545c75f113615141ef4a898332067c47d4681943e0cb434042e794ce29cc3d58d4d05cd1afe53b86010d7d195636a8654950f17144684a85994a31bc2e94a8192b218d44a44a7d94ce1eac2e6845d0dc929ee2eb82f694f32a0c14240e792b228ba068c0e701a2153a53bca251d2e275474c4a739aee29cc6bb8a250ff235e2539ca23059235e2305ca6718ce182a272cc9309c91cae51389f10a451bb639581cf14390f7e376851f0aea045c1ef4a7182262862536c4f107be1642535c0d50cc5299e62c81a718b51f3e50e8c8519221f3a532ca2708860b1419e4a63814a0cb418a4a39943e288c18d832f147128de5138a370859298614d828e94af0fac52b4a5f806e0ae427a4479806e11e2011c24f0cb2008c1434a5d906a38ea52dc03d050d295e1f28a55920e235a41ec89b1079294e2ec84c894a300f42ba4a4f849e0a3a526c9071051291e64c81cb1935085e10b80af03d904960908125075d29161a08099062d290e512846115a6159a2b8c205109615c2520c2d3062528fe19b831a84671eac5d587ad04650cc63d5833093bf31e464689de947b0cdc2bc4a3b8fb6356251cc505092128de5488432946b1b04361820486631eb419843d388260f4c28d8a24945f2534566894a8a5b19142964a2d91f62b2c47e432b86420caa515c2f7194632da514c07d040d285e03681b8942b226c50a405f85d2017c1784a158a0a20f2509c0f3019d108e4e0842307121acc13884cb1ba90bde4e082f689932704264433993820ce230ac9c10c290b564e082d48bdf27042f742e793820b9a508c9990e3d283e2f58484941b0fac50f4a0b86be0f3c1e3407980f201d40aa4a09912602d418a4a079c5e25bc71d863b0d4211ac727491b9436141448d4a05842a079a056c0ad009214ba501c43d088226ea23ac44108e928060ee819f0411010601f804103710ea607a83a893ff014415f46a5944e269c3fa85248c3f35046ad89fd0c32360c30f8d970c4636b43158dc30c66244c35286a093fb356c3cd43c5944e1ff41e249fb944e27cc403850893f314dc3af875693ef13ac6d046db994e139427686da93c3269450d43d987b20f3c24946af98861abc62246cb8d96286a4efcca518da174a1ecc3d9143d27764e08e2f0ba2328c65b82f71a8235546b58d811b2636a46df88b512de38ec31d85d30bb213242ef85f10be618fc7128e371ca217e422383f10dba105c28585f508d6392a4edc9a30d1107460e881be844b218411249d98eea275e10d81ee92f31dd427848639446218c4bc49d1802e00441d749cf8d921b34102478b8d7a1e2a1dcc409077225324e2ca27101e14224e1c4870886148a4e0ccc50eea330a04dc09b186230e2204c409144126f650d89a509e11a9e16286a68a97091c14345478a8e152c10249bb830605fc51844fb89f6097a4dcca330e5226b42c849b7944a149c56785669343253c55e89469337287c192824f0055246e50d89a70eda1b2448d499585e619642a74993983a173c6268c4f0dca30bc2e54445814a07ec22281ea932315644c7c32f143d25d61348974931b273c004498b8f0a14dc2d4498993e208fc3c289878a6e1d5a4c1ca2510160f024c0c6bd143521b66df8dc109d636842f943f990da0fe2316c62d047525f63bf85b30b5925ee15e82be901f203c51249798f6e1162240c0c1090125de4ce871e86570cac5184975864a0c6a4b9c4b70aed0da61b4836b11d525c603488ea8fb3088c242448186861202318cd6b09de2882316c03d143d184e4d5856e8c23184c3088c99193632446428a77190504c63f18948821304c408485aa870b0e14318434b870a) (ReplayFast.packedGroup 6 0x36546cf8da8844b367c6d640c58a0a289450e89d3143e28640868409018a1da41128aef044a289450c8a1d106234e46578b970662264c5518c1d0fbe026c5528c7d1906324436d8cbb06721f6c305861105aa185c50f86e509d6395c1c48a85186232dc2ea82f709923504268863113fa356c5538aa10c3236643108625164d2bbe10e81e70e02069c0d681af0f722bbc0568239075e0bcc26d84a108260b5c382c7050a4d2c9e6e58b4e844b10245128a19018a08923b4ca1d10623a1469c8caf172e0cc44c98aa3183a1f7c04d8aa518fa320c64886db19760ce43ed860b0c220b5430b8a1f021a1b9471784eb1cae386c23582251b961da410e8c6d03ce367c63b81ad035e214c3dc8cb7015a0bdc1d7861f062a0c946c447699c3628744188e851a722e5c1988993154630743ef809b154a31f46418c910db632ec19c87db0c16184416a8617143e13ac72b8389150a30c465b85d505ee13246a084d10c6227f46ad8aa7154218646cc86210c4a18ac35189131b86367c6d64225943a14fc44d850513a614e428d8a730c061ae42b986f5017e086c24287010af103165128a1d106234e46578b970662264c5518c1d0fbe026c5528c7d1906324436d8cbb06721f6c305861105aa185c50f8a190dca13ac2048e57015e02c4059853b0712217c5428c31196e175417b84c91a82134431889fd1ab62a9c55086191b32188431280c50cb22c9c6e58b4e818b32bc0578c310f5a2eac50e88311d0a13b46418b971a7213ac72b8e1b16a2287428d853b10be14144e98a1f11360c4418388ad14e62bc451080c50c061ae42ee82bb169a28b437a80bf0f1e1214112876896a3372c31586a31226370c6d78d9518da0b9a5a7ce85121a36546d78dc312260e1426588b51b7e367c6d44b27943e0c44187830714e62bc45108213052e2c9a387c70f0e0e08e25a6ca1d0ae6168c30180fb04092d2e288853094eb121453a815c8e67269c4f789970d9a1b24539448b9932326c24587329693188c6d6862b168f370c48986a39c5e386c23586a289cf18cc27349558d3606bc0d683af05e6255412c445d88ba1742241c26909052b860668ae0968b31b43ee47698ed2255c3b988cc96870b144ba499f93c6267c23f4b41939e1a92539c89b0a7229ca59fc90d0c0d2cf650683b8967726fc3e64b39834a085a2b6c7c70f6e15b259bc28112c20c6a59acd6d154d2cce5848ca29663286461886e505cd2cbe3dc86f6817302e4047402d815600b2596c487088611ca535c10b14d524ae51389f112552cae22f8595041126e64dc8a1a96531dd42c84b0989da32124a5cb0909910396072894a964f128447546938d2623aa556c5eb0332123a0e5cc991936072c5564389972e30745d587ad07112c962f5848e8cef0a5c578446782162baa195c6770925072650f82690392119c58e832a9647289c0d28a36964300cc1454b1f8bd6124a0e7cc99193620e40e781cb09d12c7664c8c9b039e072c1c74b1b92de38ea58cc1f503e52c5e32c8a6496132c0c2ec45dd8d721772561c6590941243669c8a1f1442353427785f09193287c1f28505144e02c40598311060e19641438a65136a00f41cc85590af612142fe88fd03f2243438f48c3958615d20dac2691441062660e8a1918621b945844101943626d442b88c9118606244a788ff020206d41024b15814a0c8a589cd5505252c462018a18961f32ec19c4035806a2152586cc4d15450a1614282869617045450948118566204227ec4fd0a290a4e6b58aa6850b0a4c14242db85b619ca584c5cb08b91aee04383748a2b1aec28a4b0792962b044a74b0588ba31e2195c32b15e12c0e22e85d2960317d457fc50b082d2bf66a18d5495f722d46a08dbf1aaa36a457ccd6b154e364a3cac795154d17566418a1d172e2eac2ea87ad0fba17642768c6e950b31e46418853191a2a1257bccb705ed2bd622e8c79191917565cb8bab0f5a175235fc9130c6620d471d8e4f0bf21afa1e2ca27139e0f12578caf1143d236e50f826911b52bce183828695e30a3c524828c8b93172426446a38c6620d4273c6a309cd2bbe1b286590f7202b2576ca33045226ea2eec60311d114b62ee85f70a592bae0d48a6a936712f425f478b934e1e2a4d6c9b3135a28ca574c2a10ab52b9e102864f8a2e193a572c4ef1a6d20ae4f889c710552b8e2f588d88be3177c2f84ae1818e28941d5851108552b7e4f783c49257289c4d3892a95bb0ff451044b5943626d425a4adb89921764376cc990dda326a4b2c1a70d7a25940f34ad993921c6a56bc4b715a716c42dd4ad1842a2872564c975143d2b1e3e3845a8e671ccc51947af890a16ea368ca2510ce1eba27dc6d109f52aa610d884092f317b442b44699436081450c86b90bca25e42344a15936a1edc5548a148d43287c01e86a09587045c2bc42359436141411a4abf8a0a08be4da822e8dd735345108a1f1a7213bc3754abd866e226c18a4519913615d227dc51909f52aee19b889b062d2ac65588a18956f03dc559c5c50a9d2ac61fe8a20955b1bb41034aa983e2235a4edc7f513b51e566a68a211a8635543ca400991620022547c0c9019a17ac3d44a778f6e295207fc7b508e501ce07f807293bb277450f4a75955616b2539c961115a225252dca1f0656296a533c4850af129863da8a34940f)))) (q (q (ReplayFast.packedGroup 6 0x1d444978a21022e372c512802f10563a143af8505143e09a46a684ef1a7230743ef809b0c162a9412e8aa318fa18445cb8331031231e427286150c2e187450c83f3080e38bc27584091cae11ac4da8c6d033a1d7c56089b50f82191c322850513a61adc42f8857020208e41028a7707be1c8c3e488a111fe12640048414833b287464281c913be174c65e85d706720bdc3ed8d410dd627f45538aa11b321884312850f0f9206741128dc312260e14319863d07e21b7420b85ff0bf2393c71d88351c360f9405c8a948a1f193c11f450b8c56370c35f44cb91462332211c9d310be115447f40b9943e09a454b85b10b5e02e40b6832505762bc208bc02f0ebe141450f8a2513ea224444187e10fc615e42ba8a35007a045c211864f047d108e211832515390fbe16883ee88d31adc3ab4445837201540df43ef875e196423343ad94a20a2a1cfcca314f50b6659989de83d7367c6d4416d875619cc2b6820882c30fbc4ed40e593e2276a062c2c505b902e64da8862815b171c17b409d88860b342cb402f94320434512802f013a02e42228a1c813b00bc5138a25138e287c50c810d0812027410a8a1b0d4a069c3e881ed0eea14ec06283e5144e271c50d89a708fe27a4282899f015a27741348a20818b02740178a27144a271c50d89a70d4a069c10b847f13de1dac6428c6d05b2288205cc76b143502b650d89c70b5e16c4237883b11fe1f1c5568484813b00bc5128a1d0ed6286a017ca1f143204345128409015a07ec33f80a50072025c58a81eb143a06b40d78a1b043605840b689d30a361ee42b98837005e02743018a0d0762000451788ad0a9a13f45a640b786222bca056ca1f143204345128409015a08540d2843103de084405880b30a76286c3ba81fd0a0a031407283e50cb22bac47587b9075e12844ee86f305ae16c405c832f064a0f6c35080b7073e06741d640e59432043405684311672085450d81a503de1dd4062850518da14ec5128409136a039464282d9144102e650f8af101720c6a211c409128e2cf4140828685b334e46578c1d0fbe026c3058aa5172e0cc44c98aa318fa184416a8617071231e42728cbb06721f6c4ef8cb705ee35046ad861913fa2a8431085d308d6386c6e58a1f143238bc51284eb1cae101c1f981c90bb213242688631154e366431282250c56370c3198913106a38ec72785f9088e0fc436e84170a1617d47258e371c4622d46df890d0ed1039650d89d310be1c3c42b8a2d0dea23dc2f585e5117e1f2424282050afa03b407240c58a0a14ec50f889b06220c1c040867907b616c401e8287141a0f9450a84850ce62c7a056ca1b144a28744e98a1f143204342048505119203140568aef1a7232bc60e87df0136182c5528b970662264c5518c7d0c220b5430b8a1d1906324436d8cbb06721f6c50c8a1f144a232406280ad18da31dc4298cb705ee35046ad861913fa2a8431084ed0dca13ac72b8bab07121eb461882d90c622a9c6cc862508462882173c51b13a6143c2d487710ce628b447f85fd0f8e1212056ca1f021a1b9465782e7043a079c0d681af0f7202b41d784db06822882173cd39172e0cc44c98aa3143a30743ef809b154a31f46418c910db632ec19c87db0c16184416a8617143e13ac1c48a85186232dc2ea82f709923504268863113fa356c5538aa10c32366431086251061031646480c50a0a289450e89d3143e286408684090e6622244498acd08d231b4173821d03ce1c040d38a21005a2554382823885cf34e46578c1d0fbe026c3058aa5172e0cc44c98aa318fa184416a8617143a320c64886db19760ce43ed8c7710a632dc17b8d411ab618644fe8aa10c4213b45128a1f14321b942758e5717561eb461882e705b218c45538d991b2a18946d78dc309962882234ca1d13a61ccc742853f1136141450f810d0dca32bc4da887d164e087423481e70e02082c0d381ad035e15e42ba8a210f720ebc08b8783064a2a72593cd39172e0cc44c98aa3143a30743ef809b154a31f46418c910db632ec19c87db0c16184416a8617143e13ac1c48a85186232dc2ea82f709923504268863113fa356c5538aa10c323664310862509d6395c4868b2689973a146418d39143e1b946578d4d09de18346df8381070a132c1aa8d9f06912c9e70d8d951b5e370c1a586a3070236fc6cf8da8919334e46578b970662264c5518a1d183a1f7c04d8aa518fa320c64886db19760ce43ed8a250c16184416a8617143e286437284eb1cae02bc1c48c79150a30c465b85d505ee13246a084d10c6227f46ad8aa7154218646cc86210c4a2c9c51284eb1a7232bc60e87df0136182c5528b970662264c5518c7d0c220b5430b8a1d1906324436d8cbb06721f6c0578389150a32dc17b8d411ab618644fe8aa10c42287c50c86e51862175426484d10c622a9c6cc86250a7602cc05880c513a6102444d873306220c3c18389eb13ca2bc45a7865911920bcc250829714412d3e2758e571c363a144868d951b5e370c1a586a3070236fc6cf8da8964f20c4510842398da287c1f28dcb143a13b46418d39195e13bc13482251b86244c1c28d9f1a9a108c6c482c5064a1e92418cdcb1c3618ac2358e2f0c66386c6e584eb1cae08946e18913106a38ec72785f9088e0fc436e84170a1617d47258e371c4622d46df890d0ed3) (q (ReplayFast.packedGroup 6 0x38e5138a1b0bda1ebc1d18a1b0eba141425a80e30d0225641d847af943e12b21d8c537136a17b446783b10f6a1ebc2598a34908f1edc526481f92b20ec240dc4270c45205e19683af01311ace3b886948cfb03a410343d9937605da1d8c5e91212124a100c20113e2289a100c9f504010d863598a2484032a341ae837304fa038c51283610ec614dc56b8a1b0da226d42f685050762123c2788201058a0ebc4ac820b14c22132100c7630a6e2b5c1ae85ed07460d9c50f8a25102e19cc33e820907b2257c4ae81990e6a2a5438f82011459205e51288670a22028c423467d8cfa0ffa1f4ca2507562b1c10443b18ec614dc56b839b096616ec2d78673076220a440d881507d10ec640f881707d10d86546837306e2027c50f827d06c20ec2546c27d143e12b242cc7b510b12a16209831a94ff141425a43ff8ce6235453b83fe8f5f1d8c3d74987944e1b144d383bc8b4b16ac55785a48baf1d8c4c343cb824e0f1a091c123040601341e54187830e081a285c959119d10be51386c5085d11c66a089fd1ab6157430c8dad0b7e18a4285412b944e1fd423840e38256289c07186c51435038e071812b144e28943fa848881c704ac4f88a2681a7034c07185d6825709f450d825102560d744da885894bf1b144ed48478636104c17d45578aae211a095c12b07fa287c53f8127078d295e1cd8ae68257286c1288959136a17b446741238256048a528c0f7057d28563728b0c93bb17a448488d2933f27d44b08894932b17a42424993896616ea4b2c33f062d24a61b9892892ab0c2c15842db9206241416d492b80a2013c2d145f7943a114c07a81b88753114c1d4412f943a114c09744ad87ae12b211bc5cf046e14fa14fc785053d176e2fb85da909b116442683aa8247048c1014361809a0d82494c09f076123ee3fa8a248ba331b463b85d114351c3e3878a1a91b3328c19c48c9941a2c1a24fc727093d22fe47f8ab911f50bde50e89d305ed22264e9878505ce212438d88f711fe03f444447438e8a1d0c4a34755819217ac37e47518ea21d544a344198832287245cc60311f9224e2ee8961128d22466b785be911317f44838a7490ff294c2768a1a8d9f02943674853835e06b417987b90ab520de50f826d164114a628d8528906328846a684ef1625176628085d88bff09e42ff434d944e1af43524305869a0c123ffc75f15191cce3998a1a8fcf0bcc58a47dd94f62c2405647d19b7e0e023e0c8eb08611e0e3ad8578813302643c14613937e184a3d3c8f51ab11e066e083808e6714143af819a8e3315b42df8b488c432ac4310471785e607ec0f945b98d6e1a742dc470f8a0a1d7c42b45d18ba20b62382c7b510411a0650f82730d011bf635b869d0df91bd624389a306790f562f583d4868b0d141bb4531915a0b9a289c5030a2614c2375ca9306791b7613487828da3286c360875f157d19b633683b08d7f03842e546a19ade1572335cd9f0be5194e1d783b48537287c1348b43064a0a6a318c10d0f4d18860038a210806286230bc6b713f115ae6d78dc28a7b219c2b544fb8a7a13ea30ac9cb0f01182e6cf861e85370a6c57845ff859e1bea2ecc209075614c22ebc01700262652296c6c10a590d4630a835085ab0b541a845d58c2a185a2e3c2d50c2d0d361f8834c868b0fc41a245bf954218822b6caa11b3115765508d9685cb0b94552409b81362a9219cccbd067114fe6278aa28047008c50f450f962e289a04ec09d144d13f65a08a2689c7069c33544cb8d8a2592264c8b9144d120652f8a1e87d70fac32940bb8176120224cc0cd10fd125e0d387d088cf0a043f344238ee6132a20bc7ff09f9101e1b2846687e713e42df43b9941a0ee21acc3590e2d03762e280dc85c70144171402d823200b21efcb4509910cbe32c809c85ef180c12e4285858a0ca434c425d943a146c2714253945a05ac249402f84a6156a003c007005e24ac50d422f845e286a0e4c8a31139067651688ff13aa125a087c10f0216080a0c4c7dd0991001e50d8a1f1442001c2048a25005e00e41968285141a09a4578829b0312029418b4189960e28bc3278878817321f411f4007805e14dc50d8409005e001c583895712a6289443e8a0d143e28841348a95031227b42378a2d08de26d405c871f033221944df856e8313251c327823e800f001c50d41178eca1d6c20a4007805e14dc003410182d617ac2ae4007943228840038a1d136a040408b8a25005e1d7c2828a1f04d210240ce89e713da24a40c4875f0a0a287c134820b01da20b438c857d065e228420a85b10b5e2bc415d829b02da0c6c2f583ef092506260c481b3039226d450f846f145a235c46c83e5032a02e20e4c51f152a16ec19788a107ca295c57888cf11ae0a6c2f5841515760c6c3be82c50abe0eac08180af14e9062632789b5143e28841348205146a23a42f2852d0392287c23781890171072628f8a9507ca233c249882311c6239c22d419d805e28944da875f0a0a287c1348409167a2a5405c89090bd628b40cc848e83130f9424940078202288408b8a25005e10243af86b70bba217c4e98a1f04d21e1428d875713ce27b40c480ed08460814481846f0f92147c19788a10906105436386d10b5a001c083867283131d7c2828a1f105a15f4197846f0b6216bc5788a2d057617f40b64101805e) (ReplayFast.packedGroup 6 0x221c441888b0aaa029405980b1116611f44ac894d08d21d1c2c2825f12c218bc47688ef0a4d11a644786350fc21f8c2eb8a351435102e15382bf010a01b447543698ee208220acc177004e28a2099c36911d6084c445855512c204cc0ac869114350abe51082af14960ac21b4ca19014a02c4059830f060e15541b4850514350da62058a230002098444788831116020c174848706d20dc4513847f138e28921b4c7e306d2196432883bf144d102e51180170002287c122826105d2286c24387e31446223c441888b09f225840618a1d081619444e7809c88170da412b43bf939e286a1b4c959063e286c27c84ff0eda17b41a188d5145e13dc482867312ce1c7c4b9432792b20ffa18fc7770a55095e5108281095a287a0c9cb3b11fd063e2428192825b0d7c1e840b5816a287a088c327063e26ea05ac0b5143a286410a880b101a063c1b48bab016a04b440387f515aa203c0888e57100e09cc3fa8a23101e1e4a088c111134a286a088c0e10c0a026c5468c7d0f9e002c3088c850f5a30c450c8b9714fa277c19c83511cae04441eb82050416386c1398a23064a28746e58d8b077e286472b83d7040a288c50d89f10416395c13986c50a460e44058847d04ad0efe65783910162095c57b8a1b18da0f4c1df847d11ea174c7178aad1d0611ac51084ef153a186c6cf84271a9a35646b7855d1b5a102c103824b1cae09cc159828e84cb36dc17f826488170bfc311862b0c66370c48988351c76393c30083450126134c7258e371c4622d46df8da91b262b6c3ca41939092213c2d5418f8fea288c4038e57101e0e4410988eb048a286405880b304e62b54234893d1286064c0c783d707a6286c47b89a505ae102a234c7f51446201c72b880f0722084c475824504e60c9418d80b5143a286410a8a1b0b8603dc1eb8a2110660a74147440b923a148a1fcc485041214442d5412d8fea203c403812d1445095e72b8add079504b672b8273072202cc058835f064a0c6c12783cf04ae288414a87a50cde04b41e34369900e395c13987f514460c944078a5882cb1b144d28522816b28644038e57143e09cc3fa8a23064a05944278849101a2b54407880b072202cc05880b514b20fe41b4898108fa102c4c5878513121cac1738765133211a2205ccaf143e059472b880f0fea288c403839107f20da451084ef1a9a02c4059835f08d6386c23e8e831c5e09cc3c98b970662181404d800b064a29645d587ad009634e441f8db71b3e372c6c58a1518fa18442e3861d084e188c3158633186229f463c8c930db62c3c3ed8d591ade15746d68dc3122620d471d8e4f0c020d1404984d31c9638dc71188b51b7e36a46c988311a82174457b43f99cae09cc51084ac87ef130410443d3824e0da41fb43c3848a0ba20ffca1b134a16320f8c047076d070e50d85e107861bfc2c341659cae059413e8a2082cb1fd4511880f100e395c0b28a21143e0e441b483f482cb201c3fa8a23101a2b54407880b1cae287c192827307220c6c52c80b50826146c0b2893d15b223fc20580fb038505963fa8a23101e201c72b8a1f04e61e4c192831b072202d405980b114b228640938ad51666288428d84131cae287c1398a1907fa0f4c50581650bfa07fc2fe80f70a36237c0f882e7090a086c4ff85aa83ff23fc493893b12c6259c0ff80f707fa287c10d83b313fe0a7411d803d0cf907fe2d4848503ae21c44bb88d682cb146c47b88f911c2258c4b38909090a16a42d5877f0982036c33983f902ca15ec0ff857c96670f842ee8a1a8cfb0f5c27a41c387a616ac0f8848480cb118c0bb80470cf9015e03280570385009e0bb8027057d2c9e5348170964303dc15f4b1f8072287a01ac05f006a0bc258bc5ed134a0772589ca2713e6201c3d84b098d8a1ac64d28524814f0bcc05386b0923b24741014a4f8bda269446a417b84061f4c026817a84af287c1e78a4e847b095c11e4af3943a1b1c35b841895df121c4d28596897312e45124aeb8b7615f42bb8261066e0ba2437c86f10ee28ca573c3b1139610b2563c0a505090d261a4863f04e22b062758d8a85b30b6450d4abf949a2bda40ec6c510392ae645683c088f3271c51243ad89be0eb200dca1f07ae006400d847885db081c02ec05d05d92ab60be80e902ed2a9e0328206954b148431f4aa3934a201c3444aa1943a1e142b94a9d943204441fe889c950703dc2c942a99442102415e82a715060aa254bc77503f615d2549c10d14310f3610183cd12231f4c48843d9943204341ec42ed944601941768128951b181450c8c3118722852175cc770f9e324c36d4045808a015c175497994361db44bc4a618a0a226c2bc412980ca017417540e78252039a18cc413115a0c62528c269143d2936198860518722c3463c834f05b2286a38cce1b0e3127ee1948098930f1b0c12f495f8e3e262a3eec4050fb9062664281888a5318040498344831728944568528830f310c6228a190316061a4aec38f09e923ee51389c713f522760c0804708c5213647586d514091ebe16289c48ebb226444e43f587ae0fd225cc41306821a2a071c27d01c508062a883a281c7038c5138a1b040223ec4c3446992c6259c38f40e381c60d741fe8127078e0f3c50f43c981ee0f221d9c21b14a10ec61d98a2481c7286c3ae80e30a0a12e21d1c78508d1))) (q (ReplayFast.packedGroup 6 0x29ca266c6d313110d1e1a38a4c8987004448844bb868e2afa256c0d90ea911b62dc8a1a88d3201c30a444d913a286221bcaad1431034e00780d2883f09ac25643ff87ae23221f9c7850c2d0f0e3fa882a83530dbc0d487d4877f289c20f842c877b289c2918ad5077908f6133823c84ff09fc355436d86da17fa18fc7f709f509963fb864e84bf09946da4257834a1e5a00ec93f144d006600e8019030d08ae50c810d0f3907de2d98782826704cc50d415d943e00dc0ae41338266289c44587e30fc2273c23c890a8323091433b866e8267221c187888b143e288409983c3143a0c7c4b0821311d60644140824504b207120c8ca230a0a286a099ca21143e1f843f18887061e220c44583070502155412b8961042623ac1d886fb0ab6096457882b7052e0ad414c81c5143a069412f8191026623e447b856103ee07e44b38a191526118c0bf83bf143e11442258a3104560f9c38f8a5b0af50efe1df842c84bf222c443825712c2084c4758a2111060c3c50f83b1050209640e28a1d0ab60c1c5788299056a0a5c512888f1116069412f8451089628640868a19042a06944b0846313760afc0fe80f703de286c43c88e887870fcc1e18a1f042623ac1228a230a0a286a1f9c96109f2286a1e1c1a51442287c187830705022bc415a831f12c2084c475855b052e0a641e1845108962864086821508c626ec0fe83e708ea07bc3688a2287870c3c0d28439090e0c3c21687e10fc6223c4458a25138e0efc4cb431f89f2286a12fc42d0872121c344425784ae145c51242579442287c443830f11160c1c140855504be04cc12b831f143e0f94445825f0786069c3f087e3110604541ff83f314350ffe50e86f31436273c4c38a3714ca0cf43cb84510e3a10fc3f2431f91d6091c36c4257861e222c2aa825f034e1f843f18257063e0fcc50d431f943a0efc1da4257815e155444188871116097c0588281061e287c510813307fe216c21b85af0b6223ac1e181a70ce6095c49188d5143217143318a1d07e6286a12bc0af0aaa220c443888b04be02c4140830f143e288409983ff10b610dc2d885af0ce623ac1e181a704ae283447e80f70a9e2a1c50d82510a2a261c05b8a1d028618c450c4257878604cc0d3831f04ae286218fc31f145e241c484874d090a15e44ec85a8886f069c2bc85a90eea1d044eb43ff87621b621e1c1a7090e25fc19e43b184a209145118473136a286a1c0c3811b7e37042758d8b0be50c7e46a8ab711f9070e1e18a2280df01bc50b415b943628d457784f08267069c1d889850859039e073888b0266286c28a80c312c1039e44588830266039c0ad830f0aaa28740e1831f144e165c243844314360e640528b2311660ec4229876d090a179c247819f033223f218fc1330fc61f8415241c3943a222c44181330fc61f84073888703860a9650d85ed139e1db44de41c392b20c3c2aa8a270b2e121c05281a5116610b42d785b1076219cc41488d50ef226520adc92301ce04cc443830f1106222c2aa815b144e070c0ad80e7143e04cc187888311160c1c1408555063e039c50f8133110e0c3c44582a511d6084c50d851512c10c7e50e8a270b2e2cb412884431446286c052868711e60f920e1c1c30b2e121c05288b30b5e16c433988dd11a9070e50e80a5015e22cc2d88a1b12f214543b6848712c210dc35c88cb03860ec434a42a589420b5c0e2ca2513a60a920adc7e10fc6056c4e78a1a82b704cc05288830aaa22cc2d985b5111e222c4b38963144a1a2426e8a1a81cf056c05288830266155445985b10b5e02c405980e7111e222c0e289c7144907160e289a514350a9e4368380838b11fc32c847d12b21ea42c38a2e82bb0ae433d415b816202cc073888f1116056c32c81c5138e28920adc923014a220c0998555116616cc2d885b50b5e039c4478887111619cc4b3896302ba0c7c3d48829081e178c2f4899712c212140ad8790838b1f843f18509139e286a0c6c2230a4105764ce8a1081cf28843f08133110e0c3c441888b06160c1c1408555144e11a405280b3016222cc32f865908fa16bc2da85b10b66256422681a702ba086c073896712c606342c683fe831b16c42d78673031a121c46e88d4831b16140d385af0b6219cc51384330762063451381a708660ec42c2825100be1e4450c85b31442287c24287bb04461efc1c784c3055e16f416b870b11f106364ee81cd0909039e45985b10b5e19cc5138a1f145e039c2c381ef11aa124c4698775090e09442ba843300be12ec1d8828d11fe0e3c0e287d882bb289c05880b30cb2256432f80a5015e220c0998555116616c42d7867308fa288450f87e10fc6223c443830f11160c2c1838281034e05740d38a27016202cc32c89590cbe02940578555116616c42d7867308fa0c3c185815b0b4601440c680b108120a9c50c80850fa6102c10a8a1d07e6286a0c6ca2f05c61334236858711aa124c46984870f7610cc0e283b111fd05761a18961129a084c0c681911432102447588d50926234c0418085090e017c15782a708660e3c02883b1044623e40e2815c889b256445987e10b8611342f189610a922892226c93912b216c42d7867311a6175c2ed844d090a23b43bc45d792c2152451245c3945e0d0c2a48a248b1b26a44d78a328b0f192c326857488d3223c31a8a270266) (q (ReplayFast.packedGroup 6 0x66607b806d11d21a4a045c0b1016627c4513865f13da279c3a580af014a0a643af81e503c6077c2a981d9124228344ac8a1f0116254c490846f0e3e28b44d589bf0f1a1f1c0cc848481170d9451182c5064a0c6c20985a905ce096c176848d01aa01e60c8876701160984174841d037206f403c8aa685db288c16281e503c6077c0ec8245049623ac034806d00de00a40aa81c1083a01f41764365943e02940f2855303b22a542dd808312e20faa1b1c0b1016627c4513865f13da279c3a58299008607940ef8b070812258c5108a1f06c602c405989f1144e197c4f689e70e9602bc14c804303c6077c2a9825b1556146c28b8365144228644f88a270ea602943af81e503be154c028858308160afc1db835b06120cfc19d806d11d60004041820501b616ec5758a0314450d962d3846f0e3e26ac4df88d50bd629d4470887101ee0d921b1c3630b5e16c4237871f135626fc46a88d70bd609441048a7711c2288c07b832516860afc14e8af086cb15bc39e81c086c702bc0f281df0aa616a42d6841300a2102a1adc8e916410a6650f82691441090e3268a26810f10244bd40459062364a01fc65f007e17da021c045010e289c1b1836511d5008e5118a1f049e2a440118043007700ec17441f990de36da043c0b1144a01140598659010d024650d89df07e63212043c9f1010e1b1450d4087877a269450d407b810e00941014065948e13a441c4045943e01141348a20808b024451181e314ca01145104039943e0cd401c865a808b286c0488a23143e0c94052824f14321d7c362804513e207940f1855307ca0644130807b00ca28920f8c3cf07fa0f1a032ca8900ca29ac273407b8166288c1c9847911d6270c251407580f601d40bb40d5851e0cdc06a41918b7a270206aca1f051600f426f8576808b286c50c847913e2024451186c51386011450681e503be287c12780d5064a0a3c15981f10cde017c0c8829903f103562a981e303ca16c42d7804508f21d7c50c80d511d627c45448a6b01ee287441d89250ced07e632e83b683e327444e240d5943211e44f8809114461b140f18a1f03e223ac06a85c083e325b416589c4825328640c081f080cb29ac3384045879202cc2da85b313e2024451181e503c6077c2a98a250a9223ac1c9824906b200bc12c89c714320f4427b894d0812259c0328a1b0d8a1d7c1d189f909ba270c2c2858f0252011402f856703820cdc07b835b11f207e438f406594321974121806509cf03dc27345499512271c07b84e714d62862273ca1d0da609721e4c1e503c61d24323874d0c8a286450d8a25041a081400088eb14d60f2454444cd89f21522250c3cf15620f1a048c09114360f0c512424382ee1974121802e82d716bc4338b4a8123286c368816b01661d5451284cd075e23ac0008265014a1d7c20787770aa608145108a1f07ca128412383ad052a0c6c4c7809109660f6a266c407143105ae50e8a2513a6029450d875f0a0a1d5450e8a25099a121c42b85c50a36099420786b7016607940f1855303b2097407b816b151223ac1d78001040a287c1f284a10e1e0b5c41689b7066e2a12266ca1d03c6139c50e86b70ebe02cc0f281e304ca097407b8a8911d60ebc00084cd067914a608185ba89cf165c4e585988833035c06580d9144a274c1f44237943a146c35b878508322bcc39488a912bd02b65cb83310c0a026c11b8c7d175613cc63c84e513be0ce43ed800b0c220d44277861b084e188c6a68d591ade15746d68dc312260e1441a8e3b0c76139c7278e570a52107c2698c2f1c9638dc71188b51b7e36a46c98831015a3502207c55313ea1fc420740ad89e631b42e98331046e174450d8a7b015a1bb441c8005030d1dde2828a1a8eab289c50d83c314491c3e259803d029d103e44d88ad0266225213bc963081d02562fe86b28123287c51381e3067a110c5118a1b0ebe263c2a9882d087e121c51b809503ca076401e814f02a217143878a1d08a209dc04889bb14311c2e209888113151bfe50c841e84771f8c11d46fb986228645cb87ad14f906660ca819909391bae128824f0ce62342355c6ed0d551b6e125828c84ef14141d6411f823e09dc37b46d98b2e271c51b46ab89da20e450e8003148e081a304c7f50c12288a289caa1155215ca261c69d0756144c10440a1944e165c4e98599034a2872018c0a10062130a0bbca1902ee292c0bc46a9944a146c4e98ab88d2b1f844a7467d835e06b435483af006202941678a21079a286233dc51b115a1e142a885a88cef1b4c452466b84d225921e2c7e10fc60f12328c31708260d820acc5210006097a075c15901d6081a327c59713960efa326c9a50779175e51382f30bad192e50d84ff0f9518be1b983ae8c2f29c4204844c8c2b17b44ac81dc8bff121c4d186ef0bd30b1451145e78f3e081a2f1c269144117864e3801d158a14222edc8b50cd637022ecca1901ee17f456882be8baf289c37584328b870b144fd45bd8afa16e601e8a1e8913289c1f084888b2f2754512458d9322094414340c781ae031c06685d883d31dd43af81e88b0f06ec44442e585ca310c04d87df183a29bc62245759442287c15d87ea85c3288450f82bb0fd9099e50f803d05c10646133819080cb019450c45238fba286a28ac269102d048e0918a18815b0d1c05644fb8fe2) (ReplayFast.packedGroup 6 0x19240b68a2302fa197401a841d072e015c3b3407d840a023c4cf407991f619ec5308a1d00f21d2432286470c6a21e411f85a70b52212c000882100a2096c50f88eb04a21434037806915e2107403e407993ea1d7c2a980a514c2288c185830f060e077c510807911061f8c59b8a1f010215dc109803d04c223ac04181c315e202dc20e843d08820ad41dc8199045a0f6203cc0b1016611f405781e503be2a044a48947141a102403c840b04b601442d2408f8ad208ea045c05d11f627d426688ad061e0c1c14c875f03ca154c0ec86450c8e18d443c823f09f6212c44a87c5000220845118565090a23ac1288a1f044617ac0348af1072e01f601a886880bb02cc058805d08fa289c4d289c70e5501760578bab014a2e5c05880b305321d7c02181e503c6077c2a981d901161bec121865f0202067403e8a0d12b2064427c808f00ba1eac11f408f8086022c12181d90aa6077c0f181e5053202945cb80af17561bec05880b30cbe04040ce8a2300fa28344ac83f300f2096c131808b015e0fcc021807d1a7202945cb83310c0a026c5d587ad151a31f437d8c7909ca30c450c89590dca30741a782d906721f6c12181d90aa6077c0f181e5053202c4059865f0202067451182c5143e0c9418d8413001618442ea800912a6255c11b8a0d1b16395c6e5875f1c36102421b8a211a9a135424084ef11e2367c30e8d5904be109c6b786230aba18ac6d68dc312261a8c74289a50842271c4cb880b011e1694028835b057e081403680db11d6020c5754263928e288405782c5143e0c9418d84130b4a01440f281df09aa23c4131821306b623ac041829a84c70b1450c80af03ca078c0ef85a501fa08140cc87c9037605dc2938a030b2e271c2194191814a07942a981d90b7a06440a7808312e101e65118a1f064a0b14052875f03ca078c0ef855303b20bb4147802b00f101f6021808b048607642a981df03c6079414c80a5172e02bc5d586fb016202cc32f8101033a288c1628a1f064a0c6c209807d051a1d24131823e851b0a6404580af0086090c0ec855303be078c0f280a5172e2eac37d80b10166197c080819d00fa288c1628a1f064a0c6c209875f07e625244a68a2108121354478808f0b4a014407e835b08ce08143f484f9097a15f408182e284c7145c2d4408f944228745118a1f064a0b1450c80a505321d7c0f281e303be154c0ec825b04c62874036806f083a112c047426391d6020c042826301d2094c578829d08c5098e50f82bf03720a7420e80a90519094e511815f04c6280c01a40a9807a2baa047c90f07b101f651182c5143e0c9418d8413014a2e5c19886050136002c0578bab151a31f430886fb18f2139469c85d51b1602c4059865f1432395c6e580431c3607940f181df0aa6076400088eb00da01741f98091129a28846a683390812367c0bb84ef0c3a1f6c01382bf084e35640288d6f0b56157412d8dad11ca01bc314807d084a18ac12f8e85168d0176036806914460b1450f83250636104c50c87490c6a16a42d3886904b6146c028817f11ca01bc50e82bf01521074228890f00ba023c32e81d584962bc20cec0af0086002405282990ebe154c132851f0b76228c4508197033a10543be89f907461ed411f419d936a099424988d70bca1ed452b823f01da25220cbca0d06c9040600485af0b6216cc2da81970ce626d41e4895712a61f3426c89bf0ade1ca439a848502da0e744708575020213143f74197944616d42d985b10b5e1d7c3398009032e28343e68a1f045226ac4df8325077a1ebc23a81bd090a1f1c47088ff144203dc20484d511e20f620cbc0090b6216bc3398c311432395c3d6819d136223540cb8a0e833b16c42d78673144630c450c8e5703aa16c42d7867314461eb43e38197090e26944d58a270e3e0b144b1819d08650756242852d0bd6210c46a88d3144e121c4d58251058a1c7c219896309ee165c5838a2d0e92191c47f81b3040a145c3488a2110920a6c49585d8837b26ac2f58735093900264e6878912ce00220cec59711fd065e06c85210ce638bc6c58a230d3e0cc4302809b151a31f463c84e5001618446e58e1b077a295446a8615058a287c69c82510b8a307419285d510d21b941a78af102fa0b6401a833908421f6c7428c6d0a46182a045c0b10166010c0f281e303b227c44f389ed144e197c0458363126a067423783c914460b140cb87c711fe165c4df896b0e3e295446a8615143e07542e283cf044d065e23783c9145a16d42d884850bd6065c46a88d3135606cc38f822705c21eec26787ee833b022c1b18935016202cc4f88a270cbe27b44f3874b0ea602bc052875f0086154c0ce82650a3e16ec45080ed074606cc40a8823040a23a412988e311ce116a0cec08b06c624d405880b313e2289c32f874b0ea602bc14c81e503c6077c2a98a23058a06741928a1e833b0c6c0ce841301061a2c2d482e70b4e23ac12d8517143a014407e821300da01bc10281c10b2e107450f87c900ba092c47f8673000606f20ceca23058a02c4059865f015e029414c875f03c6077c2a9831b08261a2c2d482e70b4e096c28b8a1d01fa06640dc81c1083a0ba45758261020619cc11c819d0f8e1cda1e7c50710d10f264da8a77141e124a1d1c9b514ee141446b868f082a29d408186730e6205aa0dec50d040d))))) (q (q (q (ReplayFast.packedGroup 6 0x324014804303ca078c0ef80b3143e09a409589f11442287c134802b0052078c0ef8a1b0d8a193450c840301ea01a440384d7101e288c377897509aa10f422080908257289c1da806308a60b1418180f3035219cc21a8a230b8a20bc2438a8704a22bc42368445071d024619f83d880d31b144d2868880c7194c513402b805627c44e380630c8a191c1f0881d1435018e51080a502be00ac4f88a190052018c0158069190a1b4c0ff406982be28644ac86e5183a35345108a1f09de30c4172800b014a2e5c1988a8d18fa184469c80af17561bec63c84e50baa187401589f101220ce43ed8d591ade16fc3d689c71cae088c0f281df00f23504418856d0256010c0af8a1912b21b9460e80af0f5a2eac0528b97186224247178e570d961b9c11180291c3607940ef81331246372c1128a2d0c5203dc31580690c66097c6e18913106a38ec72785f9088e0d1457f85f51c9638dc71188b51b7e1da44868c6d0b9104ae4a384090252097c312812b100e207450d412b8dca02bc5d580a5172e38bc36580430dce386c6e582250c56370c3198913106a38ec72785f9088e0d1457f85f51c9638dc71188b51b7e1da44868c6d0b91018e4a48133019a0324014804303ca078c03186630b8a210c50d4063943e09a405989c70086242401488eb00b2288c4d1812b09261a3c1d7819504a2096447c4059943e09a41928393048a19bc4ba829515e100ae5108a1f04d2010c50d80af02d63a145138a1f14322884111802903c6077c2a981d9014a367c0b683bf064a0b142258451102211d4577849904a200ac1478207056a1e844dd81c7046216dc02c8063152a0bba0b6c75f0bd61eb469c8a1f1c5e288437380d90192386c5118d8909d6207c20789b50a0a30746e586fd190a02b20b5ca0d008624240b58a0d008624240b68a2703c600a424382c5067905b646a85eb143505ae51184930bd6286a0afca210052287c37f4155848200ba0a8c05101ee20ca014c029143504065d586fa81bf1e1417340dd8b6203243a387410a5229d2047c50102d5022e2098269063501b61348a1e80d328840bb818080c3001432e88e101ee05da01fc2b30db500f65068b1f050d00d62da88a90b5100a650c8035007a28d400086c5144e00a41b788ea805300d43a78061015e2eac07086050136002c01f80430e9a00f451a8d39143e00043728e570d6e321436281e503be0764014803f00a2018401a86c30d821d343a789610116251a014c0a511d62e5c034806d0f5a012c5868c7d0c221f3c2ea8a211a9a13bc30e806f129a28344ac8155005230741c4817d04be277c19c87db1ab2023c6a080791861023e51084ef1ade372c7428831020101be0288409057d013e4a38409057d00fe03080350e9e1d3436086c3007e25844a48a0d128e2a0401e8a35143e000435b8a1d0d8a289c3a381e503be154c0ec88ad015e0c1c475868d0b4601a427d85b30b6a096c434896714461f3403782ed030605fc51084750452114446d403f8086018401a874d0e9e00f451a8d3900021b9472b86b7190a28743628e85144e1d1c70d81e503c6077c2a980b3014a02bc475803f172e2eac346806d1c5e1eb42d785b10b6616d419880090f9219cc302809b0096002c5868c7d0c221f3c2ea804f081210dc01386fb04be277c19c87db011e30c42358dcb12b2248c60e887d00f2362c6cf8470811f25240d9808591ae2ad4469404f8326253201ec6e500c2395c01a86b70d8a289c36186c10e9a1d1c3a781e303be154c105803f033200d403087470e9e010c2a9896712c600f42f68959150203f4057868d0b5e16c4339819111a900f603081df03c600d435b86c5144e082c01f8a1d03ca102421b8a210252097c61882e50dca395c3a687470e9e010c2a981d9183a1f7c61c8b0d18fa1f3c01e81df006a1adc3628a27041601845108a1d03ca102421b896312ce1d043a687470e9e154c02880fd057e0edc4a480f700da06144ab8a1f01621b5c47583af0816020c0428301067e12e419d84c115e2094c33982bb032e05b4047871e807b063c098823b141a287c01e83eb02a201a40c1817f0116013c0af88ad0b46096c0dc84510896037406f837906ea1aec0418a5a8333251c4a6896101fa25644ab8c1d014a02bc3ef8b9717561a3404d87ad0b5e16c42d985b50466002402582db0f9a14fc4d589bf18fa23fc3e787c704121cd4618856f031e21dc6da4191936226ac38f418f85ca002c60e87df18722c3463e86111a9a288474280431b9602940578b9707122eac04887ad0672287c69c807906a21f6c2778d410c3a20c44fe81019b3e1c62047c5eb0e6a14ca045c40903ca077c188830b081501166a0804480c300d43628a2706e60dc44754053943205dc32e805300c20702040c7c7031d01f604388fe80f331b4291405d8c8a177202bc1b9037e015432e403580ba0a643af81e503be154c0ec80a5015e0c1c18788ad099a01e42da85b300ba02c4059875f11f611f44fa800901161ffc2c28035111625243e689bf037a12143e38871148500d63af805d060e23ec05880b308fa27d4004808b006a16d42d988050fc225243e287cd037a121201aca210ffe16241f98a1d143216c42d784cd115a0c2c187829903ca078c0ef855300fa02f4109852d0bca0664475848502ee020c0428005055e) (q (ReplayFast.packedGroup 6 0x8141ad86f907722a642ad404f842603bc1028833009e06ec1e040ad8ebe02bc2d880cb014a28640378a1d005607940ef85530e8e1d3436186c114ea28840288103098215dc1028337000223ac07781771066013c4dd833b166d028605086c5143502864f880ad13e2031c0508a1b00ea201c2d880a5016600a42a9875f0aee12bc1f0821311d6016451040c793c21a22056c243143502865108a1900ea00a40378a1d13e202844038337138e1ebc05981e503be294426a88f1015a280c0bb80ef00b223aa056c80714a223c403a84d5016628640378a1d005207940f181df03b210e42258a1f121e26ec0bb80ef00b223aa022cd4d11ea356430c879b084e15746d686290c5618cc6e18913106a38ec72785f9088e0d1457f85f51c9638dc71188b51b7e01146d440a1938e207450d408b8196037407285b1077e165c50d86d10ebe147c13285bb104a2064257845508b501d650c8a231b1201d4045802b0196129c275804308d638bc0378c850052386c2a9889b1b96287c69c80a5015e2e5c5d580dd066216c4302809b00162a3463e86110f9e1754050875f143502862dd8ad70206047460e83890d1a31144ef874b0672276c61887db1d0a01e46cf861f1cae107c510408b8116288c2828a1a811701d4044c0cb0056154c05280af11861cfc2d8890114e901d60578a2300560eac0218a1900de321450e802903ca078c0ef855303b202cc052840f1b9601d451180d70112121c37a89a30ff202841f4408994461edc48387ad09d636242358e2f1c36218c41487f51a72287c60e8e851b3e02b451040758412121411085110a02023c50f80c703621d1c39f87890f7a19e42de80a31142228c20a808b061a0ebc33180ef0b8a2884249807502ee2834044408b8dea036440a82fb01162882063ca1f144614042428a21097209a406380df14461fe42af87b5022e27c44ed81610e8204ca08bca23144e0ebc109882f0266295c50d40df86360cdc28f8a1a81b32a1c41488d7141a0532063c9b5143501f650683d7145d01be03e8a230056010c2a980a5015e0c7c3c2851b00de03644e980df090a262c45880c7136a286a063c0c7022e1b445114117806a08143e487b508c20eac43281030b761d6c08b814e818f146c242898b11621e1401a80fb098204cc07e82090e8a1d6c3b280c70e5a28cc4b1895312a1053e3e688d681bf106451140d98f0a288c53a8863136a286a037c16d015e078c014807d14461fe43fa842d144e2b9c0b180430dea1fcc3c280a5063e00ac0f281df0aa6076411f8a2100de288403e8a230ff200a40f187f5144e2b9c057878502da00ac0f281df0aa6135c12e80f701be154c0ef81e5015e01f45118acf0052078c3fc87f5144e2b9c510816d09ae09740a788b101ee1fc40af80d912321e1428d80350d1a25f40c187cd02a1057e51180430f6e104c51081e30dea02c40f28a870a9e1b5c51c8a1a829f03dc14f80d881bf29d402880cc80df053c02888330fe61e1418f806f01be161c424858b0e86057c38d414f8fe629d404088e10f6e29dc48388470c06283447f8a87040a053c491862c82c703dc0db825c819b033450c415193ce1d940e440d9962227fa03eca21015e05440f281df0aa601f4456829f00a20364475800102c501f603e816d03c600a4327878502a207940ef85530f5e287c422897511d60ab402880d880fb154c3c2851b006a05b40f180290c9e01f42c089f513e227b451382c514360cf43948723090e1f3450f816d00fa078c014864f04ba03dc0a8802b00860794165818f11d62acc0ee416382da1e140c88a1a82a3078c014864f02da01f40a888ad0f0a097407b81e503be154c057829f00de14c20a8c16700fa078c014864f02da07940ef8553015e097407b81510f8e22fc037829f1442104c0cc89f10f5e06720a8c16d00fa02bc0f180290c9e097407b87850a36160417b80a502ce00ac0f281df0aa6121453a8a2113160544037819510921f240de80fd01b613043a1820902c615f20dec20510be286a0cec975143d06665138b43143d059e03e81e30052193c0b6802b0aa6241c05787850a3609742c088df02ce0294510848514ea00d4173870b116201b408b864b0412040c2bb833706360b143d789f1144d059e28d878502cd01f603e81e30052193c4f881990c8a191c1f0881d1435066603e89f107e6286a0cbc51b115a07320c9c8ad038901f60f1802900d2064c1df864f03ca077c0cb87c7120e06dc03e419783c600a4327816d0056154c3c2851b032e22b435988050322286a0cbc1e3005201a40c98a2702da079405980b1058a286c3af8aef1442193c4708707093a28642e2866300b2080a0cac06f11fd064e0f18029077e06dc327802b03ca077c2a981950e261c440c980af13ea22b4510829f0d6605440378809100a286c11f8892832b287c0f180291442289c327816d0056154c05787850a361c840b3818e8327289c01580af1442063c50f419190ba08fc3ff41678cf622b40b38368831f2d0c242870a8307245448c81d30e3e22c44db416d8d6e286a0b5c5690ac611ea0afc5bb01b61a32099c48514ea036c2dd412b8bfa242447c402b8056287428d89d30bfa2a8450d40d9943203c4066c403057d00f653c803c81231e143784069944e114c1df402b8056288411180d9019a) (ReplayFast.packedGroup 6 0x144429e4225944626d42af41738fae1d8c0b94223838e1f3a110c0cb1605083e50d8505136a25e20c1cb050305038630780e0822f070c0e386110f9e045a025c065009507e66b8855c83e335c42b641e59ae216fa06bc8f501ad078e47a8d5a83bf1f6c06b41dd8fb6356a0eccca50671074e6528af6839b0b9463d41c985ca31f2005c2e50015026e04d8c7a838f026c63e41c38136002a0e0c4f30ba506fe2798c78837b0cc42e741bb86621812022c0450409013e0278a1880f30d1c03c415190b605420dcc26b03e106de53f8a1a82b71ff40ad416582ca289a0cbc197144906c64088a1e83470d043854193832628920cfcacd0789042e4038608806309b401840cf8216033a06cc33301b100264f6800882431fcc38240d38242034a0cec84b03250666456884b1129038630880e0822f2c3c16a40e1822e0b52032c0e10c09006637680190d5e0192047c727011d06561f087b083230c5c1568a24831f1dcc36340cf81e2033a03bc40500ed062613e8a4482e30af42048a1902e229a4043407790fe0622035c52d0409019e0358077058e068c033418d88ae08b2015c6b70eb200aa0c1c6e5143105fe2aa854503cd004e009800d07260b720b6cb351a9a177a0b3c4010459053e0a781030b5501c602f807105d1058e101803307990586481822682bf271c584415b93de1e2a0abc273078d054636a8a130405053e39c857a829b289c3fa842e827312e40518316826f2c9c15f413387561162097cd4d1442035c30e8ae50fb504761f38480822f0bac58741119402124a010ca19021a0082080cadf144d03ae19b869881d3008450c40e58f9215c206fc18d04bd03760fc8db481b307f41f3847481af18646a68d5881970cc42e540c781ea033205ac75f0a0a26d425640ad858a1032050c7f110d5023661c8b0c8117289c1628432811306943184075938e1fd44cb406f890a104202ac20f043228c2029c5eb033e1cd439787cd11a901163e187b30ae100f61408480805f0014512402b8ef61d5a014c5050afd009e48b87cc804303a40be8176803f2c7c506803d143d001651081e3005200bc0378a1d000a289c1da8a1903be07942018a1d009e09541d4808d061a0c24158400580de2874017802903c627c4002874d0c8a191c1f089c70089001651089f114a200bc50c840300de287407a81e503c6077c01380050056104c51084030042007c2f38a1e8057014c3628a1a800b077c0f2806f143a286401780f51442033402889f1015e00ac0f180550e8e014c00284850b4a096c2fb82431435015650d86c513f1014e201804f0486286a027ca1d01ea009c09785f700aa03aa022c5090bfe265a021ca1d01ea17dc0dc85970a1100be50d808900ea00bc16282c900c100be044802b005e14840528b97066202bc3d68bab151a01d40218a1900de321450e802915de014c4e38a5f0d8a20741068d8b02022a8c121880b016a30c411f89df009e0cc4302809b00162a3463e86110f9e0ce41a88dcb08d638bc70d8615183a287c69c86e500f20112027ca210aa602940158209015e121450f875f09fe15f428886c5154608344e3881d00de287401481e503be29445a1841307f2014406d83e1009e0d6c47582a10cdd014e0378a1d00522bbc01780af00ea286401581e503c6077c2a98a27077e0cf42cb844b08a21104045874700a608243458a21082622b4564408b8ebe00bc05280b100ea28640378a1d005600a40f281e303be154c0ec80530412121411086750d0a13fc19b85c50bda16f450f866302ae23ac3dc89bb0cba09141608af080c3178451340459b3e0112029c005120e1f1c47088ff144203dc50f840900c2014c19283d905ea0cec15a8352811300bc0598075008628640378a1d005600a40f281e30e9e27d43a289f1144e0efc162859714362bbc04485c50cc623ac02c8a2081131a1410486730f8e1e340ee402f815e029403a8a1900de2874015802903ca078c0ef8553019616c40508a27077e0b14225845114360cf43af8441005e1d3c4fa87530e9629d45108051020613042be857709f20cdc04482c5000209e4102831b06b61be4574408991d603bc0bb89bb00da1352017c0af00ea078c01480a11436289c162806f143a0efc2258451067a11043af85b10196029450c802b03ca077c2a98a21005e1d2453a81030afa15dc27c8337047e0004475866301de05dc0bf8139026e01b43d18a1e805f288401788eb042601d40f180290142286c3af8a27058a0cf40378a1d077e112c2288441015a28640f286630b8a0e5c27c8553018e077c0778177011212bc4dd823b143e0cec5a14089840a1f2408889bb027204dc19d8b37011215c412880b68113288419d8b43143d00be06380af00ea078c01480a11436289c162806f143a0efc2258451067a11040568553014a022c2d880b3143207940ef801704f200bc05785b10aa6145c26684f90b56035c044402f805e12bc11d8058805f09e4000844114361d7c162820511d2179437c80d901ee056c0178a4b02ee098432e83d902220bd417740d98ebe0d6c37c83b90ab60a5c06a40d7882628fa063c07503c600a40508a1b144e0b140378a1d077e112c228833d088202b44fc875f0b2e16c405280b1143207940ef855300a2040c2cd859f098215f42bb84f9066e013c47586d70002))) (q (ReplayFast.packedGroup 6 0x31e50e80c7009e01340d542798aae02e2133c551053d07560d680ce8273287c19281d4821f043c513411f98620f7c13c85f08093012408f400380061baa00cc1bb187228542e681390031090e4da8a770ce60caa118c7b7092108961c3837d086900f62268409077200f44a341d9890e0bc20e4c2790be1057e0af8a26816b289c36280b482cb289c4e4816481c7038c2ce80be836f2c0c3d685cc834727d43b089570eb905864b1895302c102e643c80b8833b112c21c416393ea13ea09bca27138e1a92087c3ef146d041602880f702e903ee0b68d9281c728744e98594816b27c4121402f81c6288c0178a2707862892017c02f01c6288c1328a248117321414d402f81f6038c0458a1f005228845128a23016a26d42828269021e1ed43f98225052e0eac08281a3005e0c5a087ca2513a6288c05a805d0ebe08143eb802f021e0b4c20c813707ed043e0878a2481f714dc07d8a2482731b94582410386ba128207dca1d144203ec16882cf05a604e450e8a21059e0b4450f8005020504e60718a23136a218c3af80290a0a022c50f8051000a04dc09c82c10cfd04e63e98215136a0824193849904a2058c310851c826f09a409c4103880e058a032c065044604dc37240fb943e288413480e314461d7c0148a1d034a141404580fb033a1a2c4da8a1f144209a4282875f14c600141608abd105a043c06d81030db20c9a0cec4130b160c6c2708a3c821f09a4282875f14c60014160869909b62af405184130af220b42c180db136e1f1c3e4806b041103ee50f8a2104d2022c18940e38a6e00a43af810f144e1b144f8875701f6038c51241138e9a1d3c4a3410f943e022c5108269005e0312045c08b021e2174512410f8052022c08786b70ffe03ec11f8a250f920672045c08b143a072451381d90052043c04581c9144e289408986c30999044e07d8a25143e2884089832504d201441028961000203941288af105660ae41348a1d042a069401780d9004206dc37b820703ea019c11d805683b3288c28280fb0a8a1d7c31a81030cfe1462081c10305a9022e3af85450392289c0ec80db143a08c450f81c9143a288404542319446141428c867e81170c9451382c504d201440d2810d01b2085401781f3063a07d419f833b10f610f4225808a83b328744fa8a25039228840148545005e014450f82690ebe1d5c36086c3146a043410a8a27034a07cc11888ad07f6212c4b0899f01ca0cdc12883d703b108c650f896110fa03944a38949144609442048a0d064a118c0ecc13b050d07260bc8a2480ff01fc51141b7842a00140f941798d8a27cc5514137960a0762087c6c10c8a1ffa00ccc8d003100a63a3802880af2874101810f01de015c0bc40e38c8a1222054c29303e100a60148a25144e27c4121407f943e0c9412782670576266c42a8af080531e146cf8d4d1862002c16d8065187208c40e486111a72088c2ea8a1f144213bc30e80a91b12109c5128a2309d6188c50e80291b9601fc72b821b00a21b9409b83c31d0a06dc60e86bf160a076451d86a11b5a370c48983850d46101c08680e304d20ebc00286f683b3321464682d903b1038e29b80e2836f288c3af81b68153287c510802904d203140028a2480730b1450f8325049e110c01c80a90cb509b64d2846880531e14014417191f203dc0b84267849e110c02f402980520b14028821b144a287401489f5021a28845518a1f034a001406c81f303ea0c94134831d067e0cec16e887a805327d40148a2284731e9c0fc40199456006412a409f9a8209b2014ca250a8a1fc444d80290b361334215809f09f5038e00280e2833714b437140e384d203ac53185890a3d01fe3a5807e813f14b41d5407f824e287c512809f1446038c50f8a2500a2151451083fd076601fc07d86450dfe251449e8367145a1e243be8683033101fe04f8a23143e0c94162805114420ff4135821b07f61514512875f000a0c7419f833b0f0a138c50e81f3154601fc1eb80d9140604ec27a823b0115038e13980050189027e50f8051033609cc510841f01c60dc41b98aaf0b12027c13341d183a226ea0cdca1f144a086c028854511362884014841f06e21fc44da85050ebe001408f823909e2066c38b8a8b07561edc41e429b960a0a6a170c2f9030d0b76225843d08650b0608282c085b716845d5413781ea100c09b412d84fa04b204fc09f0cd9099e3af85bb01b6040c13384bf097a0b8a136c1e304d90b666368b0280530414081802885ab0b8c4d98266858f1e1422242c1820615f215dca23049e110c17842b587420e9c09b417384d22882060c02f195d02f605e80c102e50ac664d86df14350abe16283250db907e6350879903f10a6e64682548533113c2248a308303093c148405b8c8a2522023c181008e016a0eecd4103b900a63af802883730d740dc41d1943a112c0e84297866e0c94239428f9a8613420f3c21b0f0a079a01fc03f143d0a364f589671319055e1eb815684f3287c2778a2084db07e46a68d5484c71f8c316426184fa0ff41e54101834e06940808a1a849b093457841bd837a14fc61880ca84bb02bc10e81e6826f04dc50c425598da286c51581d309da321458142538b2e114c47f4241921219cc1d58503044908ee22584510f4108de5d587ad0b9908c658686e484532c0c3724227944a) (q (ReplayFast.packedGroup 6 0x20c27241f1960a13920b6c16d03e10cbe0b68d9485270a4c6ca40c7818e2862184c309144d01961978a2680b3092c03240178022005c02c433993ca0ce217ec2fd143502464e9809085d30ba45134229845228620d0c1a1161502fe4ad80be8307092c61885cd0306286422e86e485db07a41764339913e255c29543358fe2290207fca23136a03fa055c36701550cce51189b50ff61c220b5ca23075626d4431816b09850c863ba82ed9136286c282885714c2230c1ea42e39a722bea016c02d075e0c4a0abc11b02ad0b566cf82d485bf1af439282de84df09bc13a884c84ab09a419082e2827314ec50f821505de1c040f681a702721b5211ac14902960a1a09cc23505d90466177884c822309a409c400f8c62123c0a4814b0222219c196400d84d2004c1928255001e04640598033001a10a414e814c802702c40094331944e1af435841559432100c401815509550cb62c6855e836f321450e81cb036e294a09ccb1d0272072a13dc24504f50cae10a8269064a0434177865b0daa05240f74329901e201c1c842dd89661a1a125c2dd143102ae13583f4809302ac02440d5943e2c740e581cf049616c406a43239432012a037c4b700dd0c5e0d384b48603287464184ed0bdd0bf64da8732844328646188220821717cc180810a80ef28643728c310f5a2eac60e8caf172e31b403b41c1972e2eac3d681c0858f30c450c82fc84431b94110417182e222fa0caca2713e20fcc3228647032909ee161827a8217388c0858e3704820d14163809284ab0d640a8404b80962c1465782550dca0c5a18cc8b715820c02048c6b70e4a17f4048431194461364188431798da1172188c9ad0ab1015602a8b191461067621e819c861b14ec29b86ac861708fc1f940cf86b2033c47543098cbe01a2043c0ef010d0c0630385da83d707ac13641c983921e0217ec23704510bee29b876315ad0be650e80f5042a114c22242f5816623ac1d7823c85e323ac184823c84fb09f421442ef821a09a402680b30ded0bb60008494808f2b5c1044037806e011a092c25d024a0c4a174c7f500390b9e3d0841a851b0ae414642e584fa02bc1a0842885c70cec18b42db967e1f42157c6070fa10a5e05782ae851b00dc0a64237972e08da13fce25052d042e2358e4e814b02c4059850e805709cc062401f8056007c10a86ce803f288400f8a27143a289405289a5021613220c6c33f031907ee0338206830f36d46db82ff05f221cc0c381fa8493094412785ed134a142a030ca27100e27bc03041fb8d56252a0ebca5d1cae0b6a0aac21b125502fe4f282e2812f1e3c457828c80bf395c2fc401f8056007c0d282151082043200fca25003e287c50e802b012e07ec08689d30a36017c05f88ad0fe200c437181550ee2086c36740bf8cfa2c5202fca1d0bfa02fc0d38512803f287c511805f014a007a0c8ce4f09a5017e51182c50cfe00ac086805f1629055650e85550a9a25a4301857280bf28945108a1d13a6146c5118329005606bc0868a23014a1a6c13f87e70f0e017c32c819080bf00ac0d78a2308860434052869b04fe1f9c3c38659049205542ad82a300be19740ba4031944a2014354401f866a00ac5108031144a07ec0448a1d13a6146c0868097158e22b4191896905fa069c2b98001048a180c2a6801f0ee2289450e89d30a36117c59586730f8e02140eb8a42812b289450e89d3012a15ca163c4d31c960b1c3738aa485c722643b788cc839307242f9408d8dca023216ec6e500950b6e11c8e4f068a17e40e642d981260d1213cce2304f10b561bd8dc106fd0b4e6df8354858f1904726429b92de18da14bc96f1c790a1641a863684f320d471e426d9b5e3712133cdad0c4d070e0e1861084c73a0c31e42419d061802049ce83012508e6742863c839b3a14049400b895207343ef8c39019614fc63b84e5161e28ec3508dad1b86244c41a8e3b191a28ac6a08d550526364c6d48dbf116a388c71b8e5109a62bfc00586110baa077c21386230c5618e4223837707e23aba02bc0571431031e20180c6807b2a7401e41bf8d820d6a072c0e5040906ae1208a2282eb118c0ba400d801a2cba0d1c54304c502b60568a2683131af413640e381060d3a018c00d0061026611c8a20810706f40df406d943a274c071402b944a020c05a806d0312099c44d8545034628943f889f50a0a1d7c35b805d063e09e40d5899f0056026445588a71371099e33f8a1c8313289405a867f143e01b450e80a5144209a40c441ab80ba21744b0406d944a02d4511867f00d9012e0258b0c83230a843334189865a01743c28a25005e19440c887c90a8d01b60528a25016a00bc50e8a21058a0ca4142831900da099a04cc95312c62c1a036c0b5058a0ca403680988303086c1634165884e18920a6c3e50301020e0b28a2104fe053434080830ca9059650f841f144105365128a1d02ca28840c48297029a287c51282d3005e06aa0c4c1651442289450e8297029a287c13f841f06e614520a6ca27139605320b2c297143a28945118a2104fa06243c2802f02ca06ac14d418984fa0ca40c485c316250a5e50e86b7144a27d416a89f5052e288216aca230f7a288450f82d384fe09f420f837112510a6e19482c50d4e0c6c2a982ac852f289456380b482eb05d41db80f7043615ca0d5c8ad04cd) (ReplayFast.packedGroup 6 0x95c058830f060e1dd40fe8a970cea230c2dc802d07ca011c591402d9446226c12189b50059011e332823b052100b6506871d016d003e50c8a23000e226c28289a70ffa20042ac839902b6287410a8101134e043444d8505143e28140bf8631152e1dd42dc8a61118605a410482b7016d001e0078007041e288a007ca19000e288450f800f143a00b45118a2509d636246578b97186202340dd811704462c3c50c8c85000e288450f8269001e289c50e81a5024a2eac3d6801901ae34e404f8165042a372c70d862b1b3e1ad448980d0805b289c0d2821504d2043417783e503da022412b810f016207f40a4823b0cca0a2a007ca1f144209a40038a251446003c06182df138e1fd43b685050832023c02383e90a76125425b87c902860f6a007ca23144a001c5108a1d1432003c1068a19042a271c50f8269021a246c0168137034e125c0f6813f0a7605dc07781190002091c27e826f046900b60868a1f080e05142188119066e14ec00080f2801f28744ac8a230a0a1db418b85ed0fea269c50f8269001e04e41bd40079432287c5108007144e00b45d580770f5a054427681f91b3e09c20fcca23144a13ac6c48c31172e3074065808d0376071c50c86e503e2070c6578b0f06a2287c5108007144e00b43d68bab0646035c277807703c61a840b28dcb1c3611ac3158d39051e2be42b58913050a08e41a281cd06ba09e445b8d9f1b5105465118a2509d636246188b97183a032c04681bb038e286437281f1038632bc5878351143e28840038a27005a1eb45d5832301ae13bc03b81e30d4205941778269021a372c2828a1d042a0694218808904ae14ec058877503fa367c35a8913070a03441f2810f0cca08ec1d640d1944e287c0c680d11c5d001e50f8a1914420bbc13484ef183a32bc0868a23144a372c003876b026e085c50e81a7092e01dc50280b1045a0f940fc8e2f08060544115823d048e04ec54d41f9944613ac6c48c31172e032c04681bb038e286437281f103862c3c1a8876b0116035c0f186a102ca11ac69c828f15f215ac48983850c66098c1a2809306ba07e458d422d944613ac6c48c31172e032c04681bb038e286437281f103862c3c1a8876b0116035c0f186a102ca386c3158d39051e2be42b58913043207e645b890d0c0d001e5108a19143e00b46c48a23144a13ac50c8a21000e367c6188b97183a032c04681bb038e1b940f881c3195e2c3c1a8812f103635343d684ed143e13bc6e58bab00ee0c8c0f18afd03f22be435a8da912260e1445b82710229001e5128a230fea287c50c8a2105de09a42778c31172e3074065808d0376071c37281f1038632bc5878351021a13ac6e585051b1228740458215167206941f1808904ae035c03b853b01621dd40fe81e30d4205946cf86b512260e1416c83e507de196420386650de60bd408c80070ab60eb411d87a1052a08b2016c269021a09740d6802c84e3372c5118a2509d6362450f8a2109de35345cb8c31183a032c50c86e506462bf457c8da9116e02340dd81c703e2070c6578b0f06a204bc40d81e303f21ad44898385021a11ac14d8d39121a17cc31f827f06b60d74717837903aa392c17a8431190631b41384115944613ac6c48e1b08d60a1413c890d06ba17cc1bc863f02290b666cf84eb1c3611ac1428d39051e2be46d488b704f20d741bc8e4b06b218fc48685f2856f28341f28a8e8433386c235821883af2c6c31c846b03ad0a9651389a70eda207c30a8859090a0a9429a8992854b289c28282a484df0cdc16e4217934e24cc2648a1d042e069c09b8a24849b287c44d898f090505760ae8b1d049a072a031cc85183a32bc03142258732299a10cc28504f2075e131835d05b106860a2830703d9063670d846b03ad05161f281a50c62043420381490f8209bc2a54143931e1942023c08f008d01d64d3820d13de01d436484fa822b0d6472540f385ba0812031ca5318da070202ac18d08a60d5c1128a370876068421a82d1059e018c21f838b10b620dc15b805481a328740d2826908a607b405880b30cbe018c1da80f3022a03443ea8303088a07bc1c7814502860a2200aca3b0dd202a413380150c56362c31984eb04310dee3b68ad6860b09a450e81ed016223ac42d80f30faa03440f78445028a050c4ae405f8dc2392c02f401595f20ddc0f5801480bf18e402f830486ab0b0453a435381520a4c0f5891314ba0d740f28da90c5618cc1a9834506aa392c18c86e0867326c419c436986f60b541b4430586aa0d4c182435b86b6017c1a9834506aa11ac72540478eda0b7c023437986a60d541a243779b3e079210fc781121a17ca0b3c21f089e0cfc0b3437580d20dbc42640158c5600520ebc63303ad0056319801486c7078c35086b512260e1457e8af91b5222dc58d863904720d8c1a2414f8b62053a01bca1902b2097c0648129006e086c2db85a886d31e041b2403785fe037c1c7803686cb2c6c31c8239060a0d8e0e6846b06b9086635a80158472244c1a28a5d06ba0732008c011002a2b0a0c6c40104320632046c1bb011a2862138c2711c4a131a02fce5100bd0906727824086bb393c02f435b9c4a38da1acce230c85078e6a181e286ab395c58042399cae08e2131ce5704c50d4e72b85fa84cf224413341e583ca099a1a7c42704cd0d1e0f286248107)))) (q (q (ReplayFast.packedGroup 6 0x1b9403b8007143e0c941628d39144209a426a801311e21eb45d58b970376092c0e38c1d0106070c6578b0f06a2077c11980d9017e28940d282150096051471780f50806197c00c40239c5e287c1f280b702a6037c6a68362803306741ec4003943a28940018061034a286410a81ed143a001c512800300c2069401280a5143a28940018061034a286400c821503d900660018a1f144228940308007052e14ec0208003000e2864512806114420094011803b1c5e34e46578a1d172e32143d68c31175600646a686e90376023408b8223161e077c0ee8a1f09de02a4456853b1c36039c0508d8b06ee2be40f5834b027208dc6cf8da9039231b401f40418006008c4ac876d1442001c50f832504d2221433a804104a22774042890700de19ca020c023000628940308a19143a052201fc1870fa100ee50e81a5042a114c07a871500820c22012c0070046287c1248a25000628840308a1d14320c94134814880472874512800300c2069450c8215000e07b401180a50046000c5128075143e0f945108061143a286410a8007058a09a4010807e8047287c0038a25000601845108297000628943d68a1f000e28640308a21143a022410a81a503da14e43ba8025004638bc6578b97037630740de8223161e34e46a68a3b1c36045c0ef86e509de32145d5823301161ba40548d9f04ce047c03b832f03d636a41a58381027100966a68c6d1432287c5108a2500060184003803b1c5e000c51289ef15461b343648961134a32bc5cb81bb183a06f41118b0f1a7228ec70d811703be28643728a1f144213bc0308a1d042a321400387ad00ea0c9459c82691b162eac11980770d42022c6188021023e0a3c07d860706ee07ac1a58025141a2924547894f129200fc0ac861703961f4402f4025800e32bc5cb81bb037a088c5878d391476287c51084ef0d4207ac50e87ad190a28643728a250006018459c8bab023e181c61882691c36085424080250222017e52e82d500bd00ee50e821508a603d40208a1d042a0bbc09f40258f5a34e45cb848101aa32bc0108b3104be0aba011ca1d034a0854201845301ea0be4165806900820dbc184807b02f600cc0be813d12b90036221800d004a0b3401d8064801b008c334809c800700340038a1f1442000c50e8a1900c60b0c1954063800e288450e8a190006003450f8975064a09a41278215021a0f94578865b02821e9414e83b6801b32bc5cb81bb183a06f41118b0f1a72287c510800304d2001c1928a1d02ba321463686971456077408b81df1b3e03cc51284830382294c147816d03ca0032001ccaf000e2e5c0798a27134a000c4ac8a8f0c2a129c50f83251442120c5d5824b0376088c5878d9f022e34e40ef8a1d14320a946c58a25186208dc0808c850032027c13482490dca2bc463682b9056606dc147800c800732bc5cb81bb183a06f408b8d3904462c3c0ef8a190dca03cc51389a5144a271c0038a1f064a287451084ef04d2120c6cf82330116077408e82c90a4a353437480a904ce00340318c9919362c7408882b10e76000c578411d995e2e5c0dd8c1d037a088c5878d3914321b940038a1f064a120c119808b03ba367c13484ef022e077c0798a25143a13544788d4d0dd202a4133800d00c6044408e8142828b367c69c81dd051e287c2778dcb1c3611ac486835281e7001c50f80f3064a287450c814501e632bc5cb81bb143e001c51082970f5a2eac12581171a72088c58781df064a0b1413480131b3e13bc05f8a1d034a372c5128a19190a386c2358c310032052c50f80071442286450e80f3064a09a4124814882970c247178d4d00290526044814902960a1a079ca1f000e28841348013058a0c9405f8a1d034a0364079846b1c36287c0038a1d143208541628325017e28841348013027e38bc6578b9703760a5c3d68bab0496088c5878d39183a08cc372808b03ba045c0ef8d9f09de372c5128c851a9a047c374835281e7093c32b865901e5050e134811110a20f74240413f943a069422982cb0cbe0c1209cce1b08d60a1452e812584720d740e6834480bf386c235805e8233289c0d282c5014a0c52080c34f1036027c6da8db705fe0b84045400d943e367c6e58d39121a0cbc0f58da912260e1418c8219001a38bc0eb40f384d2004c1928af1002e08ec42d825681a322dc10c40bf84ea247a007c28f01f5001e0078a23000e226c29c82dd0202288c50c8007001e141444d8539116616d42d980bf06f61db433a80d1143e03ca080ca1d082e00c445d40f3834a08540d040d1936a0c9a05fc0bf144e269c3fe89ef033e268413b847e8197288c2758d8905c60d9205bc383071a0cf2023c321011100b60298b24801f288c003800f0fe22892007ca1f143228841778269001e289c003802d143a02dc0d681af05e60ebc0238659048e09640c940479b12287c51084ef195e30c45cb8c1d019602340dd81c714321b940f88b0f000e003c0168a1d09da320c57a8a2b144e02dc636822114a6078c35082ef05e6070c1a880d71446226c2828e1b076234e41b6828f1c5e2be4023890d0c0e09b41a582a7031902de50c810d04ba001c0078a21005a287429c8a23113614144da847b07322894456851b012a086c19081ee808f0d1c4fb81e4805b14e450f82ef04d2289c0868a23113614140808a050112) (q (ReplayFast.packedGroup 6 0x9942758a1f143228846cf84ef1b1235343d68bab172e30c411b8059000a0a0469c8a3b0d421ad404681bb0446071c0e18351025e206c6e58913070a28740d289b50022218c55d8413002e00c43e48acb03360812018c9b5034a0f0c50f82270ce60824129852d0bd6295c0d988d105de043a00cc2ef07dd005e5128a23136a218c00185370f5a2eac50e8215078614143af8b9701920b0417d85b114ea30742d5874b0e8e1b9412d804300f238bc06540158006288c51282650a6e0a040028abd105a03b4008c537144614143af89b501fe01ac112400d944626d411840079186090a001c015144a01840038003143e0a5c5104003802a000c512885d001a030c4b0876d0a36274c4ac85ed143200c41a188bb093602ec259840915260144330818502e9003600b8003144a146c00a88ad00c2001c0c4800d143228840868539143e0b1444682ef038a0b5c00882f3014a10c40f38094801b1eb40018a25002a30c45d58b97195e307450c86e5097606ec12581c701062c3c0038061002e35343d381c306a2035c50f8a2109de367c0c483e5049e13b4192807704d20bbc57e801901520794717800d0a36018442e89d3012e14e428287f1083226d427d803f0316180c35c88b9045e218402385931206063a006cd8b15f207ac6d4821f070a362c08682c518da1b946578d3900fe0da40698c83001a10c200bcd9f195e1eb45d58b970376092c0e38c1d01062c3c0e183510006005451280171862286437284bb01ae062470d851b115a01840038a1f111a01dc0f18a211a9a13bc57e80a903ca0104717804b000e000c00a8a2500c222b428d8189002e286444680411c5e287c51084ef13a6062c0cb8077186214e427589b5006e011c04a404b9b162be40f58da90696087c0c64041943e28841778269038a0b5c162810d01b214e4165840302ce175c179843d06ea084404a87a112aa079a01bc015144a01846368caf0f5a2eac5cb81bb0496071c60e8083161e1b9425d81e31a9a2bf405481c306a2035c1a380030312386c2768505136a34e4486829303d60d2c0c687d10c1a320c044870d0e062ca200bc0070006005451280411b16287c51084ef195e1eb45d58b970376092c0e38c1d01062c3c0e183511862286437284bb01ae04346cf81891c36146c03b81e31a9a2bf405481e515f207ac6d4834b002e24342f94017943211ac70d88ad0a72287c3c08139002e38bc169840302aa00da020c8ad10ba274c29c87f1014226d427d818b0bba1794413892f119d00fe456885d0a72028427d89390bb9005e1428279024900560038a1f002a0c942418a20802b001c50f8a2104d2000c00a8a2513a60c9400b841306360b241984017802a28940018a27143e28841348007064a274c252833105922824618823714321a644ba851b1306367c27780170ed6362c5cb81bb17561eb412581c70386372c65786e5051a07c41918b0f06a2035c6a68099069e00fc50c810d143e09a4127832505e2033c07881db019a0a74578403f9c5e00fc01d80df0d6a244c1c281d7116e36a457c8d390dd100fe7178003002a289c51289d30662129450f8a211b3e13bc3b58d8b041a372c45d820500ee17743018afd126e23dc57c883f03d636a46db8913116e0e140eb403b8b6213044094017944a000c00a876b1b16289c5cb81bb17561eb412581c70386274c0038a1f064a372c2768caf1c3611ac252833113d2278c1648a2109de09a44ba8d9f1412104c0128a191862307403b86e50976038c04188d906a2078c06b86a1069e18ac00b803b000e000c6e58a25002a1dac6c589d3144e129450f832506620b2451084ef1b3e09a450489750826009403b8a190dca30745d58b97195e1eb461884bb09da06ec12581c70106038c46c81e30d42386c0e1835101ae0d3c315810d0a36100c0aa80370d6a244c10c88b71b522be46a68afc807738bc3198263068a024c1ae8a5d12261ad46db8521107e04aa00bc51b0b621dc408488131a9a1dfc0838afd02c22be406e8da903d61f440684015944a001c50f832500060b1405f8015049e110c510826912ea1a6400984130cb200fc28d89d3143e0b144ba84131306083435e8325017e09a400986590d32093c50c8017143e0bd40ea40178076287c19282c50d3214ec4ba841304d2004c05f85b1102613041028213002e080a01dc03b05ae1f1c12c88530d3a23ac086840715062a2201fc019023202940d682f310a6076c0f0825905460a840b78361057e01c403980f88077146c4e98a1f06c2159c09584650575006622182c5143e02b42eb83a50021005669c8d4d143e28842778b9703762eac3d6824b038e070c65785c70c3a001c0018a25058a0c9405f8269002625d420986990a7600640128c31046e286426a8d9f11e211ac70d8dcb01b21b94086832303e22c3c00a8e2f08060b2c32f85d705e623ac1df85c1087a280c10883950532051c17340258bda25643b6851b13a608345278b17004a260c484848511760d0c40980fd0961009635e89a5093e210a00cca1f1a7228846cf84ef0f5a2eac5cb81bb0496071c60e8083038632bc587835103be08cc2358e1b144a000c6e584ed1a9a28ec50c8c3100ee1b9448680190646320c37480a9052607940f58da90c56244c18c828504f20d741bc8c6d1c960d241ac40199432) (ReplayFast.packedGroup 6 0x13ec6c586a112c22a043728a1d183a01e437483771c362be40f5834b034e009c4b18409064a00243af833902f21514072819904a2225c245810d042a287c1348af105660ae46c584ef1a9a34e450c86e5143a2e5c6188c85183a01e43748af9144a0044030804f01d238bc12f813918da1f442e48b3e80531f4409c40059b3e36a2000c027081200b4512801100c20b1450f8325144209a400189f5143a28642a2875f042a043422680e90002082c3238131034a27e40028a0d08ee0364014831d036207d40d18207050e13d40338245053a08ec02b4001800600444fa8a19144a28840168a1f064a01841628027006204343af8a1d042a102413485450002191402d88e9037e00140d28a0d01ee11dc18e8177053a04ec1444001800600444fa8a251a72353450c8c31046e2eac5cb87ad00b228ec0168a1f144213bc04681bb0446071c0e183510c3a22b42a2832500c20b1401380310142362c3508a810dca28746428c1d00f21ba41bb8e1b15f207ac1a58409021a113410a80e904be0444266826902f20814072800104a22bc415980c718da38bc2e482db027100c62668963115a00243af833913ea24e44918961111627e42f288e90efa23b447788df0ac2234c24988d510de09440ec40278006004401386c10d8625840894027800600444fa802d143e0c945108269144a22b40048a1d143201842a2810d099a085401389f51432043410a80e9099a01841628a1f064a09a44b0887911d206944fc807d000a00f406c80f703620c740bb8207067e0cec4dd844b0301009e4a38875160e0ffc323823f033203940d880010f92225c45e80c711fe00bc4df8026805b000c0088545144a288c44d800c8023289400180110169008e2578ad2801b288c00b8acf144626d400485050ebe147c461867503ee003424285b5048619cc02986130f99005e0048a230a0a1d7c28f88c30cea07dc23d85b5048621943e64011944a000c50f800500220c941628699144100460018a25000a1d7c50f8a230a0a004435b8017002a28841348341049a290403680230a8220b4461816a8047288c1268a2500060c7c282802c802b1adc28280050ebe287c29b808f01221e1417b801507361fe451084db01d60ab406d882c802f00445118a19000628940028a1f0046005c0da8030802f287c0018a25144600440118005002e1fe426d83411441005e0018a251446004401185050ebe2884126803f0a8200dc00b403f80062894511831f0a0a00b602e80ff0409008e50c8505000a1d7c50f8537011e024400a87f909b6104c14f802e802b1e1429b89d308320d541f440119446000c5128005143e00443fc84db002a0d045104015943e000c5128005144600443fc8acf002a286450e8215034a2e5c618808d0376088c64283c309d614146c481c70386372c3af8bab046e1eb429b805906a200b45108d3909de095407581df1b3e147c46180bd10363074372810d00f231b404f86b512260e1401f8409025235340e786e90b922be46d488b7022a0154011403f8006288c282875f144626d4006811314d900b60018a250022288c1cd852d143e00143fc8acf005a178c55e402d8a6e288c282851f001a1212008ca1f002209a451040118022005450e8a230a0a28640018a25000a1d7c01887511442093400bc8c3144614140018a250ebe26d4583811309e20bf446281328023287c0088269144100465cb8c31011a06ec11181c70386286411b8bab0f5a01641a88a1d042a0694512800314460f0c2758d89000a372c50f8d3903be005c4b18a211a9a13bc51d8d9f0d42206c35a8913070a0044105803f05a20b3c1d787d301de101c0f98177031a04d4016403f800a14dc0048a230a0a2af40fb851f0b6a0c444f38957084500465128a230006005c5108a190812099400a8a1d042a004416882cf0fa6048411f8a57042606fc02683ae805b06a471740179432000c5128005002a287410a81a5144614143af8a1f002e082c5108255005a263c55e866b05a20b3c1d787d3136a03bc0f9811302ee07f40e88590805b28940018537144614143af88c3136a044c54f401780062894511801502421b4452b40118006288c5128265000a2af40084015943a069451280031446141450c80050ebe287c140802d126a248c49c8031002a14dc3fc8acf0fe60cd418a8abd0826028c1ed851f1186090c07686d9073628d429689f9005e16140408566802b000c50f802d1442367c2778d4d1272248c49a8b97186202340dd8223143a289451184eb0a0a36240e381c31432372c3af8bab046e1eb429b80591a720d440ef8a3b10361a8435a8913070a005400b820b01da15f41f785b10b5e090a00bca25144626d4431800304ca14dc6cf8281143a069400280111576104c00b803f144626d43e481b3044e06ac5718208807f28d452b89f90a5a00a41fc40319442102410a8a1f057a0d04241831305560b4416782830fa6021c1e6402d85022894511802d00621fe41898a208063000c5128031005900de2a080ed105a09345104031944614dc1328a21049a20b40768010805b0a045128003144614140028537005a1fe45678abd0a3e20b4076839b0a5a0034242402d9432000c5128a230a6e002450e85050ebe00544da803110c6082c076882d0afa0fbc450802d090900c60018a23144a))) (q (q (ReplayFast.packedGroup 5 0xf5c001827300260314059847d1442098450c40038002288c0018a1b001602bc00681271431003e5128001125a0072006ca27144a132c09b40038016286450d8a21144609340008127143e06e4512841f000614dc006400b943628640078a251446002c3f8889b1436000450c8127143e28844da88630a0a11ec29c841f05de005c1b8837305e6287447582ec801f000451083fd143e09ac5128a23144e1fd44d389c7024e14143b58525003a0f0c50e81a7092e24b44a086ad061a1dd405980b1141629dc547812109fa0f5c01180188017289450d80011432049c50f8a21037234e42358e1b09de30c411b8bab0f5a2e5c63681831b96288c2758d89004e002c5118a250ff200040d2830d024e287c0dc827314460044512400b943a320c00a84ed041e08a46578077183a0e7c598800f0dca02ac3038e2f116e1b847258d9f0015009e5128a1b000228640938a1f144206e469c846b1c3613bc618823717561eb45cb8c6d0306372c51184eb1b12005c50e8c83002a13b41078229195e01dc60e839f1662003c37280ab0c0e38bc45b86e11c96367c005cd4d0015005e00081a5061a049c50f81b904e6288c512841f05de0dc41b9862f109a23ac55e80168033288c51284850031004620f82ef06e20dcc42688eb002100662de83ab0659004655e800c8013000450f82ef0259000e000837306e2287c02480a68003286c001801113ea289450f80010012274c42e805d000a286410e89610032191c11f80e50f92231c46081710d2a0af451082b506820aa200cc003002227d4004875f0401002650e8001143e0f940018a250022288403085450ebe0064322864704d2009c3618a35017221e4022833300121f6401c4027943e2864510826914e20f940308215099a03a405c80088033000c0088a19144a000450f83e513ea05cc51080190d821b0c4b084fb1292288c463824f064a0394143802f0345006650f8173143208541f28061099a0064010807f0da2058a004c5e900fd00065108003144a00440008005005a018414b8a1e800b217402e896113ea19ec048830b090a20143e24001943e28840168011144a018414b8a1f144213bc6a68b97186202340dd8223038e070c50c823717561eb402c83510c3a000c00889f5144a34e451d8a1d005a386c0bc806104d20c9401384090002069c36086c312c213ec5408d8b183a1a8437280790dd20ddc57c81eb069600243238131042a283424081b1000a043450e804f01d238bc12f80288013000c00889f5144a34e46a68a19186208dc5d58b970f5a016451d802d143e2884277808d0376088c0e381c306a2187400086c30d82) (ReplayFast.packedGroup 4 0x1b8445b8da915f234e4374400b842a00045108a1f0006002c20f400d800a289c0018a1b144a000450f8caf01820ca40af400b8002287c13d836b024500160028a21143e0a5c0014005801600440008a211436003c1b38a1907fa287c04b800d000603640028127144a146c29c88ad13a60dcc1b8826b064a0b1417788eb05e60c740f3833b067e0fb42b985310b5200d408289630b662bb2002ca1b0016003c00080111432049c512837306e200143e04011944228740008a9d14320854010800f00020eec5108003143e0004135832505de06c40fd847c801f287c0008a211432107a006c7730671002e0018001143e00ac05980b108fa288450c841e800f286c003800b00c22892003ca21000e287c14b8002800f28940058a1b00c2289400587f1143e000444d82730236003429c88ad143614140078007144a146c047814f0485001e50e81a5000e000450f80b3016211f45588156800f07a45708006801f14e451288ad000224c449680a0801b000450f81028017000c50f8325000209cc50d8a2507ae046c0058a27138e269c3fa82e9026e0d340d38a1d1442003450c8497042a0c343ba800f128229dc54781210362006c01084fd040e008c503400d8002046c50f827300260c94250835f006602cc0a6852f053a09f2005c001143e)) (q (ReplayFast.packedGroup 3 0x11ac252833103fe250c4078329101617741eb86e512ea28241e9820508260094717803b1862060c60e80770a4228ac0f180d70d42353440d86b500162bf4315891306022be43198a5d021500360028a1b144a01840018a21001a000450f826b00262864004400d8002288451280050006286c006806105c900360028a1b144a018450c8d4d18da32145cb8bab0f5a092c34b800d143a0b1c0e9800b88d6386c6e58a210006287c6cf84ef172e2eac3d6824b037631b404d800d01c218740038d8b05d62c3c04c834f0c5600041358013001638bc3198215000a28940108a9d04be1ad44898a5d04820d1404981911c96) (ReplayFast.packedGroup 2 0x1436000400f8a18800300045108a19143e09ac51280050006286c030801300122e5c0dd8c6d013600040018a21144a001450d806105ca2eac3d6824b05d600340ca8caf161e0384513820d143e367c1928dcb04d6286435e84ed09de271c0038d8b1c36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40000500000004000a000000004000000084000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40000500000004000a000000004000000084000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40000500000004000a000000004000000084000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 86, 91, 122, 157, 159, 174, 204, 206, 226, 229, 231, 235] 0x8a40000500000004000a000000004000000084000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
