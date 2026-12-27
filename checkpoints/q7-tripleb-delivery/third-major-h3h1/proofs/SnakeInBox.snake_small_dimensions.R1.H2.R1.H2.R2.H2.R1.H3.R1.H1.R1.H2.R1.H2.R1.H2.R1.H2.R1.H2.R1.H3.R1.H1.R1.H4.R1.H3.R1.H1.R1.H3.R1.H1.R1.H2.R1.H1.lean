import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d452895)) (.fork (leaf 0xea1742a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc29833) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f87d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43a839) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10613d) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5563234)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc53837)) (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c71867)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1a433827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c678cb)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b21642b849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1c61ac33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11d80a)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xba1642a815) (leaf 0x120890))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239462865)) (.fork (leaf 0xfa1d432855) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc70881)) (.fork (leaf 0x16224446889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ae1642b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x1c629451883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13623c45883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x17e2c4578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61742d84b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43a83d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b435863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639471863)) (.fork (leaf 0x1e61dc39853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea15429815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e879) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be36c4f89b)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1d239464869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x12223c46889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11b806)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c145) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x10c17b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1b235c2c857)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5d03a)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1aa1742a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2b81f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec578ab)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xe619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5)) (.fork (leaf 0x1a626c49883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c437869) (leaf 0x126e46274))) (.fork (.fork (leaf 0x104151) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x107131) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2444688b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1a432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10f1e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2d452895)) (.fork (leaf 0xaa14c22815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439865) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f861) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee35c5b897)) (leaf 0x15e2b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e434839) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6565234)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4b837)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xd219c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x103145) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15226444809) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x104a07) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x1101a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d232462889)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc3a873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbf57723a)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0xee1a433863) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14622c41803) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc568ab)) (leaf 0x1da2f4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1c61ac32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f478881)) (.fork (leaf 0x1a22c448889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1642b817) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1962ac45883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf61cc35863)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1aa15429815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043e841) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da394568a5)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822e45a899)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x108133) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d452825) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xce19431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1a224447889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc33857) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21642a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021f43d85d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc53897)) (.fork (leaf 0x1aa1d42a845) (leaf 0x121812))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1d1)) (.fork (leaf 0xde1a433827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be35c678c7)) (leaf 0x1622b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b21842c857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0xd619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x116a2b)) (.fork (leaf 0x1021c434851) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbd5732e4)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e27c4888f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3783f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10d197) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1e61cc31853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x101153) (leaf 0xc4d82302)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1aa1742a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2d45683d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043f879) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3545a895)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e434859) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5d64234)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x102145) (leaf 0xee15c1b817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b819) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x102a03) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x10d1a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b232462889)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11d88a)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xb215422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de39c578a7)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc60881)) (.fork (leaf 0x1a224446889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb9d6c236)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0xde19c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c629c51883) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1181f7)) (.fork (leaf 0x15626c45883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x17e2c45788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de344678cb)) (.fork (leaf 0xea1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043e861) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d4568a5)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc4c839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x105133) (leaf 0x1d239454869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462895)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16224447889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb7d68236)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021f43d875) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a432829) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0x1ca19431825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6704e)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2e45b837)) (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2781f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc21642b819) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x13b846))) (.fork (.fork (leaf 0x107151) (leaf 0xbcd722e2)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ae15c29847) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e2444788b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1de2bc558a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de33c6384f)) (.fork (leaf 0xda19422825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0xe618c29833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xc4581300)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1aa15429845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439855) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec4f89b)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e42c839) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6d66234)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10617b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1161a7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5b036)) (.fork (leaf 0x10e195) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b897)) (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x108175) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0xd219c31847) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ba1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2ec568ab)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f22e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1151c7)) (.fork (leaf 0xe619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f470881)) (.fork (leaf 0x13625449883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x108a0f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbbd702de)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c29847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33827) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f821) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023c440871)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba1642a845) (leaf 0x120810))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21d432855) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba1542681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043c861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45a839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10a133) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b23544a855)) (.fork (leaf 0xd219c32829) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc78881)) (.fork (leaf 0x14224446889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1dc33837) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda19416825)) (.fork (leaf 0x14e29451883) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b42682d) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d83d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1a432825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1aa15422815) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3746d89b)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de39c678c7)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf21642b849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232463889)) (.fork (leaf 0xd619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021c434831) (leaf 0x128649276))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbdd742e6)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ae15c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc3582f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61bc3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2bc4f88f)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x117197) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x11f80e)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79e079864883c32ba40f0c2d50551077e1548ae883bb131c2c641db86b6076e1aa80d68117022c0edc6e315d901ae577806b8a1201ae288806b80d6076e2a680dc83570d8c0d541d995ce0766553883283ab039c0eac73d0e69074e5458a74838b115c0e2c45301b9070e00481c394aa070e54e8aca837f2a0c0dfca9714f506de43f81b791022bf20d9c90103672e7c48241b193e606c64fa80d8835b260c0d641af939206be4e38afc818b03140d7c963035b261c06f41a1833e06860d081ab86be035a0d4c6e10353067457641a78dc6069e57081a7820e069609d81a5827a03720d1c90315d5031657680c592be0316062896283432b840d0c19f0343123c0d0c0d703430c3c1c4419f95c2067e247819f810a03fa0cecae1033b123c0cec08b01fd066e1df819b878a03720cccf6d1ef9044e0898dc8832f044c6e34185822637120c1c1131b8506060898dc081ef03dc66f417f81ee33720bec0f719b505ee07b8cd882eb03dc66b4105820a33420b7c105199d05a60828ccc82cf04146654165820a3322086c10d1965058e0868cb082c30434657415f821a32b20aec10d1955056e0958c5482b304ac6294157825631420a8c12b189d052e0578c32824b04946114147824a3082093c127182904be0938c12821f3014087c12f021f043c5fb4145825e2fca09acadf11a904b656f876082530c7c094c8bd15dd048e4dd8123974226fa090c7d702432e043ea411f81ca047e36f811f92561b6a089cdbd022700046df4021825a00860108132821b329c086c0e7195104166628105998e03ee3af80fb832e2b9a07cccb501f32cc465b40f799a603de0768cd48163043463f400b801602c664780b198fe02c607b80b1801602c608a80b1825602c664780b1816203e662280f998aa03e663380f9801603e664880f998de31e207bcc5901ef2cac62d40b198fe02c661d80b1964230f2005c135001702c4005c12b0017315c005c11500173124005c129001730e4005c125001730a4005c0fb001703e4005c1050017044c005c11f001703dc005c00b02433dec090cf791771002e0058bc681ef03dc5ea411f823e2f7a089c11317d904160828bfc81f303e460640fb8246306a058c12b01630454058c0af01630494058c127016331ac058cc6d01633164058cc5b01633154058cc450163311c058cc3b016330d4058cc2301633054058c1210163043c058c0fb01632fd4058cbf701632fc4058cbe5016302c45f14121980a04860908bfe826b31bc63e412f825e04d65f0813581c62f8a097c0fb17c904ae625812b81d6313208ac0af022b04a461b40af825602be09780af822a02be08780af81f602be60380af981202be60080af97ea02be5fb80af97e202be5f280af815e2f8a097c127182d04ae0928c24825304a4095c1270257048c60c4129824a309a093cc0f024f000c6084125983a04960728c1e824703e4091c115181503e608280f981f22fea082c113020b04145f54113823e044e0898bdc823f047c091c123024b3de4092cf77176d048e0058bc4823f03dc5e9411581f204560878bf881f3041407cc0f917d104160898105820a2f6a089c113022b045408fcf77023f3dd45da411580162f0a089c0f717a1043e07c810f81f62f9a07cc10501f303e45ec4105820a043e08781139eea044e7b98bb2821f002c5e0410581ee2f3a07dc0f901f72f5c07dc0fb020b0414087cf71021f3dbc5d7410580162ef207dc0f7179503e607c80fb81f604167b981059ee22ec207dc00b177d03e65e680f795ba2f22005cad917750026004800b96fa002a07ac00901eb2dec00540f3801203ce5bc800a81e30024078cb77001503be00480ef96d6002a003c009000f2d340054005800a001e586800681db0014076cb0b000d03ae00280eb9612001a001c00500072c1c00340018002000e582800281cf0004073cb030005039600080e59602000a071c00101c72bfc00140df95be037e56d8af881bb2b7406ecad915ed036656d80d995be2bd206bcad901af2b7457940d5956e002a068ca5d0015032e4738006818b238c00340c191c2001a05fc8dd000d02f63b6800681771da400340b98e66000a05bc70b000d02d6384800681671c1c00340b18d5a000a057c6ab0005029600380a58d52001204ec007013b1a9c002409b800e026e35280048133001c04cc6a10009025e00380978d3e001204ac003012b1a7400040938006024e34c80008123000c048c6950001023e004808f8d1e002a046c009011b1a2400540878012021e341800a810719d4004407d869e001203dc34d000901e61a3800480ef0d0c002407586120002039c307000101c6181800080df06b4002406d83560012035c1a9000901a60d2800480cf067c002406582d20002031c167000101860b2800080bf0584000405d82ba000202dc0c10009016605f8004809b02f4002404b81720012023c0b7000900f605a8004807302c4002402f815e0012016c07d000100ae03c8000805301c4000402780d60012012c0690009008e03280048043016c002401f800a007e0118006803b001400ec021000d006e002801b803e001a00cc005003300740034017800a005e00d8006802b001400ac019000d004e00080138026000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (ReplayFast.packedGroup 6 0x10407fc10101ff03fc09ac387026b2c6413f412d81f604b651a812d867a04b60968135850a04d2073c0e702d7072c0b5c18f02d504de74081379d0604de13d8136851b2ba4146c1c102090006000828c84ab2bbc12ac54f04a90d16544834593da29d208ac11515e10d0e224834396b2112a1a0c44d06832c7c223433f93760cfe5c489c2866f2b9419bc813066f2e0c40841ff83fe2bba106c9f5041908161028aea818703ac061433190722b9a197c83515cd0cb64078ae486572034572432990262b92193c83715cd0c962128aec864703c45314321942e2bba18fc8fd15d503d607a8672861b258457641c393aa070a185c00106150c264b18aec836706cc5754307920a2baa182c8ff15d50c0e4808aea8603142457742ff81ce05aa17ec42315d903be07784c485f710ac57642f981da1df217bc0e500fd03f607e8ae0820f041c57042f581fe2b82179c10115c10bc6071803085df141c57742ed8a1a2bba175c0f10bc50ba62c48af085cf163457842e58b162bc2171c0fb02590b86073873484bf097c57342df8b222bc216dc80b15c90a961528ae8854f0a9c574416181ca1b6a0abc55302af156457d412782c2049e0938157993a055e64a81579926055e0a18ae0824f055c093cae1024f31bc093cc73024f049c16dcc5905b7033462d42d39a2a0b4e3f18d16859b134c06b400980120b3632c867e857b0af46014207840e3d02165c2071e7d055e0ab8c88853f0a7c6174297852e30fa164c03f0593009c1c542c595ce0b1605582c585ba0972161ce2f05870f1c71842c19aca0b064238d66857f3a0415fc9891d0501e61c4807980f20e2a150c7f1054308bc150c0df046f001406e41599b4605660858da0829735cc0a5cd75029735940a5cd67029735640a5cb4b1aa104de4ca8afc82632b84098c0ff02632c9407e412b872204ae588838c822b163c08acb5d0b0d0436371810395c2040e08381039622040a085c2db15d104165748105856208da07ccae901f30ac407cc2a101f3091c07cc24501ad03de07186b680e70194039c07301ad03a609880e9963e04da058c4550163114457d40af937a02be5d189b8801703e4005c2bf001703dc005c10500170494005ccc300170434005c1590017052c005c00b015f02bc058c115016304ac058cca30163324c058cca501633164058cc6f016302c4074cc5901d3324c074cc2b01d303a457040b1986602c662380b18162042e62c810b9926042e0858c3a81633154058cc430163314c058cc69016331e4058c0b11915052e0a582c198c60b066378c7682b331bc0acc159058331e4160cc8d0583002c65242bf838e33b207ccd0101f333fc07cc2bf01f303e467842bf824a0afe65f82bf82de0afe0bf8163838e33aa092c163024b0afc092c157024b3234092c1250583056463d42bf99420afe0ab82bf990e0afe63f82bf993e0afe64a82bf965a324a0abc12502af31bc63b4127821e317a092c10f024b052c632410f82ae043e15f810f8582043e092810f824e043e15e810e85830a7c61842bf852e310215ecbff057b015c60042b99b5e0ae60038db0856f37a415bc0051bd50ad66fb82b584c637e2156ceb3055b12b475842a99e260aa62dc8f14840f081c154cf3d055309cc79d4207840e2bba151cf5d054703d47af415b9eca056e0048f6682b3052c0accc6902b3056c0acc29702b30454622414b82b2052e151814b853e052a151c29718850a7e615829f95ca0a7e616829f81162b820e3cce1038f338c0e3c1c715e10a766ee829d867a376a12ec25d15cd0a6e572829b95120a6e3a4880a853307a4539429798760a5e0568c3c852b38a414ace3d052b38fc14ace2f052b38c414ace23052b2d8c70c429181be0a4607580dc851f2a2453d428d866a0a361b4830a85172b94145c74905172b94145ca890517220c408428990222b92142c767050b277446b428395ca0a0e545880c817b3bdc05ec5571df102ee57280bb817a02ee05d880c85032574576423184622bea13fc3d504ff0f2c06e427d9aca09f66b3827d90ae2b9213dce8104f73a0c13dc21f04f7266c5764077888601de03b844884f3070413cc5a703e909ce5498ae484df165c137c5a315f509ae0c9825c84cf1534133c54f01b90996067826581a6035a131caf104c723c4131c36f15d509864af8aec84b73bdc12dca411df1095e4cb8257933a037a12ac17703fd094e57782538a9e094e0bb850c84a32bc4128c58f04a32d7c2c4424f95de093e2a7824f82ee143a126c333049b1534126c545049b2cd429f418d95ce06360c6824d84e2097a02bc057049b1b1c575424b9aca092e13b8d6683d324fc0f442079e76081e79e8207840e092e5468aec84931f54124cb7f0fa5090e2e3858c8483346c697423992ce2bb211bc2a115d108d6793823581e23ca2119cb470541087e740821f88b23a0a10dce531cd1085e75e821781de3afa109cf47042503ce0798f50842703cc7a7420b84162bb2106c77f041b1d640ea420b8852082e5a9842a84133bdc104c5511df1081e79d82078c263cf2102c907040b2e0448240f39e9603ce0798f4c84072ba4101c23f03d908063e68201972a1f3a0ffc50d03ff2d4c28741f19aca07c61368d6683df0a8c57440c5818a2bb20f6c29f15d107ae2a081eb96b2150a0f4c93d01b1)) (q (ReplayFast.packedGroup 6 0x383471144019a2a10063fa8d1687ff3bdc1ffca4b1df1086668a82198432345a1fece8107fb119c74143a181ba0e861d081fb807607ea141cedb1dd502ce57280b395da02ce05982838dc20a0a1fdcd1507f71fc468b43f99a76350a12bc2d503dd02de74080b784ae3a0a059c0b7016702cc18440b5847202d605a826087ef187c1fbc54b0a7d0fd611d83f5847a035a1f9caeb07e70c0c1f9cb9d03450fc657483f185620fc60da81ee87df34541f7c7e91a2d0fb677383ed84120fb61c283ed9dde0fb677f83c4877b152c1de43c985660f261578afa86f30de41e4c34907930dfc1e4ce9d07930e041e4c18507910fa641f83e885d7022c17a42e185c20362110c22105d50fae06f83eb835a0fae462897e87d3211457e43e79cf23a321eece8d1d390f6e6e583db825237321ecc1cf03d9080e168820287af210c19543c9870a0f2676883c9878a0f1e76f83c79dde3bfa1e2c2ad078b09ec1e2c0f3078b0b2c1e2c163078b084c0bf43bd8a922bea1ddc84301bd0b5e16b8afa87731dfc1dcc78301b10ede6a18d58876b1bcc0b043118622035a162cae7058b18cc162c195058909ce54a827384e62bb21d9c2db076702cc144431d922e0c764898afc825304a418ec31d15d90ec62d383b180820e220fdc1f503f72cbc0fd43af80f20ebe1d081f4875b13341d6c4cb01ad0e3e1c5838f96a20e3a1d5c74706550e8e2ce83a2875309cc1d4c60d14f1039e11d80e6874f13841d3c4c7074f136c1d3caef074b2a2453a43a385d20e8e59f82de859b1344166430b861e0c2a1d0c2110743085406e439f86360e7e2da838884e709cc1cfc61315dd074601b81d183a20bc21cec9ed073b27bc06c439b93960e6e2488aec8733272c1cccae10733169c1ccc04107150d2674683499d1e0d2610f83499cea0d2672b8e60868f152c1a3c61f0a89041e5708107820e0d1e58d82f2857b167415ec35905cd0ae672e8e76856f397473842b59c6a392a154ce091c3d06060c082b4854735ac6c042a19a7e355214fcd3f1ab5071e0e38d2e82bb0574686429d99ea343214bc15d1a0d05a667a8d0682b305440acc2b91c6d05460a88159856e38820a8c29702a305440acc16902b305646e94297853a382a0a8c29702a3054414fc3491b310a5e1488297868e360a148c1db05230af46b641db83b60a461548d5683b7076c148c2a31a81076e0e381db853e34c20e3c175038f071c68e417582ba05d60ba8d0882bb05940aec15d19ed00c60078031801a00c6071803180a200c60ed803080ff039403fc0cf00ff021403fc23d00fd0a161ea8285921e0a1648c828587960a4211ac7e9046b089c150414595821d92087c10f028b320c0a2c145046b0a5c64d4165821e05960b28235850a3212103c235040d0ab61568206872f3bd478243959de63c121c6cef51e050e167798f0287073b4c77243819da63b8a1bfcea1032d0de673f8e9286eb39f474943739cfe3a421b8ce7d1d210dbe7298e6a86db3954734436b9c5639021b4ce2d1c810d9e7168e4286cb060c70a41139b1a044a1aecd8f02250d5e6b18d7686a735846bb43519ac635e21a7cd371a95002e0058d28869b002c693410f869a043e0878c60869b317463a415b9eaa056a0bfcf5302b505be7aa8f5882c73d4c7ac4125824a34420a3c1251a1d002e092800b8016344a093c14719f104961a6812582c604960bf812582de04960938125824a33021a6c14719f90d2e0a38cfa82b73d5c0ad40f39e9203ca103cf37040d0b2e79982ca846b3c4411a42ad9e1e08d213dcf0b04f5065e7578196830b3ab40c242179d56085e10b82ad855a3ada10bc2171d850ae670e82b7853a381a0c1cdd9030505f66eb817c82f737540bd42b59ba205a214ec159053b0ad414ec2b7053b373c14ec29d1bbd0ade15b8dec856b0ad46fd41139b3e044a0b3cd9d02cd057e6cd815e8303365c0a84159869205660c08159857205666ca815982b2369215cc2b91b650d266bf83479ad20af66a982a99a7a0a8e696829f9a32071e682817582ba33ca0b2cc990289057614b815d838e05760ba815d82ca057665c815d992e05720e3c1c719c90a5e640828598ba31c2097cbf1025d06665f7812e82b706640adc15b050b0a8c7b1415b82b63daa0ccc199050b0a1414bc2a31ec10a160ad8f68846b08d4142cf25050b0aa478d4235846a3cba13dc27b050b3c8c142c2a91e3109ee11a8f2c832f065c13dc2ad1d75065e10b8ec6830b06140cbc2ad1d71061610b8ec48307060c0c2c185032f0a746f34185856e37d20c1c2b51c0505f60be81838306061614e8de483070adc6f9417d856a38020bdc17b02fb05f40c1c29d1bc505f615b8df082f70ad46ff416982d205ee0bd817d853a37820bdc2b71bdd05a615a8dfc8227044c0b4c16902f705646d64169857236ea0b3c19702cf059c0b4c1591b55059e15c8db882bf06140afc15f02cf05646d4415f857236da0a8c18302a305440afc1591b4d054615c8db4828f051c0a8c17d02a3049c0a8ccbd02d1051e0e38ce8828b05140a3c17b028f059c0a3c15f197505160e38ce6825f0544097c297025f0a7c097c147025f04bc0a2c1450579072e3a68ae482d7010c57041359e3a04d62e58f1e82033a9c080cea50203040409acea5026b1244753410193962bb207fcae101ff) (ReplayFast.packedGroup 6 0x7ba184caed0613272c184420384062ba221cc3e5087324a4576435792520d5e5438a7486a30d5c1a8c3510873359421ccd670873357421ccd5108732d2c6a7443395ca10ce54483b2870708fc21c436595d20d960e78432832f0d941c1417b832e0e0a0afc15f02f5051e0a38d2287b70494692438388be0e0a0c1c45f1dc105f60be818387b6060e0c18e16886f05f470943b582fa384215dc2bb15c10af648f82bd8dbe0ed20dec2bd15e105b60b681bc874710dc57841d186c60742189caf106270d841d1429786be0a5e26e829685ef243c17bc27f05ef246407640bd9dee02f677c80bd817a0bda000c4d100030f7c000c313000107b60f68ae885bf0b7c578429d86960a7224dc1c715e1125e04f813289232a2c53c448d89ba123626f80d689172a8c53d446795e2119e0d584678b3a0ba20c2ce9d0309014e02982f088c71f7c3e940cd819a2b821c0c365070105d60ba846388ce118e12084638432340a21dce89042f118c10bce99042d10563ef8414885f2bbc217ced5085f3b6c217cef1085f0e5c217c2ad085f03cc217c42f0877084c21dc2cb087710ec13d43dd87ba06121e9ce2f07a70f4c71843cf9c620f3e1e78e2e865f38bc197cb631c610c0e575830393ae0c0e3628302864f0c9c197cb91065d09ce1398ae4829f0ef40a7c14f09170554133407b80f60372243cae7090f353c243c2c1090b35646b744318b9210c62a0843196b211da0b2cae102cb31bc0b243c788be0f1a125c295086107c612581f183e22bea241cae50907210419641d995ce076637a81d889032b84240c0c909030474083400d83ae0036006848186c6120601b847e854f00dc1c44157827e055e0a0815782ae06920a5cd750297052c153cd4f1ab107b615381ed964e07b223fc0d708ff099417842f78aba2bea135cae704d718cc13540db81b60bda23ecd6508fb113c6b3422d856207d2011c023045b009407e4229845208b61168afa85ef029c17b42c980f20b2616480dc88f7117c76f42bd8ba20af223cc5c90a7511de2e4854286431124190cb55088d05ce0b8817382e60c820c7c18f04b9022e0458ae088e3169c2384475885611d600180dc88e7000c239c46101b911c602081f28663123c1d842ff82160cc20dec187037b06f417f41cb82ee072e2a7851282f305e40e5c1cb15dd01de2098077804201de03b80dc88df3864237ce3b08df381415443b58e220ed2209c13b08270284099404785ea011e02382f2845f222c20942279a2a089e68b8227844e08be11780dc88db0c6c577441183e6104603481f4878b0c541c84379827e0de60a08afa852f0f7c14bc3390615071e32e8a7482cb050c0b2419995da066617e819996ca0c920b5c39b02d712b40b5c46f138503b607680de826b05ac09ac135082105ae577816b826a05ae778816b872e05ae21d83c4808705ac021cd0300872b84021c043033331bc0ccc297033309040ccc40d038d040609a8101820206660cc83799c7e0de672883799c720de21f6c13507d90dfe09a83c486cb04041bf42178202085a1a5c16b069506061ed818082f70f6c0bd417d87b605f20aec3db06c9051e0b58146824f05ac093412f825e05760b5815c824b05ac092415182d605461ed8151825e05420edc16b03b704bc0ed4159825e05660b5815987b605660ac8e4a88d304bc234c16b052d0a46097829182d60a461488d8088cf05ac233c12f038d05d60b58175825e05d20b2c16b02cb04bc0b2410f82d6043e097810e869f002c1a742ad826a0ab2103c135040d09ee09a827a870706641c1438183320e020c2c1010309065e08081979d46065a231c1991d9d117e0cc8ed088b7064c17f41cd8e22073649f89b8839307240e6c1cd01ad11660e08af085bf0b9c16fcb4105bd11560a584559a72350a227c855089f214406f4441856211060e081f288332a9420cca8708310a167178285850a38c21c7c037071d10fe575843f8d8a10fe52b831e8117022c572443d8cbe26fa21dceff08773c0421dc25b08773b9c775443995d210e6168843981920a9221bc5a7086f070421bc2e9086f2dcc1724435873610d624489c087872ba41e1c2b1078707040ef43c187820f0e1e18afa83732bc40dcc5a7037306e41734433859e077a218caeb08630b0c71e434d81e60d36165834d842610ba005c16b00170d34005c00b0863340c10c400b828e002a0cccaf103333b240ccc4e11d9505ae65a816b82d6066665a8199996e05e20b5caef02d7072c65b4135826a2bc2097c12f02d705ac0cc442f9eb6056a216c711085b1bc40b043f195d20fc606483f185aa0fc201acae1006b034c01ac2b1006b00d417a440d85a633c2201c40d0807100c17a442b949610ae52480de88530ccc214c4530681050e64a81438286324a213c711084f1c5406c43ab95ca0eae42083aa884b2b94212c841084b1d1c144442384ce07aa20ec8470659106e574841b8562106e0e081ee86f3393c1bcce6706f339e41bc441993ce29da1eccae907b30b3c1ec44158fb6037a209c7dd0fa110467788411872e10461e2841184123bfa207c18b081f153c0f5440b877a102e30781e688132b94204c84308131b84196440795ca101e43f8407907e0cda196cae5065b0cac196cb8b0659043e637810e85371e8c14d40438332010e021812e880b))) (q (q (ReplayFast.packedGroup 6 0x9020fccd390521001e1658007800e04da0fbc1f903ef2c3c0fb41f39c7613820ddc2b1037706ec0f94005848200160028485890a089a080ce0502033834080ce230203040427bc38109ef3bdc27bcef909ef0ffc27bc56109cb39b4272c47309cb0a14272ce8d09cb38e4272c18509cb1384272c47b09cb3984272c4f709c914864e38521939a270a28bcd510a2f35bc28bc4b10a2f145c23e451f80520bd228ec1831ddd146e717851b922638c2151c90f05470f2c151c1810547037c151c505054514661f78284849738bc125ce31049712cc125443f919610fa28bc3fb0481145619e83da88df2ba4237c26502090cbe270832f865e11ba288ce230885143e740850f9d06117622e850f88ca2bea0a9c153029d1436746850d9cc214360c2850d9cea14360bd850d887604d20b3cd8902cd12e677b84b989723be203dc02700f50f1668f83ba877f0efc1e2450b846a345a284c6df0859110e71c84e0845301041164023804603720bace8102eb3a0c0bac4d502eb11940bac45d04510406713810186ce040610d81019c0a040673681019c1a04060ba81019c46040674081019d0604060808443933a110e71784439c4e110e1b384438436110e70284439cda110e706844382ea110e711844387fa110e22181008a0f09046a2450584820a82076ce8101db3a0c076c3fd01d9113622682b48a070aa4281c445056914067078e2281db267407644ff854202a227ece7509f738e427dc4e11cc1037e68a80df9a2e037e11380df81d6037a27bcedb09eb39d421d415f9b0a057a215c241085735146ac434d84f60d320e8cef703a310ac77c404f809e074606381d0866f1d0c19b4031806e00c2278c2a9056913be6b284ef84ea359a276ce2f09db0c7471844eb909e2bf216dcae505b72a4416dc74905b512be68184af88d212ba26ac3fd09ab0374230ce8108c3118474144af848212be20680cc88e73a04239ce8308e70ff4239c473016d098645b826081bf1fa406fc7f101bd12866b28d6e87db03ac06f404595162b92019c03300890b2e74082cb88ba3a0a125c90f01bd084e165821282eb12840bac4d5049504d626a8135830604d609a817587da12ba066cd2b019b03340ba442f89aa10ba272c4d502690406250810189aa0402021c0cd008734ac02144e389aa0fb215ac4a105690dbe250836e8437128410d412f819a04ba0edc0cd03b734ac0ed4469819a11a2148c0cd052334ac148410f819a043a120cd2b04810d3e695834e801734ac005c00b09c734dc6a640f389aa03ca109c4d5042513862508e4e88f334ac69a43bb9a5634ca178c4a11ca1011602282f082b321041dd41519a5605462508151819a05460a88159856a056626b8158869b13541a6c207069910ae25c842b81d610aa07ec04101f9001e0038afa878f12e429e42fb8c6611e20f9c04103e705c40f9c5b503e501661e3805992520bea012c059004b009403d44d98b6a0e1a248c9290921135e70c84d7865e386a26acf4309ab18d47a24275908e09d613a8ae688ab2b9c22acd5108ab357422a44d188f63bba265c8ed099723bc06c42a7891e0a9a226c2a901530a8c0c0407f815201fe1f1807e8897112c226cb23089909c66b2827184e2359a242c275090b34e4242cd67090b350c24242ab85a20aae0e082ab85620aae06482ab8cba0aaa264c2d1099303241e1416582ca033662c80cd819a316a1e6c3b51c4d0a06576828185020f365d1830c829305241e6c3cd01dd03b623080ed932e03b218ccaef0633037418cc31900d500ee570803b827a00ea262c0250075130e71784c384fe38c214ace3d052b0a54261ce2f098738c4261c4b309873834261c90f098711f4260c15f098335bc6c244459c5e110e17b8e3084bb0f7c06b406380c609721edc44307b72d9422240a1838a028621480a18892028605080dc860305c4180415f87b6057a0c0c3db0301059e1ed816686bb0f6c1ae411387b6044a0a8c3db02a105661ed8158897f02ac25fc343097f00840e24205867608121d6caed075b03741d6c1c5075b0c5417d426b84d60eb611d8ae683ff2bbc0ffc0d703ff05c40ff40ed81da03720ffcaef03ff0eb40ffc26703fd0f962ce8af080772b8401dc03b020d0f1e1f283c7925a2bb21bfc62706ff18d453d436d95160db64918a7684973834125ce290497092c1b6c36706db39441b6c36d06ff39941bfc37106ff39e41bfc38106ff3a341bfc38506ff06141bfc3c706fd092e714824a897b24a40e944bb808211021fcc2bf1cd9052e6b9814b82960fe616083f885ff07bc17fc23305fd12e62af84b98ac2037225bc4e115e1118e35f8462889f113c57242e995e20ba62d382e983820ba225acd15096b1fe468b44b39c5e12ce48c8e30896335c4258cd39054112be76a8eda84a3158412844a791de129e361831e894b1afc252c919060911d635f84758fbe1f42170c39b076109462af847481272bc4049c5a70127070412840918122024e04982e18efe0b8639f82e18eae0b8223cc19508f10be63a182f990820be63ed82f887b7364c1edc2bb1b2104961ed8125824a12962518d0a824b049469144a39a2a128e68b84a3968a340a250ce47094310e472242e1873a0b8224fc9e714e91276570849d891e1276020813088bf2b9422fca8b065908ce57482338466) (ReplayFast.packedGroup 6 0x11540a5cd5f029503f657080fd856203f217dc65d14f10ba619c82e989ba0bea003c0071d010b962df82e48523354414842e198fe0b860a1846880db1124036c4ad063d019e033806d80da097a16bcae505af2a24195412382462bc2163c21b06e10aa616382d6852b2a2c122427b93ae09ee26580ae81df050407742519e0e09ea123c18b08ed091653c8245975a29d2116c5cb15e1010e021822d8b922bc20f9c01703e700540f9c0190741056e71e82f0826b02a409ac2c115c9010e49480428247133c23341018192106a07cc28d01f3091407cc24700f5001e741800788ca001a048c097016d020e05b8e8880f72bc403dc1ab05d1011657580459c3601161618510808703e4021c043008b2b9c022caa7008b011453c404395c2010e57880438b8e010e70c804395d6010e03d804395d2010e32f80439d2a010e32880439afa010e78380438ada010e2bf80438afa010e041804381f2010e79880439cda010e6788043824e010e68180439a16010e6a7804395ce010e09280438016010e158804385c2010e09180439c0a010e09580438662010e02080439cae010e11680438822010e0ba80438202010e72b80439c0a010e6be80439e62010e6788043824e010e68180439a16010e6a7804395ce010e09280438016010e5438043893e010e1ab80439dce010e4f7804393da010e213804398fe010e0a18043821e010e0b480438556010e6a480439aba010e1a880438296010e0ae804382ce010e1da80439c4e010e1b380438436010e736804386e2010e71380439cae010e70280439a9e010e57280439a72010e6a180439ab2010e2438043852a010e0af80438776010e70680439cf2010e71180439d1a010e0c2804382f6010e04880438552010e021825082032bbc080ced702030824080cae5020334e4080c2c102031244080cd4702030d4c080caa502033574080c15d02033b9c080cd730203059c080c3b50203389c080c3670203086c080c37102030e04080c38502030ab4080c0f30203084c080c27b02033bfc080ceef020311ec080c18502033a34080ce7902030eec080ce3d02030a54080c28502033564080c3ef06dd01ee578807b95d201ee2e3807b8b8a01ee5b9807b81f201ee678807b824e01ee681807b9a1601ee783807b82b601ee1d1807b82ca01ee0b4807b855601ee570807b9c0a01ee6be807b95ce01ee6a7807b99e201ee093807b824a01ee6a4807b9aba01ee0a5807b82ce01ee1da807b801601ee1a8807b82ba01ee70c807b9c4e01ee1b3807b86be01ee74a807b8b4e01ee574807b838201ee575807b9e6201ee736807b856201ee020807b845a01ee208807b95ca01ee69c807b858201ee6a1807b9ab201ee243807b852a01ee0af807b85e201ee706807b9c4601ee0f9807b88f201ee1d5807b9cf201ee72b807b86ea01ee1a4807b830a01ee0bd807b87aa01ee573807b858201ee6a7807b9c3201ee575807b9c0a01ee706807b9c4601ee0f9807b9cda01ee1a4807b830a01ee0bd807b808201ee713807b86ce01ee798807b883201ee773807b826a01ee080807b9d0201ee1fe807b82ea01ee76a807b80f6109624a84d887ab2bbc1eaced707ab06ec1eac4e507ab11ec1eac26507ab1d441eac84107ab138c1eacaa505fd09466a7825184a22b9a1d5cae90757169c1d5c363075712ec1d5cae9075703241d5c04107572ba41d5c2b10757169c1d5c28d0757017c0d0415b86c20ba2079c0f302b50dbe1e28d428103020406b41fb89aa07ee0ba81fa86bb10dc713434d9c460d360548e0e85471094151c3ab05470aec151c08b026105fe20880dc81f32bc407cc34d01f32b8407ccb7301f32ba407cc1c101f30ba407cc36301f30d7c07cc0c901f1058e0b1817e83e738140f9c44303e707cc151ce2f054738c4151c2a30551001600284a0826b386409ace23026b2bac09ac13506bb0d741b7c21706df38bc1b7ce3106df3a241b7c90f06df39d41b7c36f1cc10f2e0878168872f38f41dd436f9c320dbe575836f9c0a0dbe221836f86de0e5e71783979c620e5e1508397879612121aece2706bb38f41aec2f106bb0dc41ae436f88860dbe0f9836f89660dbe154836f88fa02a21aece2306bb0eec1aec44306bb39e4286425195ca094669c8251858213fa048c3bb012339e4048ce8d01230614048c1f301233984048ce7501233a24048c2170123060c048ceef01230244128434d95e20d3632e8ae8856b39ec746422b9a2a08ae1158d1684a33b54128c1f304a311e4128ce7904a33a34128c18504a311ec128ceef04a310bc128c39704a3085c128c2ad04a33a24128c0f304a339d4128c15b04a3398c128c21304a30ad4128c27b04a338c4128c4b304a33bfc128c3d503a100166a8800595ce001628b8005800a12c20bec50b1a29025677b809584a23be2048c20901233bfc048c3970699003e04a8090801b0044006c00f001905be1ae817c8227044c0be415d82260572079c0f302dd058e079816285e30bc41b7447985e2399a1ddc2f11cc9051e0a38478824b049423c42ab9a420eea11fc23f055512962528aea894f129c575438387062ba20fcc4b713ed031e49585088063031c018416d89be05b20c0c1f903010a46148818087bb39ec1ee427d9aca09f66b3827d84fa13aa120c241053d1386150848581be)) (q (ReplayFast.packedGroup 6 0x66c153c3c1054f022416e421786360a9a0d1caeb03470c140d1cba10345085604283ac8013173c00440f58b3603d630880f5892603d2105c1ab04170974105c085041506ce10a80a881df126407740838106085a036caeb00db0d4c03640a5836602960d180a5895a145204fc3f5058900de2668036813310e41d040459c1e01167118044803f359c00fc09f1ac9007600f801d803a130a04bc09701330264125409d813a0296052824a802b00541adc0170985028e70280a280b3021402c42418482057a1a5cd0b07750bbe30782ee865f110c1a54275850a0fb200cc4c1003300640af40a39c1a028a061c5070481028e197835a80f32b9c03cc0a300f309d403cc0390185008e57080238082008e2d3802380f2008e011838a886f24a453f442f89e210be138842f89de130a1f6c00308990f7e18d839283ef167c0fb43398b920ce2161c48f03ad09761f1825c854b12dc152c115054b1724578425795d2095e064825683bf2ba40efc1df054b2d0415240098c620022125c24b05870b0c57543c782ca0f1e21f8cf086cf340c1b34215842a14121adc39706b70d6c1e3c4d71c45004600880d6804302ac0104065898e01962e3806586b20192155c3590555066604481988557131c155c5c705571674155c2df15d1012609e8048849f28ac1e3416582ca093e1e2824f8556093e251816880d7093c035415f9a72057e572815f8982057e0af83df85820f7e6a8850487770f1410c43b58a0a0862034c22900d301a423843b18a3213c219dc4a906770cec1ed402b8056147a1b3c10f06cf342c1b3c2ab06cf10fc1b3ccf107950d3e14e834f8a0e0d3e1698cf082270d3c089412f821e04ba1adce3f07750d2e71f847885e338fc178432f886e38a216cc3b506cd057e6b8815e80a7014c6a3429f80a63522092c1251a8d002e092800a819b033414f429d819a35120b2c165053909ce0b2834a83ab1dfc0ea41b5836a2ba20b0c71102c1075e5458272820312241f6400985b20022008c35b0021036e1f180da81c30404574403381c200ce1b1803383ae00ca04fc099013d0576702815c862b279c18b411386a2044a119c2b104650c2e1b1830b86be0fd2089c42f022505760ae830b824a0c2e0b2834a82bb002c0aecd3902bb351c0aec35102bb05746be410f821e0d2a148cae70523353c148c2c1076108de09d82378112042200cc4ef0033006411bc4b5046d08961ef830a82eb05d4112c223044b0894287413583b604d609a829082ff0c540bfc5a702fd074668a81d19a2e074600c81d18fe20742022c045065f0cbc2214447925210621ecc47507b32e44231436195e20d861b083d883ab1d5c0ea409f814a113a026c497009b027c02641b5836a0782119c1c1046510fe681843f85a61002217c14b02cd10b669c814a884b16ec212c5c515f5094e5778253898e094a19ac9d70399058649f8160854312bc1504075866a01d603a844a86d32bac1b4c8d306d3295c253436786ce0da61b4842589ae389a0b4c16502d1108e1878330868302c41a0441d95e210762d382e6800b00140af4411887e2baa200cd0b07890a9e1b182a686132bb4184c2390613272c18443d995e20f6632f83a285c702ec17143b19aba35ca17cc88b05f3227c57e42798ea20be210ac4b507b100fe10a803f807e09e2132c0cf04cb09941d8c1ab07630c3c1d843ed891e0fb657683ed87360fb649489be86170cd418543e18c6a0f863158a7a846f09c411bc23708f90bf624782fd80820e7a16ecaed05bb183c16ec46b05f906c60d882dc82af055c1f0c55507c3156c1bc42359a2e08d668a82359aca08d66b3823589de08d642a8234860f05c4289427395da09ce139830795120c1e2368198800713bc00141dd8b3a0772068c31f01a303441834243896e090a01bc19103d5000e160800388fa000e5738003800600de13880dc8023034c008c037002100e601c804d809a097a1ecc40107b30fb411343d5926a0b7207ac2b301e90bb657782ed82e20bb626682ec87570ccc1d5c453088d07be08581ee87430f8453a4247898e091e2e48247881e091e1268247848e0e860d28049809203a2004c4ab00110e2613b81e680f3169c03cc04100f1081619e82048673131c2114309861a0c2604582f485bb2a8c539420f85ba083e02a820e84ab2bbc12ac59f04a907de0bb81f7842207da0b0c6dd02c31ba40b041478612051e094838880a7051c029cd1500a70494029c12700a733c4029cb431a2d00460088052837306e45784327864e2b9a167c93f0859006600c82cf802a089a14cc08b05332a2c20e41e595d207961fa83d8831f2a9414c40658b3a0b7a031c06500c5016e5d58a7280972b9c025c2cf031d00be025802f805e097a01ec05b007b00f412f415395c2054e0208338829f053c0a9c15303cb053413341e383ca078e0f182f481b7021406d42298b4e08a2065c827051102fe05f80cb81960c121b8c4e706e313a41b8c5ff08dd0dbe2dd836f8b8a0de21a9c33d06a7234c2234317954a29ea099c141026712640994311862204aa035caef00d70374035c31700d5091e06e824784ce091a134ce8b042d06560ca826985ba09a21a4c65d15d10ce6570833988220ce60d2810686030c0457741b98b9206e20e4cae10393123c02340538392014a0a5cd430297) (ReplayFast.packedGroup 6 0x10406dc05f01b708dc06dc0d701b7097410a403781e600de064803795e200de0e7803781b600de1748037801200de03f8037809e00de050803783ca00de1fa8037891a00de06b80378ca200de0f08037832a00de0738037855e00de4238037806e0a2a06dcaf101b72b9c06dc3f101b7066406dc4b701b70e9c06dc1d501b707a406dc0e301b7123406dc08501b7036c0efc28709390666578819987e2066632881998cb20666064819985aa0666158819983be066602781998b4e0666020819983420666083819980c206660ab8430811b02a40464149891e05267178149898605261bd8236806f123c01bc5c9006f103c01bc59d006f0c6c01bc03702930ef40a4c4f3029313e40a4c499029311440a4c1490333066418c427b884e09ea038c2e500e301c41a0406d94ae01b6071806d8d8601b612e806c8143028457341b3867e06ce4e181b3848e06ce256841281e70cdc079ca8b01e724a4079c0c901e72bc4079c2b101e70fc4079c65901e71944079c1c701e70bec079c24501e712dc079c5c901e718d4079c04f01e70104079c29701e7067c079c10701e7035c079c15701e706442a1408d9c320236022808d8a02023621f808d811a03ca00cce19003300640d9c405036503ce1c080f2853f2a2c22a429d86ba0a76054829c807b134401ec35500790a762808207843e081e7368207865e081e2298207830a081e0bd820789f6081a141c43b042503ce1c280f284b70614141418386a6060a079c29d01e70614079c29f01e5081e73a82078876084a0d9c045036713ec0d9c01d036702740d9403d864200f6103803c8307060c12dc20904b5070e44d81c2800b34e4002cd51000b0edc002ce19000b2b9c002cae5000b001415bc405056d084e28e8213872a084e14e8213842603ca113c167044d0ade27d82b7879e0ade1e982b7813a0ade0f88250850705ec0b14251808a094627d8251881602a20c1c183056d058e28e8163872a058e14e816382c6084e109825186420946128828388860a0a14fc29f04250ade14e82b786420d6a04dcd390137026c572429f89a20c82113c0a3044f119c142409b8876026e113809a8433086414f410f821e0a7a0afc0c302bd024672b809084eb13b427d426995d609a64e7836882a309d40a8c3f905e1026e736809b8876026e134809b9d02026e741809b88c2026e15b809b932e026e00181508123024404dc09b011d011670c80448123395c048caed012310ec048c091011f3864047c3f315d5023610f8274810f023c043c08d010d0866139821984320f1a087c367021f043c1a542519e020942103ceff040d0c8677f8250853b3c1c14e415b82b60c82178c2f10641086e10d832084eb0bc41b940cd84ea03320aac15515c90d3e1da82a084eb04bc1a7416f82de0b62089c1670227044c16c426183a20986282827484632bb4118ca9104c108862e1822187a20882115cd150457345c115c22b0461060670c818183020f162178150861b2a2c1e24147828e0c321b2c23d06c90ce6553844884eb3bdc13acef904eb0ffc13a412f825e0f1a0c5c27108e50286174809e809b0d64026c5a7009b0704026c3a3009b090c0e3402195ce008605580218c6600861ed80218042013625f804d86660136050804d81ba01361f1804d896e0136026818b8356062e29982e6802f006c00bc0170317062c19c40a186fe028604c80a088d72bc4235c5c908d7073c235c4c70229027e04f8ae688cf09c4260445593ce122a229ce6d08a7087c1f34449889229ca02dc93500b72a9c02dc05b07d911362e382de889711cc1f3419581560656319819488932eac53c416582ca356218aca89062909060548241846a0602066c241019b0b4c066c235019b33c4066428b85162bba193cae7064f1bbc193c843064d096e12d8aee8887082476a443f843e0ad221cce6d07cd08862a482218b56088221bcaf1086f131c0de400b824a002a076c0ed0309089e1fe82268817007427042859c320a16575828582ce0a161e6828581460a161cb828589820a1600f8284808b0114730440194ae10063ae8200844f118411341519c0a05421f9c43b07e709a41f9c3fd07e7140c15b43c784e60f1a1a2c93d06890fb649a83ed954e29e21e2caa707890db6553836c87bf0a7c22a43c5924629e21ddca8b07772a9421b43a1810a075a03cc3f506c900f610980f2805f00bc01ec03d00f1055671781559c62055648b8154871b209c19641558a3605560aa824a8367000c0d9438b849613c2172caf105cb165c172411f8e22047a066c0cd09810cde19b838b89b62bc219bcae9066f2bc419bc1cf066f197419bc5c9022904de287813781e204da0aac1b7066d02f625c80bd82aa02f2076c0ed07cd0cde4208336854f2bb4153c31b054f123c153406b95de01ae2da806a8433086420043759cea0dd604b84fa825f0864097435b8426058a1a9cedb06a50b6670282d88307060c1c6435588f60e321a9c47b1de10d4673d8e8e864339e41ba42ad9cf23a3a005c00b06a10a7679882ac840f3cc410342139e62084a043c087081502961f980a480db0c84036424f8c6a093a026c04d15cd03d632880f480cb019457840cd82ca0332112c355044905960b2829c825f04bc1e242dd84360dca162c5b507bd09d62af8275949209d62b08274854f)))) (q (q (q (ReplayFast.packedGroup 6 0x15625680558932015602a805981e201660688059867a01661a380598a7601661e4805983220166040810280ab0fa402ac2b100ab043416b400b95e2002e577800b8016015632f8055898e0c4a005caef00172bc4005c59d00173b5c005cd3900170cdc005c00100172bb4005ca8b0017395c005c1cf001735f4005ce950017131c005c1bd00173864005c05900171964005c65100170fb4005c009001739b4005cee700171724005c20900173814005c2e700170d8c005c35f00170324005c00b00ab000402acaed00ab2bc402ac1cf00ab2bbc02ac33700ab2a2c02ac4c700ab06f402acaeb00ab016402ac59d00ab002402ac5c900ab0b9c02ac26300ab032402ac35f00ab0d8c02ac3ed00ab24a402ac2fb00ab18d402ace0500ab082402acee700ab2a6c02acaa100ab39b402ac65100ab386402ace9500ab057402aced700ab34e402ace5700ab35f402ac40900ab055402ac36b00ab018c02ac2c700ab0e0402ac2b100ab00f402ac18500ab0f9c02ac39700ab0f3402ac16700ab019c02ac0790521002e678800b8976002e114800b8376002e158800b8082002e093800b82f2002e0ba800b81ae002e092800b8016015602a806b852201ae0b3806b82de01ae1e6806b858e01ae1c0806b807a01ae0c2806b87ce01ae1cb806b9c5e01ae04b806b813a01ae1bb806b82b201ae175832a80cf09cc0924063802e018e74080639d06018e239806389aa018e165806388ca018e24180638442018e1548063929206ca02cc46b15dd015606783648097031c024c92900932a24024c49b00930d14024c9ef04f500fe0ee8af0806f24d419c4031847600c61fa80318356108a004c9290529000657880018192000616a8001800200261e18009856200260e78009801200c611d8031847a00c624780318b4e00c60208031835600c611b83ae80130004004c2b1001300dc004c0f300132bc4004c1cf00130cdc004cae700130c54004caef001307cc004c1f70013167c004c1c500130bf4004c2170013123c004c1bb0415000601b8001800200265788009801200c619b8031819200c603f803187aa00c625b8031891e00c6027804880232a2422a40098002002601b8009866e00265738009862a002657780098eba002649a8009848a00265428009950600260048011866e004601b801187aa004625b801195ce004618a801195de00465788011839e06f2004caeb001309a4004ca570013273c004c1c30013234c004c1b100130764004c7c900132224004c31f0013068c004c31d0013098c004c3e500130c6c0954001806e000616a800195e2000619b80018002002618a800993ce0026544800995ce0026055800980fe00260088009891e00260278009807e002600480318ae200c62c1803195d600c652b8031862a00c65738031951200c64f380318e9200c61068031848a00c60df803194f600c61f08031927e00c60f48031953a00c60318031899600c6361803180da00c606b8031814a00c622b8031861e00c61c8803185ee00c648b8031922600c2004caf10013013c004c07f00130024025c0c900970b54025c1cf009707b4025c25700970794025c07300970264025c3e100970acc025c2af00e100fe578803f866e00fe064803f806e00fe000803f862a00fe573803f809e00fe03f803f891e0122018c1b70865004601b8011866e00460008011862a0046573801181560046578801180120046064801185aa00460e780118ba2004602a80118952004609c8011802200c6247803186b200c6018803f8ca200fe2b8803f877e00fe0d2803f831200fe107803f80ce00fe10e803f8c420de2018caf100630d64018c1cf006300c401fc2d5007f032401fc055007f02ac01fc4a9007f04e401fc13f007f002401fc257007f079401fc2e5007f0acc01fc0b100e9004616a80118192004602a8011806e004619b80118002004618a801195ce004605580118952004609c80118282004609f801195e200462e8801180fe00460048011839e0046018801186b200461128011802200fe1fa803f85be00fe025803f8c4209ba000caf100032bbc000c001007f01fc01fc03f00b32dbc02cc217059900fe578803f807e01665778059839e06f2000caef00032bc4000c03f0003000402cc03700b30cdc02ccae700b30164035c4b700d7134c035c31700d7123c035c3a1002101665778059807e01665788059839e06f201fcaef007f2bc401fc03f00b301fc02cc05900d72dbc035c217059901665788059807e016603f8059819201662478059809e01260e78049852e01261fa804981ae012604f804983c201260ca804981ce012615d8049908e01260bc80498652012614480498116075a01fcaef007f00dc01fc337007f083401fcaf1007f2b9c01fc03f009312dc024c3170093063c024c0e300930b34024c085058500fe577803f863600fe578803f8b3a00fe027803f891e00fe573803f806e00fe552803f95d600fe52b803f819200fe16a803f839e00fe2e4803f852e00fe173803f84c600fe158803f84aa00fe020803f870e00fe11b803f84fe00fe181803f809200fe035803f83fe00fe0e2803f80b20ea201bcaf1006f03cc01bc0c9006f0b5401bc037007f0f0c01fc2b1007f032401fc1cf007f01a401fc48f007f013c01fc471007f0a5c01fc03f01b7) (ReplayFast.packedGroup 6 0xd9c014ca8b0053395c014ce9500530a34014c3a3005334e4014c05f005306ac014c3b7005300a402ac4c100ab028c02ac21b00ab05e402ac14300ab2bb402ac92900ab340c02acc6f00ab078c02ac10300ab025c02ac39b00ab04ec02ac0b302f9010e064804380ee010e041804395e2010e0e080438562010e034804382ba010e6be80438002010e681804398fe010e08780438522010e0b3804385b2010e57380438582010e6a780439cda010e1b380439cae010e57680439d2a010e57780439dae010e10480439a72010e1db80438982010e05180438436010e02180558cb20156328805580a201560fd80559dce0152021c1bb00872bc4021c4c700870704021c04100870ac4021c0c900870a34021c3a300870454021c07b0087010c04dc02901370df4098408395e2020e32e807880ef35f403bc09b00ef020c03b408f95da023e223808f9dce023e3a4808f9c32023e575808f9252023e545808f9cae023e74a808f87ce023e0c2808f82f6023e109808f8876023e73a808f802e023e76a808f9406023e047809f8dc2027e421809f816a027e702809f902a027e4e4809f880a027e43f8274811f3864047caeb011f395c047c445011f13ec047ce050809020e576808395ce020e22380839dce020e000808382ba020e681808398fe020e08780838522020e0b3808385b2020e16080839a9e020e736808386ce020e0a180839516020e72b80839d2a020e69c80838812020e1db808398de020e260808385c2020e1a780838146020e05480838436020e02280839cea020e1a88083830a020e0bd80838426020e702808e80ef026c03bcd7d00ef2bbc03bc20900ef3b5c03bc15d00ef000403bcd0300ef31fc03bc10f00ef0a4403bc16700ef0b6403bcae700ef0b0403bcd4f00ef386403bc36700ef2bb403bce5700ef3a5403bcd3900ef0edc03bc4c100ef028c03bc35d00ef027c03bced700ef3a5403bce6d00ef057403bc00100ef340c03bcc7f00ef043c03bc29100ef059c03bc2d900ef395c03bcae700ef0b0403bc36700ef353c03bcd3900ef0edc03bc4c100ef028c03bc21b00ef0e0403bcaed00ef2a2c03bce1900ef2bac03bc0c900ef050c03bc92900ef2bc403bcaa500ef0c5c03bc2fb00ef288403bc27900ef31bc03bc2e100ef0d3c03bc0a900ef0ac403bc1c100ef140403bc04500ef07bc03bc077010739d4041c40101070614041c6bf0107020c0c1409f9dce027e00a809f9c0a101204dc0c901372bc404dc65d00f1025e69c80979cda025e72b809795da025e09a8097808a025e73a809786a2025e04d825a80f32bc403cc1c100f30dc403c405181920146578805180a2025e57880978776025e0048097896e01e2028cae700a308fc004400d80a20032045caed01170434045c2f301170e6c11840819aa2020669c83b680ff070403fc65d00ff01e403fc0cf024501e632e80f8802b005403cc09700d501de72b807795da01de1f38077855a01de1ba80b680e3340c038c071048101b6578806d9afa01b60b3806d9a7201b61e6806d82be01b2039cc7f00e70d9c039cd0300e70b84039407595de01d676b80758412005a039c16500e71034215407182860a82033cae700cf1d44033c0c900cd00560a880159cda00560358015802e005600a80ec80db3b9c036c2ab00db0824036c06b00db3864202406b9cda01ae197806b82b601ae00b806b830a01ae229806b855a01ae72b84fc80cf2104033c2b105fd018e7368063843e13d2027c363009f0d7c027c0c9009f0fd41e1400b857a0122000caf10003002c000c001009f013c0504001866e0006000806380122bb202dc01f00b709c402dc44b03090166163805480af39d402bc38100af0614141405587ce00f60c28017870200f2005c33700170004005caed00172bc4005c1cf0017002c00bc01700ab197c02ac2a506ad005e0058017866e005e000801795da005e545801795e2005e0e780179252005e02d801780aa005e17d8017874e005e31a801780b2005e06480178016005e000801795da005e6378017866e005e69c8017862a005e578801780b6005e03380179516005e20480179252005e02a801785f6005e54d80179542005e1d38017802e015e76a80579cda015e0ae80579dce015e74a80578582015e72b80579afa015e70280578562015e02680578372015e57580579c32015e1b1805786be015e025805782aa015e63f805786d6015e0a18057836a015e097805787ea015e0a580579a9e015e0b38057876e015e26080578146015e20280578436015e27d80578702015a02cc22900b30ac402cc04100b3013402cc1b900b3084402cc47100b32bac02cc26300b3012c02cc0c900b30b5402cc1b500b3017c02cc1ab00b3029c02cc02b00b300b402cc16b00ed015e73a8057855a015e0c280578426015e01e80578876015e1fe809480ab2bc402ac1cf00ab172402ac11500ab000402acaed00ab24a41d34017866e005e5788017839e005e0058017862a005e2e480178002005e57680179252005e5458017898e005e2358017886e005e01f8017802e015632c80558936015617d805595d60156131805586c601561af8055940a015631a80559542015629080558192015612680558096015616a8055834a01560d98055848e0156074805593920156209805580ae)) (q (ReplayFast.packedGroup 6 0x2b9a014c30d15cd006615a801985ba00f2008caed0023007c008c2bf00233864008caeb00230004008cd03002331fc008c10f00230d9c008c0c9002324a4008ca8b0023395c008caf1002335f4008ce9500230b4c008c011003334e400cc14b0033044c00cc167003300a400cc043003331bc00cc2e10033030c00cc15f0033028c00cc2dd00330a7c00ccee70033017c00cc30d0033381400ccd5100330064033c2b500cf0614033c17b00cf084c033c43b00cf0ae4033c26100cf0ac4033c04100cf005c033ced500cf071c033c2fb00cf280c033c9730611017e578805f8022017e0648232808700a4021c001008731fc021c3670087340c021c10f008735f4021c011008734e4021c14b0087044c021caed0087007c021c2bf0087050c021ce5700873a54021c00900870c34021ce0500873b9c021cd5100870edc021c22700870b74021c07500870614021c2b500870064021cc6f08d100a65788029802200a632e802987060ac2008c15d002335f4008c0010023340c008cc7f0023043c008c2910023059c008c2d900232b9c008caed002324a4008ca8b00232bc4008c01f00232a9c008c2fb00230c9c008c2c10023353c008c2bf00233864008c3670023050c008ce5700233a54008cd3900230edc008c4c10023028c008c2dd00230044014caed0053007c014cae7005324a4014ca8b00532bc4014caa700530bec014c0c900f100466378011854200460548011808a00460148011856a00460088043830a010e0bd80439dce010e0b180438876010e15c80439c0a010e0e0804389e2010e033824a80533b5c014c38100532bb4014cae700530db4014c92900532a2c014caf100532a9c014c2fb00530c9c014c2bf00533864014ce5700530114014c2b500530614014c07500533b9c014c18300532884014c43b00533814014c27900530e2c15c401f8002007e681801f98fe007e087801f86ce007e064801f8286007e576801f9252007e545801f9cae007e578801f9afa007e74a801f9cda007e014801f85a2007e055801f9a72007e099801f8296007e089801f82ce007e02f801f9afa007e000801f9a06007e63f801f821e007e1b3801f95e2007e014801f9a72007e0a5801f82ce007e089801f8156007e064801f85a2007e099801f9cda007e72b801f85a6007e021801f803e01b6637806d85c201b60af806d814601b610d806d80da01ce5a080738cb201ce328807380e601de57880778ca201de32c80778e9201de064807795da01de4948077951601de203807786ae01de17d8077954201de54d8077904e01de065807788be01de1588077910201de0868077827601de09f8077817a01de09b808e80e73544039c50500e70b44039caed00e724a4039ce5700e72bc4039cd7d00e73a54039c05100e7013c039cee700e70e9c039c41d00e716ec039c1f100e702a4039c04500e739d4039c35100e70614039c17b00e7084c039ce05012101b6578806d805201b6064823280bf33c402fc2b100bf010402fc5a700bf070402fc23300bf08fc02fc3c300bf0f2c02fc06900bf07d402fc44100bf196402fc65100bf05d402fc17900bf014402fc04f00bf0bec02fc3a700bf0b1c02fcee700bf107402fc5bb00bf07c402fc05500bf028c02fc3e700bf061402fc17b00bf084c02fc43b00bf39d402fc04500bf02a402fcc6f00bf3b9c02fcaf100bf08fc02fc07500bf0ac402fc0ab00bf032402fc2d100bf04cc02fcd3900bf050c02fcc7f00bf000402fcd0300bf076c02fc07100bf074402fc22b00bf354402fc01700bf096402fc82700bf3b5402fc3f700bf0cac02fc333034d015669c805598de033200fcc6f003f007c02ac05500bf3b5c02fcaef00bf010c02fc00100bf0b4c02fcd7d00bf340c02fcc7f00bf043c02fc36700bf2bc402fcd3900bf052c02fc11300bf386402fcaeb00bf2bb402fc92900bf2a2c02fce9500bf102402fc2fb00bf002402fcaa100bf2a6c02fc15500bf31bc02fc2e100bf3814036401f9aa2007e021801f8002007e169801f9afa007e681801f98fe007e087801f86ce007e014801f9a72007e0a5801f82ce007e089801f9cda007e70c801f8286007e72b801f95da007e74a801f85c2007e1a7801f82be007e051801f86ba007e10d801f803e017e7738050803f2bbc00fc209003f3b5c00fce6d003f005400fc075003f140400fc185003f02a400fc3e7003f007c0c5405595e201560148055819208ca021c02900870324021caf100871974021c20308b100a67368029800200a6681802998fe00a60878029819200a60a1802995da00a649480299cae00a657880299afa00a60ae80299d2a00a657380299a9e00a61488029858200a60b3802985b200a603b8029856200a602080298b4e00a60e0802983ea00a60418029808600a620c80299dce00a601480558cb20156328805582ea01566378055858e0156039805589820156051805587ce01560c2805582f6015610980558876015673a8055808a015605480559a720a82014caed00530324014c0770053020c014cae7005324a4014c04300531064014cee700532bc4014c5a700530104014c44100530704014c2b1005307d4014c0010053340c014cc7f005333c4014c15d005335f4014c10f00530a44014c16700530b64014c2c10053353c014ce6d0053) (ReplayFast.packedGroup 6 0x5c005c2bf07b9001e00880078002001e002800795da001e49480079516001e72b800795e2001e6be800782ba001e74a80079a06001e57580079c32001e362800793ae001e00f80078692001e5a080078cb2001e3288007878e001e00c80078096001e1ef800782ce001e16c8007807a001e131800791da001e47780079c0a001e25e800793de001e4f38007873a001e17d80078c66001e0058007884e001e773800781ca001e08f800782c2001e36f80079cda001e21e80078202001e0568007938e001e4e4800785a2001e1358007800e00be575802f93ae00be362802f95e200be2ce802f807e00be501802f940200be4fe802f845a00be140802f817e00be06a802f882a00be0178043913e010e445804385f2010e1918043863a010e1c78310805f08b4017c0bf005f16ec017c201005f03ec017c25f005f0cb4017c0bb005f113c017c277005f09b4017c12d005f1094017c45d005f129407740079daa001e003802f9aa200be07d802f9a7200be196802f817600be1db802f831a00be0178043844e010e2398043812a0162003c043000f2bb4003c4bd000f12dc003cd7d000f0004003c3c7000f340c003c3df000f059c003ce05000f0f34003c263000f395c003caf1000f3a54003c22d000f2964003ca53000f23cc003c2df000f09f4003ce31000f165c003c081000f1304003c397000f001c024c4050093086c024c3e7009313ec02b40438e42080201ec005007b2bac01ec9d7007b2bb401ec01f007b2bc401ec349007b006401ec1cd00910066002801995d600664eb801995da006600f801995e200661a48019800200663628019802200664948019951600666be801995de00662ce8019807a0066131801991da006625e8019896e0066004801985f6006616f8019845a006602680198086006615e80199532006654f8019899600661dc801981720066117801988c6006612480198fc200663ed8019835e00660d68019818a006611c80198dc2006620a8019918a0062021c00100870f1c021cd0300870f7c021c16700873544021caef00872bc4021c59d0087098c021c4b700870b7c021c22d00873b9c021caeb00872bb4021ca8b00870154021c04300b71c8408f40439c32010e57580439c0a010e1e6804382ba010e16c804395e2010e57780438b3a010e1318043896e010e16f8043845a010e476804395da010e54580439cae010e74a80438002010e26580438772010e39e80438172010e12480438fb6010e3d080438766010e69c80438496010e1db8043872e010a02ac8ed00ab1b1402ac20100ab02e402ac4cb00ab07e402ac6df00ab27e402ac14505c500f6578803d95de00f62ce803d800200f6681803d800a00f6575803d93ae00f6576803d803e00f610c803d878e00f61a4803d802200f6494803d951600f672b803d9afa00f674a803d819200f64e1803d9c0a00f61cd803d807a0156773805585a2015669c8055829601560b380558226015602a805b8002016e002805b95d6016e576805b803e016e578805b8022016e168805b95de016e263805b8b3a016e362805b9252016e545805b9132016e17d805b905e016e100805b845a016e02782de80ab354402ac3b700ab089c02ac04300ab0ac402ac04100ab013c02ac2eb00ab051c02ac97305f5013644c804d905e0802021caef00870824021ced70087395c021caed008739b4021c0150087086c021c4c10087016c03a403d95d600f64eb803d839a00f6106803d882209ea00fc011003f0b4400fcaf1003f070400fc3a3003f0c2c0f6401981820c12008caed0023004400cc019003f2b9c00fc005003f2bb400fcaf1003f2bac00fc01f007b0d24025401f8192007e573801f95da007e002801f8032007e007801f95d6007e063801f8996007e4eb801f95e2007e576801f9252007e158801f8082007e20d801f823a007e045801f85e6007e213843480332bbc00cc0650033032400cc08300332bbc00cc0050033000400ccae70033226400ccaeb00331b1400cc4010033082400ccee700333b5c00cc2c10033353c00ccaed00332a2c00ccd7d0033057400cce950033340c00cc3ed00330f1c00cc21900330a4400cc16700330b6400cce050033005400cc4c1003334e41db40159c3200561e680159cae00565768015814600562028014800b2bb4002c005002324a4008ca8b00230134578400580020016681800598fe0016087800586ce001606480058286001657680059cae001657880059afa001674a800595d6001670c8005803e001615f8005802200166788005856200160e08005810600161e5800580d2001600c8005853e001677380058052001611980059a72001632c80058ca200160a5800582260016186800582ce001602a80059c0a00166a88005800a00f6051803d856a00f616e803d830a00f60bd803d98de00f6109803d80e200f621d803d857200f61d8818080332bc400cc0110033000400ccd03003331fc00cccf100330f2c00cc0c90033020c00ccaed0033007c00cc2bf0033043c00cc3670033050c00cce57003335f400cce9500332bbc00cced70033082400ccd390033052c00cc1130033059c00cc03d003308cc00cc6590033194400cc00900330c3400cc0550033381400ccee70033001400cc0a3003100f6064803d810600f6545803d87da))) (q (q (ReplayFast.packedGroup 6 0x6ac008c171002307f4008c4d90023009c008c2670023144c008c60f00230dbc08340098c1e0dba002c0c9000b2bbc002c003000b123c002c041000b0e7c002caf1000b03d4002c31b000b0704002c2b1000b131c002c115000b1714002caef000b169c002c041000b0014004c2f30013053c176400795e2001e0e080078b4e001e54580079252001e003800986b20026121800989360026003800995e200261ac83a2800f001c004c04100130ac4004c0030013123c004caf100132bac004c0090023004400ac349002b012c00acae7002b005400bc349002f012c00bcae7002f275c00bc929002f2a2c00bc1c1002f169c00bc041002f0ac400bc48f002f098c00bc363002f0d7c00bc57d002f160c00bc0c9002f0cfc00bc335002f02bc00bc3f5002f072400bc2f5002f068400bc955002f1c5400bc45b002f05b400bc41f002f017400bc39d002f03fc00bc387002f29cc00bc173002f081400bc4c5049d00561988015861e005620f8015806a005617a801581fa00561fa801585260056132801582da00560c9801580460056319803880230324008caf100230024008c2b10023000c008c0410023120420d400b95e2002e041800b8466002e18a8ae6801324a4004ca8b00132bc4004c1c10013169c004c04100130ac4004c0030013123c004c0c9001308dc004c08300130bac004c00900171964005c65100170054005c05100172bc4005c65100171964005c0c90017020c005c92900172a2c005c04100170ac4005c0030017123c005c57d0017160c005c00b00232b9c008c30d00230bec008c40300230bcc008c19f002318d4008c4290023055c008c1ab002300440d24015802a005e57880178ca2005e32c80178192005e49480179516005e0e080178b4e005e02080178562005e2478017861a005e17d8017874e005e24e80178806005e17980178c6a005e16f80178842005e20b80178852005e0ab801786de005e0a980178532079a00acae7002b0e9c00ac633002b0b7c00ac015002f010400bc48f002f0cb400bc49d002f0bcc00bc421002f105c00bc157002f0e241b7401580d2005616481f48013000c004c48f00130104004c2b100130324004c2eb0013020c004c0010013340c004cc7f0013043c004c367001308dc004ce1900132bac004c00700132a2c004caf100130704004c5a7001335f4004c15d00133a54004c0e1001308cc004c42d00132b9c004cd4f0013059c004c2c100130c54004c2d900133b9c004c3a300130d8c004cd3900130edc004c4c100130d74004c009002b032400acaf1002b0e8c00ac1c1002b000c00ac48f002b0ac400ac041002b08dc00ac5a7002b0c6c00ac4c7002b127400ac03b002b001400ac421002b099c18340099daa002600a800985460026085800992520026578800985b600261968009881200263cb80098f42002624e8009880600261798009833e00260908009882e002608d8009822200262468009903a002640f80098686002608a8009939e002600483ea802b33c400ac069002b110400ac029002b0f2c00ac149002b05e400ac32b002b210c00ac17d002b025400ac505002b0d340354011830e07aa005c2d1009d002611683d8800f000c003caef000f2bc4003c041000f0ac4003c48f000f0e7c003caef000f131c003c49d000f2bbc003c31b000f169c003c085000f1084003c301035500161af8005808200160d58005805611ba001c003000b2bc4002c5a7000b0704002caed000b24a4002c005000f0d64003c243000f0e94003caf1000f19740084005800600160038005800a0026576800992520026004800b95e2002e32e800b819201e2004c3a500132bb4004caeb0013275c004caf100130704004c5a700130104004c2b1001307d4004c069001327bc004c9ed001309ec004c42700130cd4004c1010013098c004c2c9001303240234003800e000e57780038376000e00b80038562000e57880038382000e03480038b4e000e678800395da000e49480039516000e6be800382ba000e000800380060026075800989860026004800b86b2002e0cd800b8732002e05a800b825204aa004cd03001334e4004c05300133864004c36b00130f1c004c1690013052c004c16700132bb4004ce9500130024005cee700173814005c3cd0015000e003800395de000e0dd8003802e000e00080038562000e57880038382000e03480039afa000e03280039a06000e69c800380a6000e6788003878e000e0b480038296000e089800382ce000e70c800395d6000e76b800395de000e72b800395da000e74a80038012000e77380038412000e7028003879a000e0058003803a000e04e8003888a000e001801581be00561fe8015818600560af8015850a005600a8019880a006616e8019861a006603a80199aa200660c2801984a20ad2005caef00170824005ced70017395c005caed0017002c00cc3970033101400cc15f00330fbc00cc3fb003308d400cc0b70033130400cc2dd00330edc00cc0750033354400cc18500330c3421c401795e2005e267807e800f2bb4003caf1000f169c003c007002f0d6400bc929002f005c00cc34900332d0400cc24303a5005e5788017800e005e1ac83a28017395c005c3970017002c576401195e200460e0801186e2024a005c151001713ec005c06b0017) (ReplayFast.packedGroup 6 0x36121800d86920036006800f801e004657380118992004611e803080130104004c48f00132bbc004c00900230b14008c01b00230224008c2a700230534084400f806e003e147800f8016003e31a800f814e0cea005caf100171234226400995de002618d8009858a00260cd800982ee00260fe800984460026037800985de0f02000c0c90003004c000c00100130024005caf100170104005c2b10017000c005c4c90017002c007c119020d002e11d800b847a002e0e0800b8082002e14b847e80132bac004c0010013004c004c00b00132bc4004c00500130d24004c1c10013169c004c04100130ac4004c00300132b9c004c34500130024007c069001f07d4007c5a7001f0104007c2b1001f123c007c237059100260078009803200260ce8009859e132a000c01300032bc4000c1c10003169c000c04100030ac4000c0030003123c000c23700030074000c00b0003004c000cd7d0003000c000c00700033964000c00500032bc4000c3490003123c000c2b100030104000c23700030054000cee70003005c000c00900033544000c63300031944000c6590003007c000c93500030e9c000caf10003169c000c2df000316ec000c0010023340c008cc7f0023043c008c367002334e4008c14b0023059c008c1130023123c008c2b100230104008c2370023050c008ca8900233864008ce95002331bc008c2f300230674008c2e100230334008c141002304fc008c36f00230cb4008c35d0023028c008c1f1002309dc008c01100433b54010c31b00430b14010c60f0043021c010c1cb0049007e578801f8992007e319801f8476007e11e801f85a2007e001801f891e007e158801f8082007e544801f8382007e2d3801f852e007e055801f88fe007e578801f85e6007e0ce801f822e007e196801f831a008200ec069003b0b240fa4009800a00265788009899200263198009800600262478009856200260208009846e002600a8009951200261a48009838200262d38009806e002612c8009852e0026004801d81c60076019801d803a007e544801f801e007e0f4801f833a007e1c68448803b01a400ec17f003b007400fc0dd003f0e4c00fc93f003f0ccc00fc07d003f0e9c29f40178002005e681801798fe005e087801786ce005e24780178562005e0208017846e005e54480179c32005e57880178382005e2d3801782ba005e74a801795ce005e6a780178522005e1608017806e005e0b380179cda005e16c8017843e005e1638017803e005e5738017806e005e7368017843e005e0ae80179a06005e63f8017821e005e148801782ce005e16c8017858e005e16080179a9e005e1b38017891e005e0208017846e005e54480179c32005e575801785a6005e0ce8017802e008e19680239086111200fccf1003f01a400fc441003f0f2c00fc4c3003f05e400fcd39003f0edc00fc4c1003f0d7400fc207003f140400fc0a9003f141400fc17d003f06a41eb401d81c60076019801d873a007606e801d86fe007604c8428802f31bc00bc2e1002f34e400bc505002f057c14e4015951200565788015800a00561a48015838200561588015800600564f38015862a00561ea801595ce005626480158156005614b80158c6600561fa8015848a005604c801581c600560198015875600560f4801581ba005610680688027005c009c0150027002c009caf100270014009c34900270c54009c01315cd00565788015800a00562c180158afa00561b1801595e2005600280158ca2005632c80158b4e00560208015856200560018015891e005624080158342005600a83c280330cd400cc6c50033003c00cc3b90033067400cc4270033036400cc29b01ed005e578801786be005e1b180178016005e00280178692005e00380178006005e6be80178002005e681801798fe005e08780178012005e57380179a9e005e148801782ce005e72c8017806e005e10f80179cda005e0ae801785b2005e1638017862a005e77380178582005e000801786ce005e0a180179d2a005e69c8017876e005e26080178146005e2298017830a005e0cb80178426005e0318017808a005e054801798de0a8200ac061002b07ac00ac15705e5004e1b1801386be004e1fa84c88017001c005c0410017000c005c48f00172bbc005c39f00172bc4005c5a700172bbc005c31b0017094c005c48f00170ac4005c041001708dc005c36300170d7c005c00b0027004c00ac03b03fd002e1b1800b891e002e11b800b8356002e042800b8212002e09e800b84ba0eb2004c3f5099100165788005800a00261ac83a2800b0324002caf1000b0104002c2b1000b000c002c41b000b1204002c15d000b35f4002caf1000b08cc002c001000b340c002c1c1000b0014004c00b001334e4004c05300130a44004c16700130b64004cae700130b04004cee70013353c004c1050013020c004ce190013001c004ce5900130104004c2b10013000c004c48f00133a54004cc7f0013050c004c23700130d9c004c3b700131304004c35d0013028c004c009002b3b54008c36700230edc008c4c1002331bc008c03b00230a84008c4b901190026247800995e200260e08009808200261588009846e00261d180098b4e002618d800981ea00262638009822a00260088009810a002601680098212002600483248023)) (q (ReplayFast.packedGroup 1 0xd64001c003000b033c002c0d30015000e57880038002000e0e080038b4e000e1ac8003800600161588005800e001600280098cb2002632880098012) (ReplayFast.packedGroup 0 0xae500032b84000cae900030d84000caf10003169c000c0010007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408040008001000040480001000000000000080008020000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408040008001000040480001000000000000080008020000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408040008001000040480001000000000000080008020000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 77, 87, 103, 156, 175, 178, 186, 204, 219, 234, 243, 250] 0x408040008001000040480001000000000000080008020000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
