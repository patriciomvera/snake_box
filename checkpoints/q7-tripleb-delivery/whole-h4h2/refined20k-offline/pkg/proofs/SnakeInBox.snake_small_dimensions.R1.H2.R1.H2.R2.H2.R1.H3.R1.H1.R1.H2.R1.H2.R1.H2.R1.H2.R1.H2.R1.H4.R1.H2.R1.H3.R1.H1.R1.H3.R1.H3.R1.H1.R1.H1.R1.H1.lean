import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1568fc)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c437869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d19b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc35863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b23544c859)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1be17c2d857) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc2a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1c22844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1101b1) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d432863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021f43685d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b3)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10615d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x85)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646b859)) (.fork (leaf 0x15e27c4788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1578fe)) (leaf 0x1722dc54839)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d638c6586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x104151) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2cc52835) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x2bb)) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a31461845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844f891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63857)) (.fork (leaf 0x15a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4f01e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23646a859)) (.fork (leaf 0x19e27c4780f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d436865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee15c1b817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1622a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e6394718a3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x188f0a2ac)) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61d439833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11719b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1151d9)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc49833) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239464869)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c32829) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ae31c2b847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ee2dc53897) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b7)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10d197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x87)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc59893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xd219422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18c7112ae)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c4b857)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f460881)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea35462855)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba15429815) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bf)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2d857) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c48821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc4581300))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba35469855)) (.fork (leaf 0x102a03) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1161a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61b43584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10ea1b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22a452889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1887092ac)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11519b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x73066)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c32849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b5)) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae34c63857)) (.fork (leaf 0x15626c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744d81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e634c49853)) (.fork (leaf 0x106a0b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2944a835) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5583b)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18bf102ae)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de37c678c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3646b857)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635469853)) (.fork (leaf 0xee19c2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2402803004003004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1c5)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227448821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10d1a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c22844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2844e81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12222408809)) (.fork (leaf 0x1de2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x10f1a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5702e)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b232462889)) (.fork (leaf 0x1d61b435863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e638c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235464859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2cc51833) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1161f7)) (.fork (leaf 0x1722a452889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10e195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15787e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c63897)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0xe619431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x2102202402803004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19e334658c3)) (.fork (leaf 0xd618c2582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105145) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1181d9)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d459835) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d42a835) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca19431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10f1f5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b9)) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4c821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c456831) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e43a869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc588af) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x13625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18ff1862e)) (leaf 0x1f22e45b839)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0xee1a433847) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c69897)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1101e9)) (.fork (leaf 0x13e2744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1942a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x5)) (.fork (leaf 0x1622b45588d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1aa3144a855)) (.fork (leaf 0x102181) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x63e)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ea1d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844f821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c27847)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x101163) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(finish h)⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6a054)) (.fork (leaf 0x17a2b45288d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23646a859)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865)) (.fork (leaf 0x1e62dc59833) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c69857)) (.fork (leaf 0x13224444809) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc5a839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23b21e1c5a514da1d0a179c2f905e608f21e0c5f7167d0efe59d813909d6062a1d7c9a904c10e6e59e8af30fd10e5613a87af0d8e1afa1c9c13909210e4659b825900ea03321c4c259036609321c2c2750d8e1c4c35f4383834e09420c7c18f16750e06408837c86ff21144258b5086fb24a4491826086f7168c49488f086f310ec28a43778cce2cda1b9c99f06e50d9e1b3836904790dd60e7897706e7268c13043718cd62cda1b7c0f101e609021b6cb930fa90d6649f8943047d0cee285836506c608f20e7cb3f12e6073c4bb433986720cec1204357a01e407a164c2c91c750d561648e3886a70b2471b4351859238d21a7c2c91c650a6614c8d4a869b0a646a4434b8532351a1a4c2991a890d1e14c8d42854b0a9469e4345854a34ea1a1c2a51a710cd61528d3686670a9469a42a985523472195c2a91a350c7e1548d18862f0aa468b431385523452185c00b1a190ade15b8cba86030adc65c42f7856e32da177c2b7196904060808c9485570aac64242ed8556320a157c2af18ed0a7e1578c748537319c14d829f18b10bae14d8c5485d32cd437442e7966a184a15fcb2f057d0b9656e85f30fa90b8e59c809b05c310b407242db9296107c1f142d786be08f2166c6990d362d42165c0e716710b2671780011c610b1649c893b16a1062e0c58b3a805f2ce4072802f01d10af64fd89fd047d0aee3a48bc90e8d0ae66468c8f056717d459f409f8c22027c59e42a99a2209d468942a59a6234cc09dcb3b02762d0a150cd4d1a9e0a760b08b3a853334fc1458d40852b33f467d8cd116f6334a005ccbf00160a8c15b8cf7052a32ac65d8ccb00160adc0808cf7052a33e466f8ce119a2334c6638cb90572329a14acce919ce32745bb8c9e80170aec15e82b7197a0a8c65782b319360aac64582a905320a7415082a5052a002c80e901b1835002e0058c28852b0a5461b42a5854a3102150c2a1189d0a7614e8c5e85330a6463742a9855231f215eccbf199d0aee15b82a30202338c6728cd119a632fc6658cbb195a0ae664a8c8d16de323a14dc29b1886099c622429b8536311a15bccb1050e32ca151c10105663262080c2b705720a8c14f829b18d231ac6318c5718b2314c623810118890ae61578c78856f0aac64342b385660abc1548c7a85670aac64442af98e2000c63942ab98fe09ac64042a985320a8c6364299853a0a6462e429d85420a7462642a1854a0a8461f42a5854a0aa480d901918310aa60058c26854b0a5461a42a385320a7c62d4299853a0a64625429d85420a7461e42a185420a8c80c9017182d0a8e0058c2485430a54619429f85320a6c6244299853a0a6461d429d853a0a7c80b901518290a7e0058c22853b0a54618429b853230e414d829d20264044608429d8016307a14dc29518590a6614c829b202a404c609429b8016308214ccc2f052b2ccc615400b965e3072004c009178e002a149c009178a002a148c0091786002a147c0091782002a146c009176e002a003c0091732002a002c00516c2001a145c00516be001a143c00516ba001a001c00516b6001a000c00116b2000a13ac00116ae000a135c00116aa000a133c00116a6000a130cb3516622d32120cb33165e2d2a11fcb31166a2d2211ecb2f16662d1a11dc00b165a0022118c00b16560022116cb25001508ae591800a844f2c74005420b9612002a104cb070015081e581800a840b2a3400541fd9516002a0fbc9eb001507d6461800683db230400341eb917e001a0efc8bd000d073e45d8006839b22e400341c39116000a0e0c887000506de4408002834321e400541998e06001a0c6c701000d062637f8006830b1bf4003417d8df6001a0b5c6f9000d05a637b800682ab1bd400341538de6001a0a8c6f1000d053e35d8002829b1ae4001414b8d6a000a0a4c62b000d051e3148006828b189c00341438c4a001a0a0c623000d04fe3108006827b187c003412b8c3a001a094c61b000d049e30c8006824b1754001411d8ba6000a08cc5cf000d045e2e68006822b172c00341138b92001a088c5c7000d043e2e28006821b170400341098b7e001a081c5bd000d04062c5800281fb001c2c4800481c7001c2c3800481c3001c2c2800481b7001c2c1800481b3001c2c0800481af001c2bf800481ab000c2bd8000819f000c2bc8000818b000c2bb80008187000c2ba80008177000c2b98000816f000c2b88000816b158400440b38ab20022058c555001102be2808008815b10d400440ab85de0012054c2eb0009029e1738004814b0b9400240a385c60012050c2e10009022e152800081130a8c000408785420002042c29f0001020614e800080ff0a6c000407d851e002203cc155000901de0a9800480db0534002406b82960012034c1190001019e05b800480cb02d4002406381660012030c0b10009017e057800480bb02b4002405581560012028c0a900090136053800480930294002404380d60012020c065000900fe031800480630184002402f80be0012016c031000100ae0178000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cdc01c80dd006e141c59d854713ce00a420f841d1766146c59e8563108e21444278249036a15642ab86890c0619f43f7854f1016157a2b1cb371766146c20c85570bde2cfa2b0cb3d0fe2201c2af88c914fe156a0cac68d0f1e21fa0c7cb3b032a2e0c0c7455f919212242adc42911dd156659e8aeb15e210a446488ee8aaf0df446488ee8297053c0a54547967209e407645078a262cf401a8b37007200dc01485570a622cdc283885f13ce18cc20f8bb30a8e146c1be88c911dd155e20f8b388a0f2ecc28345558d921afa2a3c127027e1a0229dcfc7051e3f22290cb910491144e0208027004a13145a1442784e2109a27dcb43098b2cec09c8271032910be420842e89772bac04fcaf10851027604e809f1671118e7678ee4880f3d141468f4681bf3fa420340dd81ba2d1406f802908c5039e59c827901cd118e1ae83e287f30d741f143bf8896142a107c7f31679037601280270082037459d827d032a063c5c18b4281bb00940148027006a00e4020803f006e037c28980dd07f200a401a8b37006e037c20b8267004a009c01c8041007e2cec289800f167e0efc1078b3d08c617a42f78b4314da13ac1e381910a7608fc223813b057a1c4c36086be88c700940138041005200d401c803701be00fc28983bf041e027c29043f994da2cdc20b809f04ce277c464847711de0f8c4808361167e0f1c1fc820f08c617a415e845b047d118e1338b3d088e2cdc00684190a4e211c42782bd047e11640a78a5888b71c4c52c43f9908218cc58b8717091620da1dfcb37082e027c420843709f62cec13883bf1685037601b854714da00d459b8003004a00a40138039008200fc06f8b3b0a26027c06e845b082e2324477890308c6152429a84c506fa0fe42aa420f967609c40ca820f048d118e01b8a6d005200d459b8417007223244778923124a11dc0138003086e106428084bb108e214442782710492118c59e81b514ba2c4c1f1842906c22bac59f8acd1581151e01a8b37004a00a40138039008200fc01b80df1676144c04f80dd082e155c2a382711675151e2a38b37082e210427d84368a8f14842a485350a8e04ec0c884eb1685151e01b8039086629b42a34557967606540c78b83168514d659b85ef167d148659b8417167610644238851109e09240da8b4314da13ac0c8813b119211dc477892508b113ee53684fa898b131c24784c504c103760128027008200fc06f8b3b0a2603740ca818f17062d0a289cb3b167209e407344fb96762d0c2758191027610cc0a08546898b227459f4421898a3fca203c4c51fe10fe61388406875310ec1fc43978a262e3c285420d84962e3412340df884200a401a8b37006e0e5c28d803914da131c1338003004a009c01c8041006e00d459b84fb041a00a41cb851b0a6a0ea406f8a6d1676027c46488ef12461484130855504e209f42a4848f080d0ea65a283a90366143c2858bbb1682228c59f4531908214c2203c43302fa101a2aacb3b032a063c5c18b428a4329b446488ef1676178415e8521047e1c4c52c8a851206063c13e845a8a6b0e5c1d48535168a2d0c225850b171e144a2a7c909120623ba29aca6d0a6a00940148b3b006a2cdc01b83970a36083427d80df013e010401c802704e209f45a184eb032204ec21981410a7605f40c487410a93192432b86808a8f14b429dc37d119223ba29ac02516760104013818f09d62d0a298c71702d71d140b587428a5f1c4c36087428a5b06240be87408a03140459b45278c5e177a106c3970a4e13ec06f809f006e00d459b8039004e00a400185070a3610644288249049608342838b3b166e146c20c8851049609f412481b5085e2d14427884714da099c00689e71192148422d847711de2494491890308c62964389823f0c5e177c4a48b3e8a5306340c287408a4f00a41cb84fb013e00d459b8039004e141c28d841910a210bc124824b041a2d145368029006a00e401b85071676009c59b851b08322144125827d167a09240da884f108e01040128b4309d6064409d84330fd2081c5788429119223ba290c3c7167d146e4ec83e48a0f2cdc21b89d907c914062058437085e106227dcb75167113c60d6850e87f32d142a083f889db09841be88c7111e23c2270ca59181e295a26fcf91094e3e4a263c8ed17fe23aa262cfed05223fba231cb3d166e099c00689fb057a111c31784590cd2177c3448aa908c513060aa87ee897700940148027006a00e401f83c987922cda22dc45b1671123e0a881530e81123653688c90e2e295a245c7c30f8208fa244cb13165111de4938a7111dd118e3f7815504c1116e33d8bdd0cf9116659e84330fd2081c228caf116a111260a48260888f1ef43dc823e8833106459b4437966e21043198662886b2ecc1f24427837e091a0a5c14b0e850f2620b842710820f220cac195167510ce59e87f317e61faa217c85103660922214c925124e2d42213cb3704960b2c42884198cc62f74330441793b20f9a206cae915de2d421fccb45035a0fe2205c9d1167d10260fa8260880f1d04477818906f910064e88b3e87f7228c56b8a0c86eb0dd459f43f98a3a14421fbc497174612621f8c8c914ad0f7e3db8b4487bb0a442ad412382461b5c5a043db84f209421ecc8410e2e0f0a1e4cb3705960f9c31989d90cc50f1e46383c5912a) (ReplayFast.packedGroup 6 0x335c65f82ae8c272d0c2a58b4302720a62308c40507cd180659c828300a603921fdc3fb168117fe004856a81d303a459c45fb936e26f45a845b18b62319208ec11d1fc517e608e8fe085ef0bdc67942b9857232422c6c58d194117de59e809b0506084a2facb3f1146274c4b945e383fe2dfc10145e1967e1014451897a867b3a9c19e8ea88bbb37643ff8dda8bb73bf44d28efe8bb337644028dda8baf00bc12045d59c2a09dc70945d39bce37a46ec8ddb1b9a2e546e245cf9d4e24ac75445cd93722d422e5c7e9167917265a28a3d14822afa2e3c2dd0935171609c84988b872cf410d82130932014422d405b80b616e459c45c194ce15f22dfc5f113a616f61be858704c1064e0c98b3a8b770fa45d383e28b6f26844ce8b508b6b2cdc0688b630199165659e809b0a5b152c1094221967a088410d4495967a183c1cd439791a2167447642818e261c6411f427784ee0a0459e887116710c2e307867a85530e5c5a242a58e4e1ca411f42a3892a2d0a14cc4f90a59040613385948113232453288f480d301a4044823c81db2ce41658b7501d9002e2da85b705320a941558d2f0552002c65f8101198e0c2c14a8cda80170c2c14a82a319be33d40058d0e8b6f0a846ac45b59ab635aa195c2a11aad0aae19585b505ee33d415582a319c116d668582f719e2339c6748d0919fa2df467d42f78556337465f82af8536330a155c29b0202332214dc2f70b6a16dc15582af0b620a6a2dbc2b9192516d62c68ca28b6316c459c8c610b72318a2d8cc6100b6318a2d7ce21000e388a2d5ce63000a39922d4ce71119a39ca2c9c59316723ce42188f368b273cdc4f38f388b233ecc5378fb4823b04747ef851f1fb9047608e8b4486033ffc1499000856f401c00490088547040466682b70b1a0a8c65541018602164415c81008b23163465342b9991a0ae459b8083191d163e72a8b4305be394a109c2131679163664e809d193d162e67d8cfd0d561a9c13045899d423ad475b8ea71d523a6c5d58e9284bb380c12e8e048b0f227447a4585939e27245a845838ff61fe41be42ad80020bec1564581961a29ac52a457f94f2298c52c42ad855a0a9a2beca5b180629522bdc5ed0fa915e631885990b2915de4a485e90bbd15d659c85130ae718bc318823e8ae32cf459c86030cfa05143f7456f967e17bc3188975036e08fa2b6c5ef04d625242fe85268ad33e442568f928acf2cfc2ab8c0712f1158e5a08a1117f6284a2b0cb39027a051c33e455f8a92204c214455792e22cfa2a4c81510320df2035cb3d00d6024c12045479dfa3bfc4df8b3e8a6b2d1455e8c0715890b5e1ad82d6843b087459e451f8a3e14be28d8b408a1f143c5a240a38766028c1dc452d85ba1242291c9f313ea08fa28dcadb0a462d12289cb390cfe04a4283c68b04c113ee3348b36898b197c13280cc898306ac037448f91a6235411f405b80b62cea22dc4a3094a0902094cb390cfe04a433d443792e62cfa10cca0d168101ae109821900d610be1128240876b0dcc1da841793762704130440b96860b4c25183c989362e0c24a427d8bd2198a0c7c7990f2a2d42092c7970f3a2d4208ecfdd1fbe2b7c59f40dd9fca15347f3409f8d9e285a020c80b16a100960148125004a2d141ae83e28073233c476403786fa23ba01acd891b3d009e6ec82291bb500965368041004e00fc0128035166e00e406e8267005200dc092809f08162cf407583c9031e04745ec827d1082211c428884f04921efc20b8b3d08b6131459f43c9807200dc0148035166e049420b8041004e00fc01280dd04ce027c2058b3d01d60f2420c843710e2211c428884f04921efc217860908b6131459f442f804a00a401380350072010401f803701ba049404f840b167a2cdc20b80eb086e106442882490f7e213c42383c910e223244778477124a1144260845884fb105c59f83c70a5e08fa0c7cb3d167610bc247852d168610cc13e818e885f2104428824b04f221c421744c5967a0f1c11f86c10dc21fc40c487130e8d116e5758af108522324477440b898a2d0a04fcb3b004a00fc06e812501d600a401a8b37006e105c02080390006009c27d8b3d08162104428824b04f221c404f842f024e155a04fc0250052009c00180350072010401b8125007e037407584fb167a2cdc59d840b10822144125887104921efc4278847082e099c5a185570d12180c334862f167e0f1c11f809f09d613f446482bd08b5140630187ee885f195c3248549040f2f44342409f967a2cec0c8813b119210cc3f488ef040e027a205cb37082e10642638535167e227413040eb81d62ce2092c027006a141c01b80410072009413385130a362cdc5a28a6d085e14b42478b3d0816157c2808b43031e21c42978547047e182409287f28abf107c59c455992f62cfa2a3c3c7167d146e5a28a6d0a8e146c2804547883e2ce228dcb370816146c2f78b3e8a370df446488ee88a32bac228450794da144c013803f004a00d401c80dd167600dc01482670a0e151c2ac851b04fa083228dcb3713ce2ecc28d841d167a157c4238851109e09240da85610a362bac5788429119223ba2b0c56102aa1b843f78609047e0f1c59f455f966e2ecc28d8419091e14b4219811d0a5e08fc1e38b3e8ab3009c2838b3b0ab209f410645598a26009c01f8025006a))) (q (ReplayFast.packedGroup 6 0xd4235bcf031e2d1ad676c8ef28d673b6477646b19d5a3b0a357c2ed1d2d1ab67418e968b5f3a0c74e43438b5e0d0a2d4c5af0b5119166ef8df28c87377c6fc462f9b6637222c7cdb31b9d0d1e1a38d9e869f357c6bc42a1854235ca19acd5f1ae50bb62c782ed066a0d3c722458f8b1e3a12176c61705da1adc70546178aea1ad46fa45758ade1acc6f0456f8ac21ac46e545618ac21abc6da4561868e1ab46d041c181c603842b08b390a2618bc2ba81c10add0d1e19983471b150cce15083331ae90a8618982a11ac1065642380070329149e4a785e704d61ec430585268b23212c14989cf14ea2b84590455d90ee19122a9c8770c2d14ee4f4864286af2c6451642c78aa60b1a161c55d05850abe36b82af19ad0a6e14d86d685730a6c67682b90b22340a189c29b06260d5c677411d8a76047235cc6b902391af629d86bc8e1b1ae435e470b9f1a3e8a384cf8f1f411c1e7c68fa08e0b3d847bc47039ec23dda380cf2306a91bfe77d8f108dfb3be478846fb9df63c3a37ccef91e1d1bde7678ee68deb3a8c75c46f39d4a3ae2378cea31d751bb67528eba8dd30d2c74745d58baa3a3a164cdff05911b9e70082c88dcb375c6f546e39baa37aa36fcdd71bd91b766d58dbe8db736b46e042f785ee365a36cc2f71b29002e6ca800b1afd1b5e676831285371b5c14d8cc48daf330466c42b79fee0ada368cff5056d0d367fb8ffa868b3fd47fd42ab855635f2195c2ab1af50bde155800b1b010bae1758d6285571b44195834d068a0bdc1558d2c8da30bac6b446bf85d6359215bcff9056d10867f58420823b3f6c08e46bd9fb204722fccfd70bf11aee7ea85f88a773ec429d46b99f5e14ea2d8cfad0b61164e7d585b08b1b3e9c2c643559e6a0d521a9cf3306a5101e79884070b263cfa203c4071e990d2e727834a8bab39441a543499c960d221a1ce49068516ae72383428b53390c19a458f869e16a42d58e410b1e395a2d5c5ab1ccd16a62d48e748593384416443179c1e0c5a177ce0d05dd16be70482ec869f1adc1a785af1c0e175470b45af8b5e389235bcdf10d6b3774359cdc70d6336c4357cd9d0d5b361c1a3cd7106670a846ae43139a020ae2150c59105420d1c1998d2319fe0c4a150c2a11aa1164667583579982335214fcc53053d0c06628829e856f0d5c15b830120090ade15b900c86af0d5c2c883012005164615b900a8a7714ec7e285911f7514ee29d8fce8b6316c47e185911f7116c629d8fcc8b1b16347e085911f6d163629d8fca86ab0d542c98f4286ab101c7a8435386a6164c7a04353880e3d3a1a8c3510b263cf21a8c4071e950d2e1a583510b1e397a1a8c5ab1cdd0d2e2d48e7c86930d241a5858f1cb90d2e2d58e6c869316a473d434386860d242c78e5a869316ac73543438b5239e219ac3350686163c72c43438b5639a219ac5a91ced0b2616483350baa387a19ac5af1c590c5e1aa83170baa387218bc5af1c550bbe1a982ef0baa386a177c5af1c510bb61a882ed0baa3862176c5af1c4d0bae175834b05ee34a41a142eb8542355215cc2b906920cd418b8d2485730a846a9429f85de163415c82ed053e0bac2d846ab93f21b2c3d786508863279c2188b388b0f1fdc3fd87fd0ff209842c285868af30a04247823f0b6615e219dcb450a7e0cea2e6cefd1dfe151c2e646a9967e2b5c2f045df84d617942ef469b86c2107c2dd469985262c34590406f84d601d403743f194da0fc204ac26b012a01ba2bbc26b0aed1a16135862f0aed1a0e13385788aab09d42aa468184d6026403744c184d61302244c28d136e27ba08dc27502b204d408d40098012122213ecb370c6a09f2332c26b0a4d15ae21c8b42870709641c144ef87722e8c1dd442389de0024211856a876f013403283b686e32cdc3328bd706e119fe1248b87049918b62f88287103226f431645118a222d1205cc287017119f62888b448a17142c5a2449189222d0a33dc7f1167919e63f68b3c8cef1fbc59e4675800e21fa339c001111919ae1478a8e8cd3283c5a0466785222c2a2b2c2930ac903360668b368cc7198c59b46618cc22cda32fc665166d1976143862c8cb725d459f42e982760ba2153c001054d0b9e04e82e68cb325dc59f45d18006174232bc28d13dd11fe23f8b408cab09d408d465384d601ba068c0d1166d03260648b368197032c59b403384ce00ca0c8c19116750bc600282f0890f121c5a0447d88fa2d02241c483168112062408b40890b12145a0449389262d0a24dc49b1685126624c8b42892f125c5a141578516055a281c28f0a05194613a86be842f085c59e4215842a2cf214bc007052d086e10d8b3c8c9f284c5a0464b942a2d02324c2931641191e5608b448c832b145a2463d80122ca2315cabd168918a65638b448c4f2b0c5a24625957e2d12072c0e5167114362868b448c471a0459c462184d6177a30fc6851671187633d8b388c371a0c59c46198cfa2ce230ac67f167112be004856a895312a42578b4e8a372cf43fc8432863f2d04539851b04310bde18f82f71a0a341c67e8cfb052a185417b8d05052a33ec67e8d070d2233a46768cd7197e0aba30acb3701f2339c6768cd7197e0aba17bc2f70c2a186417b8cbf055e336466082ef0b1a0ae4176829f0b620bac6288b6518a5186617b8cd319ae32fc157461599a2) (q (ReplayFast.packedGroup 6 0x22262ac8143086d21e62058b4307c210741ff8725167e100c1fa824304d21f2c40f849910fe04bc0c08033004a29b412082870b791e7e5a1854d083a100c1fa886d0392083409784a5024209a43c88499169e05e411981568beb0ffc392879f0d52050c2fa4817841e20240fc45b988160a2c5a18b3d048609a43e583c9103e12641d2838b10fe04ec0c0820f0066202406080bd004a02e412041c996861534205841f16720f8420e83ff0e4a2cfc20183f510da083413487cb0792207c1d2838b05be21fc48b85b9006603042d380bd004a29b447682411146229405c81c503921202403cb4113e216264518a650f15125609d8791074e09a4106815d10da21fc27e83af85b212421d3cb430f962d3c151838b07b90e6e59f8a650b7e1dda146c8950ce502be59f8855167a2bcc14688750bb6215459e8af31fce370c7a98d9b1e263afc218841f082610741d583a716721254433860f02760dcc33b8817133622bc0d98261168612441518fd10ffe15c440680af15ae243c47e8b411ece2cec6b78ea90942220c1f2839b055a0bfc43f439b9e4e2d0c2758fa509423efc6ec852f015e096412e8daf1d2637bc73f8863041a09a40bc8b4f1b061594005846d1ab61b7468f82eb0dc60cac6bb82c91b223b4c6c686e91b4e368c37a8dbb1b6e118c6e88dcd1bce378c6fd8df7062e0bbc1a485ab1d163a1c74d85891d623b2c7638ee11dba1bec77b87011e161fba146c3e307d22e9c392828d132e278c4c186a916820ebc0d781b116762ce413c820d02ba218c11e8a6d010e0e6a1d7c1b30ffd0a3644481af03622cec56b8b41174e1c9459e880715ae2d045668ad30e4a2cf4579849510ce183c09d83730cee266c4578ba504c205144018885110e243c53f8a7916a20a34492891f13de22bc1d74807967209e4106815d10c608f45368087168613f41cd809d100e14cc017887891132cf457981b30ffd219627e8b3a8f9b2d0c44287cc87372d0c27e8b3d15e60e6c432813b0b7a21cc24b8287076200bc22d48878e4a0fd400488630852083432b827b16a20a3c4414885968614e425082a28fdf1c0c78f887b0fde3dca441c403169e218c134820c91030c24182823c837706ec0de823c90ff06bc0d8823c90fb3a1c6e685ab1bc637dc17747f38dba369c3718dbb059237443748de70dea37ec23183170df20d243808e8b0e063a7c3f9887b96863df426f87071f123e743e7487981e205ec22d849690ef3c9c3928f2890eb38f44528e3e90d721ac52b47cb89421f2a439cb4309fa1244043823d005a00ac0c548719ee63d9c4f888a3142d21b60af816107e229b4435caa314b121a65a089f114ca1b4c1fd46c18d821942432c8650735219e579860f092a21960aa867690c7057c0b083f114da217654b8a588fff189c60786468fef1fdc3ff481f903e2d0a42acb4510aa142c29f8b4290b709842de889d10af2f34479485583662d1241ccb3f0ff61fdc13085bd113a29a45308559136a2d42044c8a3011120ce16f892087830f042f980c8905b0dbc077410599fa33ec082810b048120ae328823e903f0b641e44805900a2ce240ec27b09ee12ba40dcf1f06a5138e271881989a2133a361c23f0d8619423f8c71b0fe1205e59e86770ff61fe440ac26106e62046457899a900f02743078b39083e201613c80e48fff1ff45a847f59dea3c2a038c0710ca51fce75a8f731d963d7c77083531dea3c2c78f47f19ee63c7c3f7c3531ebd1fb613c87eb82be091a087c10f020618623f4c89f11e11f9e59c86190c4616cc31f41118e8604443a447e3850229523efcf891f391f4e0af8b3a8fa33ef427e8fbe8f9f1c342c984210d760d1406f86d08f9b125c3e5c49f169d1f263fd82608f231e445a147c784f62d3a3e2c3e917520f923e0cdb71b991efe2d187a68f7329b447747a794da1e964778bf711e11e862f586208f3f0df4130889f01111e4624f84e509311e362f386208f1708640c2864a8f13168c47781190e891e1e53288a3022723b408988f48f0b2ce434486050c451e0e59f88a315c610da3c0c5a514e623b23bfcb3713a216943becb370be62124331431f9682228c36a831e8a672ce413c80e88a5f14cc297477b967a152c09c85f68ef32ce413980e48eef2cfc57185f48eeb14fc2a6862a8c7b29fc31e477385be26641d9477194f2298452e476f82ca059c16b476d86fa201c38f476b95ae2d1428f81ad0a1d1da62cd8100825b2cf4111812d04391d9e44988ad0ce51cf613882528e231c54388823e8e6f1cdc39e8218828f051c0a486748ecb16740804763887e10f411e445793fe2d1422b8b428ec327c4154853f16851d7e09a865489830d7c2604217967a089404982168ebb04ac0a286228eb72cdc2f7868906ed077e32781df04311d6644b86728eaf20f43aac717106d17f612c81a704a5177e2fe85de8ea72b6431242b385662cda10ecb3d04362de410e47518e2e299c52f472d85fa1cb23a7c2d9054d1d3642f8b3c88ab1154229823c8e771c5c39cca6d0af90f261e48b428983026403a84c08b831c5c2e04735968a2b5c4f886248e5b00ec0b180328e5318e4310472593a62cfa391c30d061e08f2390c9f713f208fa38fc42910020df238ec8b10ce51c6e7868ef11da63b72387cb43094214e424d46d79ed63e021a8cf591e5a) (ReplayFast.packedGroup 6 0x3a2c74f8eb51d963b8477a86ff0e021c0c43d8f731ebe0d4c78f8f0b0e363bfc2e68ec712ce0f4475888ed020a3a6c2d38e87060216ac1778df71bc637346db8da31b1a35dc35f83130536334c0ca8ce88cdf19bc32b477390aa06cc3ff44718852122220bc54d013a1dcc3048470827b3bf420b8efe824f06cc0d781b10d5204ec3ac85bd028210cc09e81270cb11d665188a330c491aa65a184fd093221cc13487ca8b73083c0a0c149028219620e2cb410a4a2cfc21b8659114a270424081c507b9146e59d885507fe2cfc4038b3d168615341f187251da6100c1fa8f130a3606cc2e48fa508ea02743f283b30ee6021c43f82670056201430482bd0c4a28fc36088a68a370a2c42a8b3d168615341ff8b3f100e102c082881d0fa20f8c2e788771da639fc20183f51dd2370c7498cbf1ea6366c7898def10da09740d981af036208347e8872304f209a47d28b3919ce1f2c1e4881f05be21fc490826700520c046b781c90736182415e8a6d08e221aa24ac7590aaa08fa23ac1b1035e09646b78b3d168613f4145854d0816041440e88771dd232fc23a81b31fa2097459e8b430fa2153406e88750b9e39fc6e18e931ea6366c75f8def04f209a467387cb103e126443f813b02ea00a4107851b1b060c040be88091b5e002c1cd8a6d1a42376436e808911de0cac14d86e31ece16946c886bf0592334c6d38d770dd20a846dd8d8d0dea00d46e88da308c636e46f382b088eb0834439815d027605b443f820f010e207c40483b3077a1f2c14b8055020e0902158cdcd1bf60ac2238c28d05010f86140886a87373f440708b3d168603745758af110ea173c6e18e931b363afc107851b02fa20240c4871f1b5e34846ec8d85161a0cac36c829b0e6a364436e86bf1ece369c3718d771b760b246c68dd10dd2368c6f386f51b6e37ec2318dcd05630c5c6f183491bee3a2c1778e9f0b563ad47438ecb1d363b847588ef51d8e090e37f871b0e021fba0e4c30107ea100c1ff8b3f100e2d0c3e5828b081604143e880dd10ea21dc7698e7f1ea63c4c75f813b02aa05a40a981510f22376c6c28d21169e002c195829b0a4a364435f8a6d1b4e35dc36d8d8d0dc6368c1648dbd0dd2374437a8de708c637ec18b83491d163a7c75a8ecb1dc23bd437f870103921c9459f81d103960f741ea86a9112615620e4cdaf1b6e37346f18df705de16ac7438e9b1d623b1c38d81839e3e0d4c7af870510e221ea060c0af1dd221540c18b3f10aa07245488a9315ae2d04297824316820a2c158809d16762d045a1854d07c2107459f83ff08060fd43cf84fd0182057c44c42b196762d0c2a683e1083a100c1fa879f09fa16e4106815f02c22242121cb3b168615343cf84fd10f208340af88988393215459e8aeb15e2107c59c83ff0e4a072430486030fca223c59d81b307fe2cfc4038b430a9a0f8420e872508060fd43cf85c905622d0c27e81b3100e090c13487cb103e126443f818104ce00cc15e85a70c4a29b451f83c70d8208fa158c20d02ba058443f8a6d0e9e207c15887cb11ea0e5c00382bd0b0210a20e4c85516762d0c2a683e1083a0ffc3928b3f08060fd40e48b3d168615345758af1167e075c0e5839b0396075c5a1854d10d2125428d439b90720e6c21984951681072640c8259167a2d0c2a683e1083a1c9459f840307ea0a2c40381c909fa16e4106815d10fe1d3c16c881f056211c423a8491086e04ec0418816903317d45a0879f09fa21e4106815d10fe29b43a782b1111216f20c1c8ab11662cec42a8ebf167a107c59c88a90c12038459f8add0a5e2b5c5a08daf159a2b4c00483e1083a0ffc2e787251da6100c1fa8e931e262d0c0c184fd1ade20640ae887f14da00043a782b111ea0e5c38f823f0dc219ea40ccb430fa222a404e828b03663f4412e8f6716823f9c43a88771cfe370c59e8f531b3637bc10680c104d214e45d1838d0f962d3c24b8efd027605d433d8d8302fa20240058d211bb21b7419586e31b220b246d386e91b761bd46e884631bce1be46fd8701062e1c0c1a48e8b1d3e3ad47658ee11dea3c2c78f83531ebe3dcc43d88191f49060e5a188a9013a0a2c0708b3f15ae2d045668ad30012107c59c841d07fe1c9420183f5167a218c10682690f96060c29c8ba311060a3c2728497027619ec400871f16a2246c337865712ce29b447a48b396762cfc0d98ad716820f8420f83ff0e4a22cc5a184fd116a22dc09d867b0b9604ac2de8a31146618aa45bcb43083a100c1fa826910f22e8c3e648b5968608340ae887f14da1d3c15885bd11ea240c2b848b3967e107c59c83ff0e4a2cf4459860314da16f2459c5cb02762cfc431820d04d22b5c5a0841d08060fd45a188b30a722e8c44184e50f9922ce1fa8403167e2b5c5a08863041a09a420e8b430f9614bc1e48791074a220c1d38233030522ae0d987fe83070fd42018b3f15ae2d045a1841d07fe218c10682690f9614bc1f0840b0182207c0c184e5030e21fc44183a70066009411b8240915319dc0aa85ca801329fc00448a7851a08fa44fc37d08521a4c30186189133058439c40c19682102c5a18725041a09a43e583c9103e12641c5887f030200cc01280c10b4e02f41208a6d017223b40e28893914a1202448ca6d14a9223e59f8a6d0b7922364b480d10d42195a445c96911e9)))) (q (q (ReplayFast.packedGroup 6 0x2d0c2a68b3b0fa203744338ee91e4e3d4c75f8ddb1bce37ec18b83491d163a7c75a8ecb0dee02c429585651ab60cd46c78da31b6e37346f18df705de16ac7438e9b1d623b1c7718ef50dfe1c6c3808f1f06a63d7c382887b1ee63d9c4f888a30d9e11bc50b83c902d20b7c10780c10c120a02058cb3d1686153405880c1050218243428433019204ec0e981c70f220e9a1dbc7f903aa032436682b190920b92157c28b020a39fc2e78b3d1686153459d87d101ba380c7748d6f1b863c9c65f8d9b082e14ac195856505ee11bc7b38d5b05020bac3048d770d0a364c6698da7055e1b6c19a8d8f1b4636f46e886df05921ba437a803f038e07547698dd91b5e118c6f38db7056100fe06680c9076e00fc12045058a0a2aac553856514de297228dc807167d13be7c88a271f2511d6066803f0191116677e83d71dfd105e69081231a3d0f8615e86c285472d0c1518ba1093100ae0158259034e19fc59d43bb9ede3e1214bcb3901360392015c02b04b20eec0d781b1052d0eee33f8b3a8737203413042c1967e229459782c0852f106c44083e284bb0d1436841c98a9a14fc3ff41539b9a05466d78db68257217452b402b87fe2cfc01589290f7d00ae12c802b0cfe2cea093c9290f7d02c65a187cb05be15341e4402b87fe1c9459f840307ea02bc59e88551d7e02c421883e300560e6c56b8ad3159a2d040d98259035e06c47e88a6d025610c41f187231f4a2cfc56e825d15ae3d9c5a08daf159a2b4c7f383ff0b9e1c947698ee91b862cf47498cbf1ea6366c7898def115202740938a7f14f22cec6b78b430fa213bc0a8867b10022d444ef8b39100a14cc13c804b01e220e2093cfa515ba096412e8ad71ece2d046d78acd15a61c9465f8def039222a404e80e11fce10c46e18b3d1b3627944ef8d6f024e3efc2e78ee91d2605a40a98b4309de0544493866a824f19ec400818903321c7c09341c99672072459d412b8b7a0a1c1dd8b3b16860a5c04e86030256201459c867b16ce012c09d845b10310a5e5a18b3b14f229fc1438b3d0cee172c406880302762d444ef8b3904f221cc40c85450946129422d87cb06de067414b43bb96762cfc12c8ad716822b3456983f5167a218c0e4824b167209ec5e889e513be180c33b85cb10062d44214828f123a1e7c441439b80561dca0e4c863038b09e412541278cd62d42015c0b108620f8c1ff87251da62cfc20183f5015e2cf442a8f1315d62d0c2a6802b15222a4c56b8ad3168209640d781b10e4629b47d28a5d0afa2cec0b0881d0d52092c09d82791672049c20b84750866200c2de412793be27945a88a7914c62972015c85516861534058843107c60ffc3928b3f08060fd4057802b0bea2d040e28b3b103a049a0e2c855015e02c4015843107c62cec2fa8b41167a2d0c2a684310e4a2cfc20183f510da20740d781b1041a1c8c13c826916721f2c5e883c905be030448e837d0282180c219813b0f222d3c0e28a6d0bca0f82015c855167a2d0c2a6843107c60ffc3928ed3167e100c1fa8f13100e07244858b3b018220740d981af036217243548fa5027611d404e83b3010e21fc133802b100a182415e814f047d072659d81af08620f8c0d887231f4a06cc7e8825904ba3efc42a83ff167e201c1458b3d168615342e788771da639fc20183f51dd2370c7498cbf1ea6366c7898def10da2074205824b020a09e41348b3919ce1f2c5e883c9103e0b7c43f891d04ce00a4180839b168615346b781c8873735bc1cd8609057a29b420b8a58829f0a0436040c193f60a32058c3ff0e4a3b4c59f840307ea02bc59e88551e2603041f180b101820f8c1ff87251da62cfc20183f5015e2cf442a8f1315e22bac5a1854d029e2a445498ad715a62d0412c81af03621c8c7d2877114da15f452e8b3b103a0584354824b04f22ce420b813b041e11d42de8145100611c422c414f9676215405780c10a3617d45a08b430a9a0f8c1ff8725167e100c1fa881d024e215459e8b430a9a02bc060851b0bea2d0440e83e30e4a100c1fa886d035e06c4106872304f209a459c87cb07920b7c490837d0c0616e45a08b4304d21f2c13c8b3f02761e445a78a6d10d6053c17486ef0a76071409f85e50bde1f9a058c0090ee62b5c5698acd168206bc0d88a6d0e4621a47d28ad715ba29b40d98fd104ba3d9c5a08daf15a600247f388750b9e1c9443b8e7f1dd2370c59e8e93197e3d4c6cd8ebf1bde22a404e80b114f22cec6b78b430fa213bc0a8867b02fa200440481891a4217346ec8d8506561b646c887f2816309643928b3b115202740708ad716822b345698009167a218c125827b04f209a459c80b1167a22a430480e10012021c43f826716860af416f89210e3e19ec37088a681630ecc1dd80b1169e0a3c337813b0f9a13945a1466f8cf6200438f8b51123626e433748698b7a0a1c4348a7916762d0c3f78677013a180c59c880504f2012c41c486996762cfc12c8ad716822b345698009167a218c12582791672180c33b85cb028a0524401888708521e7c4904839841a116c0bd881996762d0c27e8873102f2e8c24b47ef828a200c214848916a11f966ec880d1bb51e7e5a1813b05be22120a8c28b10ea21dc73f815502a605446ed8d851a421b6419586dd1b221b8c6d382c91b761ba46e886f51bce118c6fd83170692) (q (ReplayFast.packedGroup 6 0x374436f82c902fa2cf459c837d0162240c30182930c321aa40a2829a82fb022459f4087886206cc3ff8b3d168615347d28aeb15e237bc43684e1049609a40be81cb03ae07540a38b3f0f4a2cf41be8927124a160c30185f1086604ec3c883a70526021c0e98b5082fb36bc59f8e031b36105c0838da71b761afc15582f70db6370c6e886df059235bc6bb87ff167a2d0c2a687d115e63ba47e885cf1cfe3a4c7938f531d7e21d437486f502fa1ccc39781471ab636140e38083066a36347698dd9006a368c2318de71b7237ec6e683171bc60d246fb8e8b05de3a7c2d58eb51d0e3b2c74d8eb11d8e090c7b389f11146285c21b8bbf11ca20cc1e4417d90ea1c4c3ff8b3d168615343e88af31dd22bac5788fd10b9e39fc6e18f531b363afc3d2837d1246249c14386030fca05f46f38d8d1bf6368c18b8db7069237347458de31d3e37dc75a82ef1d9616ac37b8e871d363ac476382431ece27c44518735098e2c342c280871006285c2198bbf05d20a545144089882e00fc65f81830d7e35dc2e78e7f1c063c9c43a86e90dea1e943df85a70b4a051c09e80cb19a6071c7698dd908c6379c37c8dfb0e020c5c1a48e8b1d3e3ad47658ee11dea3c2c78f83531ebe1c1443d8f731eea3d9c7ae8089080e161478d869f1e0e33f477882a11dba363c7638da31d6236dc43e8e9a853704ec219429586ae1baa0e9c8450fa9062630485ca83070a6c14a82b882fb2d0c6c18d8502ea05e40d1845b093101fe12c807f0cfe2cea03fc1a71682215403f8ad7167d01fe42a817d00fe2cfa0bec1b30ffd051e2d385a50191041e6b7832b1b2635dc6ad82ea80ff09645a08a6510aa27c41fd88a30c962cf45788aeb00fe00ac1f4841f167210c41f281b3035e06c43128723161a027c1bd808709c215fc05888f10112169c2d287370e7e161406480830cb607d40a3826081632ce4481889e810f1cac3988733010e1e9204fc2ff05f621fa043c37d08521a4c401867480ff2d0442a807f15ae2cfa03fc855100e2cfa01fc3010b4e0a7a016c8550a762cfc1458b3b10aa2cf45a1854d005601fc0c1840b020a1f142e784fd14f21f4412c8e0307d2107c59c88671dd235bc673841d0826370c74983e51e4e32fc7a98d9b1e263afc6f788750366105c7e887590b920cac7d282f7005a105c6b7832b05ee06cc7e8887516762cf45a1854d08161f142e787d101ba2bc412c8e0307d2107c59c88671dd20a2c673841d0826370c74983e51e4e3d4c6cd8f131bde000417d8087103e39fc24884a7027602c40b0816d1ab6360c1758d911aee369c6c686db1b4636f46e886df05921ba437a809f1ece074c3fc880902fa20040c48daf1bb20aec3a38db71bce00fc2d38dcd1bf601ec0658de3062e3b4c12081071bee0d2423187cb05de3a2c14985ab1d3e17347438eb50df23a6c76587011d623b843818ec71dea1fc443d40b1827639fc20b8d6f06560bdc0d98fd110ea173c59e8b430a9a2cec3e880dd15e2096470188671dd2370c7938d9b1bde092c13481750f96360c149852b0aca0abc6c8846f1b4e356c7b386db05d635dc6c68da31b7a374436f82c90dd21bd40e987f9101220046d78dd90b9a36dc6f38dcd1bf63b4c6f1831708c637dc1a486f905de3a2c38085ab1d3e1c0c7438eb510f63a6c7658f731d623b847af8ec71dea1c6c40d402d90fe099c01682ff0052092c73f830104d20a6c1db86bf1b5e35dc36e8d931b4e36ec6e886df05921ba437a83e11b1a368c6db8dcd1bd237ec18b83491d163a7c75a8ecb0dee02c443a88090332376404f8532816302c443a8b3d16861f444338ee91ea63afc6ed8533167a2d0c2a689f1013e05a45df820f0792182416f84948a7706cc3ff45339bc63d9c6fb851b84860bbc76385ab1d6214167438e9a87c3360c3c98d8484872d0c06e8242813f27c4451809e83a72d0c06e8e03167a219c7748dc31e4e376c1078de70c1237ec18b83491d163a7c75a8ecb0dee141414581d507c2074c01f45059b5e36dc6e68de31bee0bbc2d58e871d363ac476382439dc63bd412141d38b661a0a0c1cb430a9a0fa420f8b3916762d044f88a650366189451f81831682207c51386cf0c9d060e43f82670d9e2d0459e864f043206640b48897041e1944304823e80ff00ac1f2807f05fe0bec43f407f83a62cec12c885500561f14436824b04d20fa420f8b3919ce10742098e9307ca3c4c75f8def0a36060c59d8b3d1686153420583e9083e2ce44338ce7083a104c3e28e9307ca3d4c7898001061a01fc043881f1f4a38f43e585051fa20abc59f418390fe00a41878b3f1f4a0c041458b3b167a2d0c2a688671dd2173c4368e7f0a36102c0828259049609a43e880dd1c0635bc6e18f27197e3d4c6cd8ebf1bde21d40d984171fa20cac14d82f70d7e35dc6c98da70db60edc6d78dbb1ba21b7c16486e90dea29b4058880902fa06240cc8dd91b0a379c6c68dfb1b460c5c6db83491b9a3a2c6f18e9f1bee3ad41778ecb0b561bdc7438e9b1d623b1c7718ef50dfe1c6c380818283a7215401583e516760964436824b04d2074c1878a6d09c1074e43f8b430a9a2cec1f4841d08260f94186881f09c229945a087cb14de14ac2b240b194da21d47018d9b1ade105c19586bf1aee364c6d38dbb05ee1b6c6e18dd10dbe0b2437486f5167a) (ReplayFast.packedGroup 6 0x21c401780a3048107ae2e78eb0822723d408981eb04c121c659c80f1012203a2436c09b0765141e344850690d72ce430a8bd90c3521a607a80f7169d219e05582408f9f1b54533874283f3018c02e81f88e2b060c189853319cd1c0628e803e8d7f18ec38a85b30ec91ae61458260876f2cfc56e83b6874f2cfc1d3865a86030c043e7468d86021ae2337c8770e010d46346887706a11636180858c880f21dc20345a98cde1afa176c66b0b510a7e337866b053e0bb474e45ab8cd616aa2bac66f053e15d46fc43498cd60d22374c66b0dd10bae33782ea855719bc15546af853e19bc33586ae8adf19bc14f856e85430a7c33782a08c2f19bc14f861690c70a7c33785751be50d1e337829f068d0cce337829f06650c4e337829f0625060e337829f03051586337829f0ac2373a36ec2f70db91c36180870c823b0c0408e46bd86021af22d8c3010b61164e18085928e0b1a3438247038d1a1c0a1a9c87706a50d5643b8f2506a921763468f5c90b71a347af48578c6a18dc11f4855914a2cfa32ac6350c6e0af209bc1370ca9212e0ac815d047920e65a0824108b60ad424048338272086a40dcb3f047e1fc444a843682cb05940b3823c9033009c6f347f388360f8a16fc2df1685196632d8bf70cb11fc64a38949047d1fae275813503151fa659b83ff007603221e9cdd90472376a1e6c3cd07a62d3a3f3cb170cfd1f4617d82ff04791f365a287b715e618aa3bac7750a961eee3db8b3c8a87096433f44f1968a150c278479f99fa1a4467d4797967a152c09c82148f23048c36a82028ee71c8411f889b142d1d663908693047d1cfe0af8271049d1cde7cf8f7d1f091cc642487428e5f3e442e48f928e3f0a7c33783471add1bfe03d822504050cf619e8e9b1cfe3a1a377c7971b05062642f87b503111bae46388cb047d1b6e53687e28db31ecc3dd86c384b219fa360c9d1166e2ecc30844b7896e2d0a354c2fd0d2b0ffc21ac43507cd1a4e5a08ad70bcb226c10c42f78cde356c2f282f68d1b3d4c22b8f548cdf347c0918d2086032d0c3e88b3a853f0a7c2d383008cd721d459f45f593b22cda2f2c2eb055517565a182dd09d2124214cc299168517265138a2504c113f627e84eb14ad16e60af816114a914ee27e84eb14b914ce67e80f919f5146e16e841b0779144e11f82810d8e044224ac10d022a186223fcb4515e61ffa20bc68d0d1e2d421dbcb3f114a17cc21b43a797ae15621c6cb3904c216b4289435796721a243018622808f00940238032868713ac267432b830e060424c40b59682120423f80b50f950ba6304866485732cdc42485a508310a560af829384f20832121ca6f11dd08465348698839b125c108849a838f23bc0e688ec82fb2cec02b8b3b09f204e40ae818a8257116c1fb4071811e01c2083c6950d262d4206ec3070163106c1f140af86fa1fa413040898922126416980790481021e1be885a80ff215c47a403f8a821452016c4d1169d00ae13887ea80130964004400b871a0e2c1e44009801219fc59d4009834e2cec01583e5013e00b4015807f10aa3afc0048b430fa2021c5a187d10f8a173c73f8dc3167a0fa420f8ce71672380c74983e51e4e00fc65f8f531b36219c0e98ee907c2002c59f4087967e29b401587c5168603746b78a7914fe00b46e18b3d07d2107c6738b391c0601fc749843107ca21547a98d9b1e263afc6f78add15a62b346d780b1036606bc0d884170f4a1efc7e88723020e0cac0a380af1f4a369c17b81c71dd21b6c6dd8dd91ba21b8c1648088801300b401583e510aa002442a802b0f8a00b47df85cf1cfe370c59e83e9083e339c59c8e0300fe3a4c1f28f27007e32fc7a98d9b1e2637bc4338ee907c206cc0d781b1082e3f4439181830db23e9435f8d6f020e35dc6d38d8d0db6368c6de8dd10dbe0b240e98de71bf60c5c2ea86f505262cfa004ca6d02fa2cfc42a802b07d210c43e2800914da3efc2e78e7f005a370c20f8ce71672380c03f8e9307ca3c9c01f8cbf1ea6366c7898ebf1bde21d456b8add15a62b347b38daf036606bc0d884171fa21c8c0c18fa502561afc6b78107055635dc6d382f70db636ec6e886df05921ba437a8d5b066a363c6d18db71b9a37a46fd831706923a2c74f8eb51d961bdc14a87a50f7e051c39780af038e36147748dd9006a021c121862f1bee3b1c32282ef1d620d0c28242af9f0a3e620d1cd830346361214dcb43025e12941fb400b9ade002c7898def10ea2b5c56e8f671b5e06cc0d781b1082e1b747e887230306041c3718fa50d7e369c1648d771b761ba46c68dd10dea368c6f38db71bf6373418b8de3069237dc74582ef1d3e16ac75a8e871d963a6c37b82431d623b1a14acb3d06fa10a430188030ced021e6e18de50c5e00d404342938b9e39fc75f887515ae2b741a48f671b5e3a2c6db8e9f1b9a3ad46f18ecb1bee1bdc28d41d39bb220246ed417d95222a4c52e830d061e21fa016cb3b00560f9404f802c810f35bc19a402d94da370c59e802b07d2107c6738b39083a104c701807f0f8a3a4c21883e5007e215465f8f531b363c4c75f8def036606bc0d884171fa21ffc391818315e62bc45758fa50d7e3ba45a182ab01ba1f442a682f71ade00b40838da70db6021c53c817d167a10c40ea8147167e1e94058884b139e1a620becdaf1b76))) (q (q (ReplayFast.packedGroup 6 0xd9e1b3850c93ff115c1a18b4293ef009c6e149ef92ee0a1c2e449ed800e2d3a4f5cde51b5e18ba4f4ca670e2e29524b8c54b12e1190e32182ee93cf2d1456c88e893af29944f88a5493ab217c3d18756885710ac25749c5967a04e410e47bb8a7e152c3dd8b448d6f1adc74945d396863f942a68fe68473374c2e94235847208d4120467d836619f24dfcd99036a366a40ccb3d1b8a374440c49af87fe0f92243cb45135e142a241c48716fe120a4dec41f167126ee4478f888c8b191417646a199fa33ec350869f16a11c563f88b3e862732fc1898714917b36e46e688bc936f1dcc74f49b3919e234411f43b3847a02641d949b19682299432549af9776143a189c31303061e7c67449ad967e0f9c1f189d306c215624d5c15f0e79196e041865a90f32d0c22a82dd10f119463938650882b10544d4c3f507cd247e1f9891e8d730f444dd86b890db152c43649a78a8a12ba4d2c2ef1bc637da4d0c0770481267e59f85f3133d0bbe4ae82ee85db2574176431792ba0c5a373c95d0dcd0b264ae82c88d5f2574357499f967e2b7421b46b98d7209024cecb0d1626105a4ccc271048d265e0298032932b2ce445bc09b116d264e0ef819904c1127609c849c892304ec2488b3a80ab0ef402a83b2932314fc2a686408cc72cdc4e885a50cc5263e5a28add1282191a4c6c6eb0f49262e59c80591009260e319883f106d0d960dc8365012e01ba4c0cb4102421294242497f8bb63ba20a8cde70ba617740a8497b96720164076496986fa16f42d187a48287050c4b48965022525e628e853f06ba06cc28a4977910612dc12049759b061e6c6c249339d4e24cc75448bd804e378a43ec4b710f91d2608888bd0e911d2e3a58bcd0e9125ce41d884316a10dd61ba8b3e910f0014130487d910621f2382c70506690dd6443837492532cfc4cf89288aab27e42aa4971968604e4248496f82c2109a4b6c13b070925ae3d787b1047d25861e48b3a80d70874111806a8d4b1a94244495d9c0a099470142ab855635bc6bb49559d7e0d8475e486590ca2d0a3b4c6370ed120ae390882a8d3b1a5c34e82608e9b09dc129820d034e1d324a9c3ef12a3100c1fa8b4e92972d0c2a08392817318e431d823e80c317a4310405d919a0f92024c05d00c2012405c494594ba2fa4529493d82be094a017cb39083e00ba49dcb43053213e416e8bb909251486290824a849321fc124473d834e1cf249cc27704e219da3aacb1710be18cc3aa49378c6620da49acf071e12176c77486b286430c8419b492991420e9a341c0c30d05247e1fe8b4e923b096412449198fe211b2318c63112322cda341c2810d05246e6ec82351bb5246612c82488fc72b5c42d467d968a147433e46e594ce1f8a36fc6e50dbe37646ed8dd11b8a2e546e1465f96822b6410c413f8cbe04fc331491784b206cc129485b968a18945f9862890a318e431d82bc8fdf047c08d470599ce32fc0c1470386b61fca337c80b0fdd175e59c82d7083e028c2eb45c38b862d0a335c66f0cd50d561aa866a8b570d5438142ef85de16aa155c2ab1b2519ae42d87048697216c7ba4349869219ac1a58e908f430d24746477386923a2a1a9cf2106a509961328851166d19ce56b8772811302245a1446d819e19ca234c0c50f41017e234846d00bd243612c887f04991d663ac8b40902f09640af873c8ec3115c3b047eb88360bd41f5418782b61faa0c0cb430302061c40b832a8183233c06045c58f5617ac3944569968615042e244b39f223e4c2b484b28ebf113c3af46598cb22cfa0dec1bd06be1a020c4c18916790ab621e835b05b20ab228fc51f153a143a377c6ef1b090d3e2d4834e838f29b40e3490b91462994476490995ba189a483caf30c4d23a63d6862491cf2b5c5a248e39e3e0d4a470c15d11bf015c01948dd84b609545a748db857a18aa46bc8d7168923664f88ad70c51235e4a08add0f5211fa3e7c5990f9d19962f486648fff1ffc5a248c795c2192201fc1bf007d165e2cb8100834b06940cf8b4e8f03228c3c048c5967203a45b380ea918719bc3814049809201440ff42bf90aa0afa42ecf07080f217478d8406824b360c0928d8489f7360c0d28d8481cf2ce402c80e680cf0e8c774406180c2019c0ff405d80ba018c0ff4377966e0ddc5e484fa9183217c41b48bf8f6a1ecc11f48bd831a098245dc021003e33f467d810501f62cdc3cf8b388e6f1cdc2c946738a46226c33946b79d4e2eac75443518d6e0d4245ccb39085a0164075467d968a14345da867c8d4f03e43538b36916f2ce413980e88f430d643d042018b4a21443a1405f88b607ec02f8200916b2cf46e185dd1b9a378a398c5a50e6122ce5a184eb092e2e8c4424715966e334c38a48ab95e62cf2217c223085d14465a086cf04310c0e5a28541035a144207bc167001a0c0c01d88a481eb03d407b84a906dd00b626a802c8ba737a42e98dc31b99229e226874e914b00cc11e489f8b3204020e9c1d30fca0982259c4b3169d22661ea83dc9127025c329488f90b63dca443c5ef04c112465a184eb092122165a184eb0931220e25a8b428ebf056c3af46698cd22d02159c83f0be6198a041c083056521f62e48003048119a63348be30c9521ee00183d1048121e609a849083232cec0c88b67032521de5368a5e90eb0b2c02680e490e7) (ReplayFast.packedGroup 6 0x1d45684a3387fe1faa2d0c8c90b410dd6519837480e701cc11e4a33913a0e9a11ac1d3000608d21a6c52b14650ade1a682b681d70244075461d8c121872444c643153e0bba3bbcb390eee2ad2089c88902261562568c8930e450d4e7838352959f1e8474f4acb9e120d4a563c5ef134625f2544ca8916711b463d187850fa90d161a286d0916b22d430042b3966e27442cd82b28a1b2ef4286471d93e61c724fac18306691ece74f86c59d6a281a285c35d0a1519464fa87b30d8a1b843284ac58f46260a285c53f0a152b0e06880cb01061dda544c09701d5290e6d78db70b1e2a2251fc8b1018128ae77b8f0a940b012c22d46578b0a195a181c43b0a3a0c0a48ccdaf0ade19144fb82ec90fb2bdc31e40618c6a018243ccf9110fa3e4a1fcc41b07f1004e009800f10f103860708b388fdf030c06a89188eab21043aa46e7887e06bc3f740f78022003c07b43498dce0d22164c2c906911ba637386e888430b24374434d88420d321a2c42106891bde50286f6941328147714a07940a3b82155c2ab14110c5e6fe8316937b363c50349798a9a2d0a035c06b167925c61ae89bc92ab25545a24437886e2cfa3efc7df167124fe5218b44926b28ac59b48cb947e2cfa38ec93f0e39219e4b88b428d0710ec4bc463b816e1a0a236c0c308d911a605b84688c6318ec3184817834e205a22ec45708b9157e2af8b3e8d4b272c35243f787ee2d0a35fc8cb0d7d061e0c38b3a8183251c06045758aea219a431c935167d152659c88690a922d3a34ecb3910d203a204ac0750129165e67e8cfb0d3a0412084c12314d1023642b81090b2d01ce046807285db218c17641dd967a06b40ee821a9583084c028821a956b0d7454c48bd9bc6190a2bacab511790bbe2ba82ee957f204c13042b385662cda534cb4114ca228c10c49ed8c0a1972426c9d114d22132463c0350b1d213642688c692ab2c34569862881f303e4076458d8b2616344aa49bf937e27b42e64a0b9d66282a316c6970c0618b24dac9cb125a26d2462c36f11892af61ae85f895772d1415e8aa2956f115c21d8aa2956b2a7c6f14a41829225f212ec2dd148104767b785931f0a04747cc842104b92abe30485c491e7227449188f28e4f1c9c15289b305192a8e5a28b1711d126d64da865695432d141ae848685c70b8c59c4a9f8bba371234ec0050d392a7620f83ea9537026c14180e49533107c1f44a9786963e224dec633137a16ea549c5ad10d52a46138826504a107ae0f58a0a951f3a6c53d4a8d90fe094a545c05305ad2a2643380271bc52a1e5a2843b0cf90f3e77e8eff079e0f545a7467d8cfa2d12507cb450a7e283a136c9fb088e0ba415e4221967a09b41104a859bf60c5a3a7c1af10fe0b5c3a74a83883e0b5c2dd46b9813e10d21ebc3d70d712a066c68a0687670b5c1d947e3968a27c43f14a7d8a2e1452049c093043d29ee7588a0a85c70a0c171469585ea1a5253bc35d016129c676e8ef08b4327442d04a5d94b22fb452e421597160852099cb3d035204cc2fb4a6b883e16ea530c0351b71296e01a862e94a73bf477f84590d7117e620f85ba81c3180c070425d84ba037e2c685f901bd29467448e9a8d73270435c4a4d9d62282c76e443795ae10da524c8a31361291611a800503a5219e6dc886693d700142c548679b8622d46e689ea8c0337dc177407380e6194a1dec3bd00aa219a16ac09b0c010a9e16a82a6948714dc28b850e9483015419c46178c2e0bb23efc09701c90c06383888f0fbe0c022d0c37d0b4128fe4518ad7111124d676f8ef1126a3b4a51ec0911189040605c823f0b66040231cc71710ed177e31c85de8a9309bc16543818a920e0251dc03b006528e611f8a378c16171251acb411146299457182189467100c2b24a3188062d3a358c6ad0d6126a620989a891d32d1456e88e894270af429a460d8c1a2ecc5094a2f84e6091a516cacd0ffd28ae2cf868b06e128a650e823e90ef232443b4a2384e22cf23aac7b70ea92876133857894371694536816a8907120c5a0424f84d209541274a158a0e0dc2030c7b500c118364ec83e480c318340304a1393b20f9a38ec89b0e39157e2f9855e8e7f069c39f4955823a17e44aa4a1188b2090443dcefd07a23bfa30fcefd1dfe116443d813c85d317a41744437914610da1abc92906e9038607180e10a0e187c5e88356846b376411a8dda8b2f0a942cb823e941f0d7415445a18f4a16842de4a0d850e09823f9c2d707c5073e1b087f28283073c0a082609037274440d4045804a0112357c6af0d6126fe77e83cf1dfd2576134824a925f1fec3fc87f7125e09824aac42101be097235dc6bb01bd1c7e20f83e68ba726fc65f871e8603174c18046b192aa1ac214fc9bf197e257414f4575997e26fc2ba46f792aa1bda231c95508c51abe65f89bf0d5d15be65f89bf0add0a8665f82a08c2f32fc4df861690c732fc4df8862868f32fc4df8346866732fc1994183997e060a01ac9bf006915864df8cbf0ac11b764df86dc85ef26fc17b8dab1b8110862e9842081bf174c06f4a0b92aa3b1a504c9bf1b4d281e4df8da2940b25547654a01923e2d3c20983ec811f023c03986528f0714bc28e86248abf27443c14207840e188a1c0c55f070210a2022c04500651f2621283e28f0b1fe43e4438d967218cc4f187850719)) (q (ReplayFast.packedGroup 6 0x2cdc4e885a50cc1039e5a18a770086085c05380e714ee2d1402180a71262214447440e79672073c21287990a9a0a8c205836f01cd05ae09084a5090104565a28ad7081d013e15e863880871c5c0218115009e2ce413c8425042e017c438816b12f5045610b8327166e210433185a513a217bc1b8811509e6066a0b5c0f300b213cc5a1843905ba116c14d870f09360cdc1b78545067e21a208aca6f09ae05ac3a2811504c222742634081967a04e4296404f842e2d0c21c8613009d017e26a82630699013e10b8b430872010c53b8b45014e02042798b3d10be1edc0af819b0dce1c5c3aa84d7106e2cdc13282a70386013c02b874f00be060449e41c38836184416e8337119224ac058824306be169c4524043842e0c9c1d98b3900b20b8c021415b8b4a1d12021c3b3008505364e885a5029a22540ad414d8c6a21043888857029a1d0a0adc1c311d9010e5a18a77168a2cf43db8b39084a016410b80a709e6010c5a18a77168a2cf43db8217014e020427981cf0e6a056c2678b431672109402c821709e6134426a841505ba1c3c2a4828904dd010e59b8655100a039c29a804d0a9a0a8c20582dd0482010c19b426f8a8a108a0adcb39084a01640b1815b097e120c24f84a3094a12841b782cb04de0a2416b895287670ecc49880dd06be02041538b4305ba106c2798a6d0c662cdc53b8b45014e21443ba85d5026a08f402b8657066e00cc464846a881f1c8431243b382b6058c20d82d707c50976464855a842f2d042078a77042e2d1456b80a704ba2ce41b085f884bb097422b885b0889097605386130fc62cf210bc41b14ee2d145a08ad708ba115c053825d0c52216c59e85510c4a06d420784f316860b74227844d027209c410b8b3d025a084c19c8099066e015c11e425d8c92103c53b8b4508ba0d844a080a71292251c388864f167a069c138812d1686106c27982dd089e11342a583b304ba015c19b464f90be1edc49b445d968229dc22e8a77168a25244a38711147119263248b36854f0d6c15346498d52103a29ec09915d9117e23186f8881f2d044518a73081e2cdc4e885a5098d117605386130fc62cf2207cb411146103c5a180b106b6113c483440f816229dc5a08361014e1f8c3098b3c863b210c20742c384d21f1a053c0a7162e2d1215fc96312ce01fa099c9d10f01029e58b853d1685021659b8633108205ac04240a18e92193a042cb3710822852040c30709e6028459c80590102115c3968b45010a1cb458b8b44810b0c9c5a08ad7010a111442d8361168610b416e8337063a1faa042cb4516822b5c59c842d00b2029c0428457057e04cc5a2894916722d0448487f1131a0b745a14133858618a442d862508be25e40da81330ef61172222cb3900b20b8c59e432788722d0a050c0810142111420d864902be0f8c21a82d7064e237a324c649166e21544e885a514da131a324ca89102e2cf2050c41b15122cf404084570e5a2d1442a84f316822b5c33480a11512205c59e40a1966e210431989350c922d0c2a582dd0272124c05084b713de00644994a8996861cb45a287b70102115c21c8b4115ae2a243968b1716892a260e786248c932cdc32485a506e1241e0588695086a0d7c16b840500f2015c0198a6d0b4e131a024c42f00920902040c6130e2e020245cc9d10b4a131a235c5a7015b24ac3d24081967a073c235872d120e1f8c5a084f305362ce402c842d014e02b459c805909e610b45a180a706de02c454488b9010202441cf8079048217540228aee815b066c13c871f09aa2e6c38180ad05952bbe09a82d688d7241c3968b3d039e13cc3f18b4108d62e6c0cd446b8e5a2d1459e8907039e1edc42f8937166e1f8c5a0841b16860b74483872d168a2154279819b14da11ac30888b309360e5c09d877512f2062415e4937908224da4c6ca730b3a06744c64a39928e252448487f1017216cc4d9876493f31d5459b4909968229cc36489f907f5241e3968b17168923ae1418b3c91b32d143db89068337057c26740a983360902050c0a9014108665a08a6713e20862207c9cf081d028605084928f332d143d689088c9316944e88b4115ae29cc334851111d607b4283440f961e2b4c32442c793a21e62160c8d9168902b659b89d1015a0b04163840e9267090419c804f066d0abe5a18f7d09be0aba442c3591471064611983dc80f3058c499406d80da01e40c84233846e08cc1204411825e22120dcc1b900dd0b1e16384108a7b112c507404980f60122215c53d08552bb659e85410272084a419cb3d0a8220ca185c85f0615004e5a1853f0025029e05080a7066d0a8e5a1812f094a0a8a499c15b04791e662d28a6d136623b2396c30714ed195e02b872c833b0164212892b066d065e0af8279122d063e0cb819d048104663cc818f022a04642db865692630d84058487396720a0c04d841f10e51bc674986f50de23a9c75489331d3e24c43b981d315d3378c18b47fb8ff615ea573c5a119a51ece18c832d07c908be3b987b282af08bc0ab46d381b21b4c36842b3966e18dc1594ae590a619ea570c3f508260fa256fc87f12792b6e75a86f695ab19142ee89188cbb180c32e45d18a0e17424dfc8a311d924be45188f6854f0c1415346b19d26173c358492d925a24ba002c0050f090f5677f83d5137d2b461fa87ca953f) (ReplayFast.packedGroup 6 0xd842118155135e0bfc17d8b3b10fe150a0aac095128e25244f888c90dca2c4c558828114ce16041b086d5166e212415881330bf22ce40aa82ff013e2e9c2bc857f04ea2cec3e887e707d207c42188111037a2cf43fe87850fee26744da4155928e02544a489f111921b941b08b37026617e459c86d50be62ac456c884906da0ac41408a6703420f942b98bdd03460e54330813b02aa167c59d844911421e1412441a1928e02544a489f111921b941b08b37026617e459c8ab10daa0ac4589828114ce29642c08ad9067e274c4ac89cb07da285c21881fd04161fdc5a8899d167a06843118b3b1686069c04e84a6867f251c04a894913e223243728361166e04cc2fc8b3915621b5415885f316260a045338a590b022b643be83770b3220ac0aa85071142285c0fe833e8893285c2b381f50891129e1388080884702544f88b170b81092659e8271034e0872053c87f123902561b0824905fa0f9404a8b3b02be09243548b370daa029c59c8423056217cc424894915b2068c20c85990b3e1c841068271167a1e14450855703ea299c50b44238d522cdc4a3894912d61ebc13385788493029c59c80950da209240da87a9167a00ac59d4249914629cc124830d086a068c263859d094e2cea124c0950846059459d84a704ce096412446d1966e1dfc42485f317ba0602253cb43114629cc4a486d515b21fc43908909142e10e4253896d1165108e04a82631675029e04a8361083e17e41f188cd02662cdc59d825902be071204ac94706c2252436a8ad90f5a20f438889f111da241c59c8a9908460b6c0d188cd061e0c3453988a306f6029c03f8a170b3a248c3f8882b04ea05a411e85bf012a1b4459e490793e225244a387110f5a2d0c36a8ad914e6228c35f83fb142e20ac21c84a7027622cc59d48ed96862cdc58b86d50f5a20f456c85f306da25244a3871106c223b441e87ad0c6622444c18b3d04ee2cec0d389c491db2ce42fc82db119a04ca468c59d014d181e30389a313350b4601d82d091830f8450680a88d8706cc361471581061c5431048918f6e2302435c717053a266459d4565853a1c5c59d827104a1097e12f85648dd727c4448461b8c7204bc12042e78c3621ac17340a196821b5453386eb0502028208acb45128e0452022c30f008900be59c8097005d224656c831c911329e453f87f68cf70af45a245838f4a160c33d486d968610e4275829b1672102c208836f10cf012c076484385fa066a401c2fd135d0ee653983b882572d0c21c812a8dd72d0436a8a6703bd109e4258426851b1bac1464215842a084a284c1b50a110ee61dc8b408a131424315471d91a61c72286cb450a1a143a2e5c13b0272172a33ec9d10b4a29cc4974441968a110433e47e5913a23da3e3c7110e851e0658b82bd09e51da65a2844b141d1d3e023823c8e5b2d143f888e88dff069c12c86fe82d72d044c08b9b02d51c0616b8a6a8dc3009c3f28b3c8da718cc2f789d10d121b3e2d288410cd917d63678a27142d12861558d5b05d5073607881cc87ab0ffc1ea41198f2a0462193c3270069013e58b804e86eb2cfc4e8837488bb06b4380414f818a053a1a3c34708b90b4600884a080f301e416840fd81fa1b4a2b0c0d50be90b2e05b8560846308c4165421786c2085a0b5c16b16810c2e1858b388a17142c5a246b190be2b1218ecb450c82302431241ab94ea0c7204ac1ab01290c0e1818b4480c3250c0304669928628da00ec01d003202a2331c023003e02a216ac2d516710e4e4328b430a960e4a32fc5a70191195e59c82830c91192e5a1854b081507365a1845b039a0fdc169813106dd192659c809b005d190e4f889e684df09bc5a24639832600c44d0462984ca2104126453194da16942984605854a08fc4d980b90ec917d61408a6d0ae9175605489188aeb1b1c398414f8dc2053a2b0c8d1054a1da22adc2730376091a2a8c25915bd088659e81ad044100c60c980310315153621d8b428a2314445a245498fd208f2296c9f113d1144646c8c0d0f99102628884090c9513ce38b8890857723ec47b4185831a061415d44119686090422d841089ab3c2420344bf82720a0c10f43b98daa197a075cb3901e203aa032c0970ca50136032804d07710bce11e82f30943212c46f41519b6e20646e9815088db057c36d405588360b7402a446b94922d0222ec3130b5235dc5408db90ac215d401a444f96860b642268866888b228c5398909098e16743f8442585b221b2211c36107fe085a20bca6714a9103e59c842513151016260872287ab274c08943b387aa3bf21a6c41f05ae0f8a19fc20b082d0c9e2b7888885df2ce40788a3c85db371417642e393c618144cd42d1847a1c8c4cb427d966e274413e42cb90061db2153ce7f0d610a8e59b85ef03010a2622b843b14d1068e20285f48153360c6c28b3b034602a2137c7b70c55098e0d88542848706d42a14217883e0fa201ac3130b5235dc5408335006a290c6d7856f05de27dc32141c3936611b411f40e79236165a021c3070085029e53989be8087029c53b804301ce115c0e788e881cf039c5a18a770086085c05384f30efe070c02180e7014e27543098b3c83872ce402c8279085a24c43cc854d05462ce45a18875059603cc1b7845b05a2126a073c0e7166e29dc5a28043014e073c32a88e88303))))) (q (q (q (ReplayFast.packedGroup 6 0x53a22ec43b08b9190e3218b44898723342614207840e2ce2343c35f11250ba64a482e88ac318243da87288a13115c28442cb81860b2a11dc0c50ac108c611d8230834b360c0d28d84834320f40d04675962e21444484643962e190a336c41f1535196e36f865a85932a14164465b88ca0b22318c8d50c61190601d815d0c7f0bfc4cb463b830616a22e0cb1713e21702318c5b30c7518b609c893a8adf2cf46e185dd06f114f62508daf05ee36ec36f446d88da24243418b428a0319bc280446d9292123c4a387f104ce2ae45598361167611b455e8b390af22cdc35486e50c5a2d0a236c1b30502167453688770db611b43d28b43120614fc27a87650a7a18c42b7462d8d062d022b7c62d167114de29b8a7c85db15bc17644c390ca130c27040cd8e4a0332176cad505d918b64e98ab48c3b0f844ba80868033008400c8259085e01ec0d385e280a32cec13881bf02be014230dcb370b4a04fa30acf911f262894441833e8bf726cc3dc45f1836a069c23f8b3c82271e2c0894171949e0bf4186830f099a05c458b8769168505c643f891d02662cda0b7c9790a7e191a072c17102de0392039c2d700e514565a2835d0a1d13d62258514877b29ec50586b70d590a1614283bc895f13d425745998c8a164600e897514890ba63de82e88b0f2cf40208ae508511606455853480a32cec59e8b4309d601420f2c1e5043d08a640482291679159e77e89b91dfd15765a289410f31154e4e881c68a5b27ec296453d8a3a2d0453289bf167d14b615e89fd143901be43f806e8a5309e42a844ff883e0d6c1f144c58f96120a258caeb1459129e4f8857c88cf1f8c59f446582a22a12230c9930ac500e653288970071112659e81a70452086a215c84b1331108e0d187c487db2ce425184a506de107c076887114090ef627f842a8677005c0088b4508a60cea052c3bd0935014659d8b430ad2252c052805087af14345a143d18dda1bcc35b8e9e866b0c4c19a43c58c1e278c34340fd907e17cc57180fc817f02fc0764041924e249411880410ed903d61b780f505a60f22078c0f1012203ba0c9c72307c502e66bb8a8081132ce405c861d047d00c60188089032500fe21d803e877f100c56843af834e096412643819672107c45b437b968a2c5c13741c78b4a071a009cb4309f2004a1bccdd11bcd056e536815a86ef3a4c2e78a8e867f25d4460430b962e14b217dcdaf004e185a173c5f30cd90b1e3db864085172d0456b846a84971eec4c8410b82162d12124c35d06c22cfc5a28b170fc502ae055893280a32cf409c803110662bb4028861a845b291c52586b084072c5c5a241ff962e275a09bc5ef026d04260ff82030a5e0422113cb390d1e2774311421d8dd62d12108c46108ce07ea105c6390439082638b8936840b27441e241fd94e61b5439841f78f1209820fac8bb07c227ac05441f189ae0d0a09bc689134627b2094cb371082169413e89d111720f1c44e87110109047e08f813681eb03d425584b110d1045e0948615022e09820f6c53d167907561d78b42838704ec45941a18daa1f1a0cccb430482102c1698b4109362b5c4f8897708d5063659c89e3061505a629f837882ab2d0c59d82d90725042e29f83be815f228c05781b50f5a1ec43d787a9167a042c1638b3716761eb43d887af13661ea459e81b50056275c12c87e682930264040410b853a2cec1388246815f232456c8133166e02bc4e989cf139205240578ad9012a07c445189f106f6228c36a8a17040a23940f689cf0216055436a85f10faa21142fd865882ab09845108585108a14a20a4c7a50f7e055456c8095166e07c445186d513e2285c105819902920664451809515b2204c13081f504b2196c0a3414996a2286413085f1029219620aac5a70daa09641e081470faa075441e867f1675042e10281ed0416066455f8584815f2b6404a813303e2228c36a89f1142e1e1c4df807f072e07b4057819904c217c452040af91462b6436a89f1142e02540578083166e169c085815503ee17820aac259028d042e56c81a111461b544f88a1703da025405785f104c228841028b510bd62cdc12c8ac3078207f404a88a315b21b544f88a1703da09840b48385038621140858985130e191c33c81b310d61d22085cad913e21b5453488a3142e07b41308169070a02540e188f9108a2cdc12c82df047e00040c68a2105162d0c2e481c90d062a8c49588fb11fa08241e883d706de042c59c867504ee1d34486815514ba138414e824a8413270c4e385530aba18fc104836f05e211944b0420996721a7c17341fd8bc22cda0f8c9f116262b243128af1045a2cf43a88a5f12de2cea0d0c591044e08420aac163167502be102897d0faa08240fb837e812b02544a38949050227c453388c914b22b6436a81a11146285c0fe842302aa1b94589858106f62cec05783810b0e2cf41388259034e0932057c095128e252414089f114ce232452c8b3b15b21b544518a1703fa05543728b13156216041b082590fce02bc2f887d503aa069c4228b3d0bf607c44e984c50b0a2a643168b3883e3228c2b340af82aa251c04a894913e22324372828114ce296459d8ab115b209643f381a111460dec36a8a1703fa2c4c0f888a306f61b544e9895b0faa075442281470b0a288405741f1810e0e5c0b4882a8343) (q (ReplayFast.packedGroup 6 0x1cea07ccb390e2e2c5c0a4883d01f2012c20f809b050617045a08b430a9604e40028ab70b4a29b439d88c9059609f427e859701d207342e145838e2e19542c145c583761dea10ac717107a2cfc0a48b430a9604e458b864304e21cec46486bf0cea1e042e2809d0429190e0a485c116822cfc5a18ab70c962cdc38b8b171672026c53688c909fa0a6c3d745eb84e2152c09c821485970b2c3c04149967a00145a181490b822d042f58597167d17ae58b873a8b2f1c5c32a8583162e1eb43ab86830aee25243f087988b0727f415e848f113d13ce58b87ad15ba1bac3aa8b390e2e20fc3ec87db106e0e1455e86370e59052659e8b17029220f438b86750e750dbe1ae836110b509164a48aae82932cfc56e814911922ce459b8b43167a00143d68b17083e0bbc2e08b4104f203cc1f6871714da1cec27e845713fa0a6c1fb8199027625e40e487f10eca1674413858282932ce459b841f0b8219045a085bb16861b9c16b41039d123a6c0f540eb8b9e1aba002c00500b61eb458b8b43107a1c5c53688c914aa13f422b88510cea20dc59e82770272152c0c581d5109609140a440bf96860b4c2518492800b1eb458b8717000a02fc3ab865514da15f2002cb1700b62d0c38b8597168220f459c841f06de1eb459b866d167a03ac4028279013a03cc1f68a6d119213cc27e810308ae2aa41fb829b0276090400286788b2f299c4f8857c86df1eb458b871706de02fc3ab865514da15f21b7cb3f1672016c59b82790f5a1c5c5a18b170b822d040768add03922adc205836f053621941f845699bb608a46ec44998b9e1b120b4c169168a190c04a8b3e843b2d143d6821c890f221c0544473854e1aca203c697080d05a60d981688603238c7e98300863f198c2cb416982d22d0a0d0c7851b9905a6532853f06ba232418f843b02d2121c2398b1713e214ec2b4835d0a7e121c4f88a65162e14ec59f846d02d211cc21d849b09320b7c09d87ef0bd61c9c35581a1047d15a62b48b3c863f0c7c4f88b3f11460be22f5cb3f0bd62abc3bb431f86ba142c2868457063e2cfa207cd5b07c2103a336c66d16711ff659c841f052d0ef61de8edc843b2c5c10e429796720a0c14b47859ab60d3a2bdc7850af51fde41080be83ff23240ff457b8af609823e6ca7b0dc91de64e6892511dd1b3e38b8a6d162e295a19ecacf067919c61f0858a8c5b298445a41f59d0e0b9a086ca6103ea0d3a081c10d02061d1219cca61118d061e5a1854b0c5902fe05f8b3e81f32ce420f809b0ef1034644080b0817f17cc4e880bf17be19c436740bf80b609dc5a180bf14ca03e413b8b39083e1f7c31b8635104a208c14b8523167a15f412481870e460f8a05fcb411672107c4e88b430be609dc41f805b0b4a1c5c53680f9104a0ce4076829710ea213459e885310c21f345a280bf0a7e2324068843b0302153c52b80ff08211f3656e86550dd62bac12e43398c6e18d44b8869b15750b9e347833881f3169459c89d10efe03e417340bf967202fc55a4575878e15d442b47c794f2298c52b46eb8a6a11b45644153967a370c3d48152867b1b1419e86ea8f77009c4d247b98bb63ba477845b5968613ac09540d1968610ec20540cd8b6a034406685a7137d1ed645d80a88d4f15bc6d7815083ef154c0fb462f9d0e18ba173c83f05cd03d607a8b428cc32cdc35385ed0cc11ebe59c841f11891e863418b428f2f068c1f3478782be0d0a30dc61b006d16be74485ae8efb09dc42f82468eeb0b0c10647538ea62d1224ec4eb09391bb64e884368d2f3ba443145f7968a25343e6459b95b60a64356442d82be2cea207c9f514b50ce636286eb05331adc74d416f85a208f209ac59b0dd9031e13280c70b3e1062079cb3901e6219a02ccb3d01361dec5c5879680772d0c01d827906b60d7c425820c807713e416e8b3f06ba0d8402c842d007609e409a8b45162e27c414c853f0f76239c0b742998fc61cd40da85f6826b2d0409a833900760d741b0813506ba2d1459f836106be0d6c22b82990c260e7c59e840f04da099c373823c8673115c59b829b092e24ec251839f105904d65a28b170eea24ea01dc35f026a220416e805909f210b419b813505ae04e459e812f06ba2d1413c88e10d2e0ce401d89f910e91a5e09a82d705ba2cfc47084f9033a23242d387a686270c4c4de8d6f06691a4613c82468c471a5c31140d39672032406986330d22081a3b9c6450152296a3b6c8c7134a18043a8c02709091cc659c8ce70f3e0a82394cd5b03051c566ad85a8834329cc2ce81a085c3016417046f7925a1e12242cdc314b512062428b9b09011bce59e8dc5004e3734574462d8c5a2d0a376c81b167d060e0c189bd1ade27d236ecd5b069d196e36e865a8593174c2f886df10320b22375ceb7140d1b9675b8a088d5b3adc37b469f9d6a28221e8c7a107a11a3e3d08ea08d131dcc1e8462f8ee63a8218bcde5062d18066f28600894312846dd42f789420bda155c2ab1b7517c61558dbc8ba70aac17b458f8ba6163a2d4c5d30c5d0d3e2e98db886270c4c1a744b1862616a20c1c183069d073607981cc8213178c08440b7816e1c521a3c3f9168907c621c81f0851b03541464327868e0c9a028c05116790ee60d985f0835312c45a2411f8352047a17cc3b916810456067811485a30be4168414f81aa) (ReplayFast.packedGroup 6 0x98c43f884b1102015c46f83370b4e02b215bc1691efa0dfc5a08b43016210f426f84391f4a2cfc15b8d6f0a8e09c41d7454782d21ad478982631096151c76943839d2639fc4db82cb04750ade0b482b686ff05a435a8b45167e0adc05742af850215f2058c0b10d6a2d145a08169167e0adc05741c99ede3e7415784bd0b6212a41a240b5920a1e92058c169016a2cfc05882570d6a184c59e8b450f522d0c16e8add041a09ec13186e7110210d449883bf03920f220ebc30905ad02d60b480b1016a09c41c141d18e321c4c3f841cb9f4a174a05acd6f1e262d0c26f8f7d06fe1ad45a28b3f015e2b740b480b104ae3b4c2a38fa509d61b9c131820d0a861c8c13d81d703a2072c21a819b135202d41df802d10aa14e444c83dd001626b22a3c5cf1d2639fc6f78d5b05d6370c59e85dd09e6108437a846311ae3ba45a280af1ece0a4c673818313ea17c42b78a85045e15d446185d31376238c3fa85131dfa3bfc22c8ef113820a6476e862d05950bbe59c841f05dd0dfe0b482b680e321fc11e82d700e10ade1ff8435013e150a12bc25712b9020659e8b871686020409c8099029108ee7438223050617f20aac8c3039a170a058c8c914da1ad45a2823b02d205640ae82d702aa02c4131888084772d0436a89f107f62cfa0aaca6d02c2057c35a8b4509c205640ae82d702aa3b4c59f8a6d02d205840af86b5168a13845a184df10ca0a6c7be8d6f14fe29e42e78e931e263e940ae8d5b05d637bc59e8dc30bba235c3d484f31dd208ec0b48b4302ba2e1c156890c847739fc05784211ece1bd4231837f0df2230c2e989bb11c61fd41178a850ade17c405c87290d5e0f846748cd30b4a08ec2d082050ada15e20f2ce7f1dd20b2c74386970b360a0c2ba85be837712a415b4155968605745c381550a9604e442581bb0d0202640f2437f8f522b745368eff0a8e159c30f837f0d9a1fe43a587d50f1e259434c85cc8d77149c29646b582d21b0a321c6fb1dba1ad45158642851f0f3c14785cc859b0b3413046af9ab60c4a355cfa50b251a7e4e980868ccb21644378b508bcb2d044f985e48af7296c3da8714821f043c2bd44999eca0eea093c8c9024d125624c8664821f1254087874087df0ffc3e883ee8d2f173c34f46798b9e2b6a321c8e310ba19ac54b87070c8519b6430887c8b7f16ac2df4665890e0d1232bcd5b03050c0637c87f511860c02321c49d1f3a190c1a245d38e16174a2e1c7070fea135c47189bb0b85190e2c984868c6b12a41a246219d26173c37a43779cfe0dda2dfc70711c6135c4dd82b71f3a16fa2ffc6f90fea17f646188e30bd71c1c4dd85d389ae170e7ce83450b7f164c25445ad8dae3e6a1a5c34b1f15165e44787088b1f3bdc78645759dea1bf2289cef51e1913ce2e986e289cf174c36f42f785ee1b7a26bcfd10e1912f67e886bc89533f4435d449d9fa61c3224ccfd30d79121e7e986ba8903020c310446983460fa2052c0a5168502de06280b681d31eac074424589ce0912009c013167504360c1810c851b1bb459f40c793b2031a057ca67015d033e067828c869f12045a0411f869e163a08ac43f023d030e061811485a30034168433d867a07321a7c313069d05a62348169168a001459f89410cd21afc55d446988d22d0c02c8b3888d305a400288d7167d113e21c80fb89d603ea220c8c908820982158c85f0c660ac2220c37d0f7d0fb6079819882d305a43d08b40878b118c37d43c183460ffc46842cb9cfe0b2a1cacb4515e615721bbce8706ee3b72158c5ad0d160f12074c63508d1001600280e9168610e45a0844b168a115c17c88a3167d03a600283c10d5203a41ca8ad90f5a1b5441e8b3705622cfc59e85f304e2069c1b689c516850ac659b83950f5a03a436a8b3f05620f044f884f2878303a45398395015e2cfa1cac0050ed22d0a170c30d09fd03a6002815f01d209c42fe8395000a03a45a08b370c660b821cac00501d209c40af85fd0efe2cfa170cb430a96192c2278b390cae0e043fe809b0822014c03181bb097d03a60748b3e848b15142ff4097812e0b82074cb3d01d21eb40028add0882121c3548a6d07da1afc122883d15ba1eb458b871711922aec15e89470fe214d428986c7029e0e543a182590fb6169c3ea85bf07810fb65a08b4314da2ce413c841f07da0bbc4368979162e07243758949042e0b6c15e8725097a0e5c42a8482890f00145a08b37168613ac07d877f0b4a274453688310ae911065a08683168503ee26b884281d300142208b4081232ce404880fb01d1109621c854b05a6128c24e422f9cfe3a4c2e7822e814b090416980a485973a1c1bb405991d60162009c01316862cf43098271037e114c0be81ed04790a661f08975090d0a0e774871b042a3bd2111cee90dfa3bd476981f4842b1a7c14c86e483ab107c1f44005800a2d145a18b3f03aa1a0c5a041d5968a2d0c36a8ae30512283a0e6ce93159e12620a4cb4302ba212c3b181d48113217c04440f98952124a002c1491686152c09c87ad167e0734002875504e218c407c87f10d8e112415841cd967e08544a481cd11921afc3c041cd96722cdc10a814901360d8420f8b43084a19b4029854b10e6088c0dd84be81f31eb43aa85c116822d0c31880f906ba117207ccabb0cca02742f54005800a2c5c07c89490b06))) (q (q (ReplayFast.packedGroup 6 0x35bc59f8b4301f6339c39383d1055a1b9c5dc868309be3df44e88f1314da2c3458988c90b4a3d9c52c857f10ca3b4c231813f1e260bd404f82ff0fa207343f382d70aea09942dd85fd08321fd40418efd071e194a09fc435027e0f8450d82ed108e3a242e68184827f2cdc7698f13161a2c4c7b3832f03ee09ec134813f04ca211c3f385cd03621be41798154827f0cb41948323166e274453688c90b4a2d0420c83c3027e056a0fbc32d06520c8c59b8b1713a229b446485a5168208340ae887f05ae1f9c31485bb04aa080420c815b083a04fa0c2c2e70bfd04fe09185ef08fa19e4292879b0a06247a08cc4391685020658b8a6d161a2c4c59b88c908ae16945a08b3f13a228fc09f854d0ad629642bf886516862ee4040818506520cb408c4185886a0c5418c811881032d0c59e854b04e2069c040820c823328fc4a089d113c629b431888c90b4a0ba4223847f030a08fc297814f08fa048c1e18747108e04645a884290d4a19e2094c10916762d0458b8b430dce0ab4094887f05ae1f9c2dd87b304aa096c209841d0f96120c1948315086907be11a80ea827f2cdc389829d050215cc17485e90c1615dc59e8419036a2a42094cb4105fe057421a820d07e60ff4194832d04f609a426240fb8dce0a4c0ae8700811b04a459b85a5108207bc07d873b119214c453689fd13f6195459f89d104fa0dc409f808d0cf103ee59d810916862d0421c80fa83df2c5c094417b836200540068b3916821b9c13c841f005e1f7c343807308b606741ed817b07ed07a653688c9128a1b6c0a6c14d018104a659d810902522d0a0cec1e903de0d3a0a6c895057504a659c8b410dce0a4c0ae870082132d045a18a870212053459f8a6d0251042666884b11b5e1b9473f8def08420aac6ad831302a22a143448b4116762d0c0a68109167e36dc7698463166e1a0c46487410c261cb431888950e1a213c423819d167a371401381390e7e152c6e689a51f4a24ec11d419d888e12ec3664109966e2cfc4e88cd1096236bc3728e7f1bde10840a68b411686137c59d8f670556356c2d2831302a22a1434481091dd21a0c0ce8b411686053459b86830b4a2cfc4e88b3b14da232445c87a5078e23cc3a08b13161a303c318870d0e7e211c59e842905d20104223823f0352053c4ab895f12d2141c32e419d9f4a23245898b0d0c6229b438d870d0e5a11dc42385cd085206744a482811da6138423189051efa1be411787f50acd06763418185167a09c40d38628830b111c0d44109966e169459f89d1029a2504464874116262c34607812714da28fc386872d08ee1de442385b7081a10a456683750cb20ee404185e902120a0411481850ccd05365a18b41029a1a0c5a2414d829a067458b88c9166e14c42d2884114da1cec32a861b13a22cfa0a6c14d0ed22d0a0a6cb37167e27440ce8b3916862cec2d288410356232458b85310c261c5c536847703ee1de430d8895029a0a8c351863714be122c53f8b51159a016422886ea833b2ce459d8b4106ce2cec5a185d90802232459f8cd1096236bc3728e7f1bde10845a086e719d2137c7b382ab166e356c2d2855314da0c4c6b78151066a2a1430386891d0e1a3c2cd82230d06067416582830ce116fe6ad8cd1166e103c2df46719f4a3df42b345d9966e100459f8b3b16822d0c59c827900b21a0c2ec46079b5e33446ad83131b6e2cdc39386710ed9067659c80970339176657988c90e5a249453689d10b4a11dc4a0820d053a138453f88fb1202181c2ec884f108e18a45a881b50351100659d82951671067644084f905ba10040ce88ee8e83232459b82650e1a225430940e18c660382345c68b1525038642f80e086cf2d1428e81b3052605740ac854d06cd1cde2588daf0556356c18981511b6e1bb457482991176047a398cb3d027209c42a08ac08e5b16943d3422594460832049c54b034e09c409c822501251c9e6d78d5b062636dc08f833307a726941e98daf0eda26943708298884f0d8c1b484268e37233c102470d966e27442d284190bd217bc14085d8823b26ec7ce84d502391c2601d87c88dfb3bc42e78a4c8bb329b450d81f6858b37646ed85d903a6203c16246ed9b5e231c3404097967209e404b46e58556139a07fc0ff01d90ea61d48b448dc733443988b368dbf1b1c59f46d79b5e116443d86c70ee51b361748a128d8f15a448d861e8d2f1a5c13946bd86fa19f235ac4ef1f391a6678983008d032ba43a883168c933ba476e8ef110ba135422c887b0d6602a407545d782063b72139cee9050615d42fe4245855a08f2098c41d0489028e0b3820c809b2ce413981a70a96107c4ca82b701360b5c02680a3085e087c09885d6856f2ce4139864884773df40e68e93159e3c4c7b38e7f059608ec76e85db0df628ac46188e316821a0c15b467986fa1f94130434b9ede0d2c2e184d7068a1cdc254462d888e11fa11dcf131682137c7b38683047507265a08f6709be0722313c8a314e622e2309ca6d117117ae7b8834a81d73a4c07545c39efa1c2a2dfc58b0b5115b626f8b428acf3c4c2fe437f968a2bcc1bf4547968a2bcc4c7437f9282189a1a0c34105e10ade7be8b4316823d9c26f85ea82d32b3c33c40b18a76124a057cb43167e1ad45a28169056e1a540578b41016210f421f8a6d08360b7427c88c90a86) (ReplayFast.packedGroup 6 0x9ec0984095968a1ea459b85f3181e2b6401b88490daa025453387fb05ca191c3fc87dd0fb21f6c1c280c7166e21243d486d505ca2b643fd8a67012a303c01b81af013e043459c82e901fe18c43398a030269031e0c08b3905d203fc37387e7018e23345d382ff05ae15e41f487670862043a063c4350c1a031c0a041818526056408641358c1a267a086ca8302ba0a4a07fcb370d2611842b9893481432cf41388b430272152c2f98ad910921b5431881a703ee084c1b6809912d60004215403196762d0c2a58139012600c2048c5c51679012e3fd80a0805f2d1459b802f168606d459d87a90ef62ce459e82710272152c56081f70f622324536852d0a7616e431c80bf03b100be59d810d168600dc5a08b37167e0ab45a285f3109206043688b39083e09e404880ff08ae04d4025845b09060cb418c833107d60d7c425863f005d03fe5a28add0d361892025cb39009603fa09acb37167e274401b8329062a0edc1b083ea821b2d1459b89f10ea62cfc061894903e100ee4f0866c806f00ec0d980368077079401d810d02690796086803b000a2cea086c03703662d1401d8b3f15ba00dc08689410771043601b81a70219071e464872c8137238c1aa809a821b07947d281c70b9e3a4c6f78e7f19a212c46b786af0be2139c21086f50d4e2a144db8adb167e00ec59b8b431efa356c3688627066a3c4c6748b411ece043426f88b50705079659d803b167e1b4414a8b38839329b42d0409b869606f404d41c7967e00ec368803716762ce43848309060a21fa0bfca970e1605fc0c2c593092905fe7ce8f9f02f715b424c416191462b5c4d8403b82aa2cdc3138b3e806f00ec01b8161000a2cea0b0c17b006e00ec09acb450f5a2c5c59b8b3f15ba17cc159855d12820c7432c82bd0caa26243c6403b807605ec5a2815513e200dc58b873a82131b241ec403b82f62d1401b8b17006e05ec09a810900762cec0028395167d00ee5a18b3b0ef605ec01b813502122cdc01d8b3b16722d140028527162e08b40b0403b826a2d0459e8b3b04e210b459d8b3d168613ac01d41618bee07a209acb370c4e2cfa01bc037166e05543138b3e8137238c1aa8a970ba5018e20d87f280772cec2a58139084a2b0410540398a8a00b201bcb3b006e115c09a817b168a2cdc01c803b0d762ce45a1854b0c960adc04d842f097d00ee0bd8039167a235c59f4039806e2d0c59d8457026a058459c841f007204e42a582b7052e0e0404d82d5097e018c22d83f7103e05fc2ad403982f62d1459d803702c22ce467489f11ece303c6f78e7f19a212c46b786af0be2139c210803b1d26173c37a8f13026a2cdc2b78a85136e356c19a810d116a00e43f68fa482c31b4459f4037806e2cec0b08271030a1b4459f418596722d0c09c8b3f02f6235c2ca4161806e05ec5a28b3d0f52151c59f403996863df426f81e4806f00e45368b370b4a212459d88c9006e1b4459f4037967228bc20f816102ba05641c08a1b05ae11a4330803680732cec01c87ed16721b4459f403999a22cdc42480390076173c6f78e7f09622cec35785f109ce10842b78a850d123a4c4db8adb11923d9c789813502f63e940e48691083e05840ae815914360b5c5a18f7d08d2137c0e381850706162c67486dd1169072659c86d1167d025e5a18f7d09be1c1c0e4403b9676088c59b8849007623243488709084605840ac8a1b1102061404b422396721b4459f41fd90921b541b64039966e00e44e88b3e80732cec59b81fd0d2200e459c421f8d162ce209acb3702f62d145a089f1026907f60b081fc84032d0c16e84f9092507de13889c4826b2d0456c8b3f0abe17cc4e88a3512921b2c4d98135121506165368b3710921e240c241d996820be444b81f0830b2cdc2d28849038e07620bdcb430d062d040fb8b3702f62cfc2f9818483ef07dc550853f168507de59b8b410c4e2cfa01ccb37007207f20f8c28103f907a615286b083b309842f6841880732cdc2d282b90072179c14041bd8ada3d92044c08916710676114839a830b2cfc236828c82f7055459b8627167d047676e811c82b736bc6ad8dc30b522cf42cc8918823b1acc778858f159604720aac003168a06cc0018b45168214741ae83d6827f33446738714825b015c190403f8a3a109c01f4129837a02640ec821e811b1b9c42587d10e9d020659b8633108224d2039cb3d04e2069c096402f96820ab459c841f0dce09e443f8073047a00bc3ef817f02f500be1288b3916821a1c017845b033901ae0da81a703661602001cb370b4a02040468b3b1682232453681290a621d5438b8b3d168609c427e81390a96069c05f806b000604fc59f4129811a2cdc040810916762d0459f812905fa057c0f88b4282532d0c156812904d60ba44258b3d04e2083209fc9d10da619e2094c9d10b4a14b40f441199d12040c34b4081811a042459d8b4102522c5c5898b0d1e26020408c8fa51ade2cfc5a18f7d09be1a0c07d8ce7027e0a74112808d166e0ba466884b11b5e0aac6ad831302a237bc542865b0f3e1c9c1e889d114da23242d285cf16763d9c14e8281041a030444a8271115a23dc6e185bf11fe0b147498645159e3a240818adb0d2d04fe66884b11b5e0aac6ad831302a22c5c6f78a850cb62cdc046879f16822cec08481290102115c08c8ee91f4a)) (q (ReplayFast.packedGroup 6 0xc9a048c00306ba00dc5a1853f055216ec21881b30a2a14bc21d81550ec23c4c66884b10056339c59b8b390f3e195c2f88d6f05421b7411c811d1bde25c40708091043e025208ec00306ba00dc5a1853f0552114c2dd8413083a10c40d985150a3214bc769893f08763d940aa87611dd236bc7898cd1096200ac6738b3716721e7c32b85f11ade1b7411c8b3b1f4a3a4c7be8a85039a15d446180910cfe03fc12a81db11ba370c6ad815b0966376427d80eb02061c1c08e41298692188207dc65b0c410256376801d148a1cda048ced3039a2cfc7b28ee91f4a00ac59c80031efa00dc59b897101c2087c39783010b1204f2042c6310a46024a01dcb15007500ae0018abd006d000e5a28003162e02440aa800300562d1459b8b3f15ae2504494809516721c5c53385a5010902565a2809102aa2cfc56b802b0006250446c8b3b00b22d0a048cb430056000c10e8b41168a2c5c07d8037167604a459f809501222cf2094c003166e2d143d68b1700561aec18e8add167d03ee0018b4516762c5c59b8b390056149c3d682090fee2cfc4a0858311d1000e01b800303022cea001c0fb1682000c59d8b43025200da07dcb3b01f6000c5a18129006d03ee59b8b3f005603ec5a24129834e0ab407f400380562cf45a28b3f0252235c001412980562cdc59c8b4515ae2504318871d0c59043e59b80fb95ae25044e888a3100e2b1c46486bc81373344673872681331c745144095968a2b743d4837e8123107c16a82ad0121024e53382ae8037007c00d8b43025e16d2015cb3b00562d0c0498037000a055402c82490bf1024e0158b45162e2cec015800502aa2d0c01b8093089e0252049cb3b005600140aa8b3f16722d1459b80811082024c2e08b3d16762d0c0d3813915ae2cdc319803709d60bf40af89f10496043c169860d09261d6c2e48160812b17045a24093968a1edc32782e901861c42036cb3b168604bc03683f680572cec0158181006d00be6ad8daf1ade2cec176815b01260a62015cdef19a212c459d8d6f0d5e17c40178daf02a22a146738b3716721e7c39380991d262b3c32d83d1028200ac7d28b3f1e2602547748f7d168600dc6ad80fb1eca0ab404d8b3b1ab636bc6f78d6f16860bb40ad8d83003a198c2a58139012626641208173017d026e7448103050603fc10a8dc30aea026c08c8ed281f703ec76941199dd23b743248ef10d8e217207fc67f0a9604e41388129085503ee6f78cd109621abc2f8802f1b5e05445428ce7166e2ce43cf872701323a4c567865b07a205040158fa5167e3c4c0aa8ee91efa07342ba80fb02d2040c07f40fb9bde33442588b3b1ade1abc2f8802f1b5e05445428ce70dc62cdc59c879f0e4e196c1e8809902823ba42ba8e93159e00ac7d28b3f1e263df45a18119026a17f46e187f5012621ec6ad85d4813337bc66884b1167635bc35785f1005e36bc0a88a850cb6339c59b8b390f3e1c9c1e880371da6118c5a1841b021a0bd427c82dd00563e9478980951efa1c0c33f843507c6095412d83f306be356c259842b1b86056c744868f05ce02647b286e7047a04b4179402b9bde33442588b3b1ade1abc2f8802f1b5e05445428ce7166e2ce43cf8727039e3a4c567865b07a2050401b8b43012a356c2278f6502be093c17e8f131dd23df476981cd0aea230c015867f048e10d46e1815b04b609ec1f98e89020612cc1418edd0e0e238c77889bb1f3a12f407d8344839f2cec04a802b167a00dc17e8435167600bc59b80371686113c5a2815513e20bf459f8ad713b2073c42d8a4f100e19f4465837c82d32cdc59c879f19ce37bc6b78cd10c2a356c176410f96762cf40fb813904e2024c31c40959ade1b8c6f78cd109621abc2f8802f1b5e0544542865b1b6e069c6e18dcd07a60f4404a84631da502560178d6f0dc633443578daf1b6e37bc0d38dc31b9a0f4c04a810e82833a4c0b44095805e069c6e18b3716721e7c6738def19a212c459d8d6f0d5e17c46d78151150a3ba47be8b43006e113c1568fa51e263b4c04a8e93039a15d40a0815b0205050659b8b390f3e35bc6738daf1dd2334476e8ef10b1e026c203885d08b221ec36f80a91ab603aa09acee90aea17f408c86d70fe9025616e84f90129043e6f78cd1096235bc35785f1005e36bc0a88a850dc636dc0d38dc31b9a0f4c6738b3716721e7c0ad8e890d1e356c7b28b3d02aa3ba47be8f13021e00dc04f8b3b16860b7427c87030129043e7498103042a0a0c2ba85ab11c626ec2e181351eca043c7d241358132026c7c88f930c2a101c4418a2503dd043e59d815f1e2600bc01b809f034e370c59b8b390f3e339c6d78def1ade3ba47be8b4319a2083421a826904f60fcc1fe8ed309663b747ce8ef1097a0d1407dc4a90b623e647c28f6f10ba1b7c32440999dd215d42fe82730fea07ac22c887b0dbe02a414f40958836027c0d881af10fe015c21a832105e500be59d8b43006e00bc5a080fb16721b4459f402f96762d0c01b8095167a152c09c8271021e084c04c802f055a10aa017c095167a2d0c59d810f03ee2cdc59f85f3168a00bc6078ad910921b54533869306da25ac38c87ce81ff29c407f410f812a069c59e4095967e00bc59d8095168503fe08c84ef01fd043613d8545095d03fe74481030506046404d8f911f26217425b861e818f) (ReplayFast.packedGroup 6 0x2cfa009cb3b00062d0c0178b3d0a8204e4110803f06ba00dc01d802b005e371459b8b390f3e36bc09f8cd119ce050459e8027117a000c02a85c11bde004c322809880ab00bc59e8003007e0d745a1845d167e15043b58ed319a212c459b802b16721e7c67386570be220646e28141004e2ba46d7813f117a3ba47898f650962195c2f8881909ce0d241e88b3b167a009c6b78dc51efa356c2e08def002601cc0e685cf012a29344618ef10a26238c4dd870b010a00744ba861514a604d201dc03b09e2146402a40999d26294202ac35d168604e42a082f50a360a1420d82dd040202cc02a84ab1401021607586b309aa037c1a888070c3d019e2e78a4c807f00fc5a1802f167a2cec09c80030a822cdc0df82710436019c59f85f315c6021441781fc810b00fc0018067005e2cdc0158b39167e2cf40df8b43167609c4576809d01d20212033c037007e000c0178b3d037e2d0c59d827115da019c3988f1319a200ac6738b3716721e7c6e28d6f028204e42a084b10cae17c440c84e71efa36bc0138449027e2ba445e85cf1ab60d241e88b3f1da6176c09b845f10f20a642e082fb075203e47b280e080cf019c1d685ba807f00fc001802f167a06fc5a18b3b0272150413881dd049900fe59f85db1da600bc6688b3700562ce43cf8ce70cae12c46f782c90be22064542800316762cf40df8b430e6209c478981391ade15046e28f7d1b5e026c0138449007e04fc1e88645026e173c6ad8f6501f221e414c86c502320f1452688c314561c1c47189bb01fe02641a2810f090d052e0df81e70a19050632b81a081bf03f40848099068a037c7cc81bd0b5904760468240805f00bc59d800306ba2d0c29f803705fa04742258b3700562ce4275815f1086136426987550366093c27a8517140209ec123413581fe217404c83bb068a3e6406f402f806e00bc17a83f9000504b620485588157117c055411d825a00dc17a834681c3230c362811c815703e436287f511c60d545288a4d1de2217454b870b01c202ac1a240858e3a0212055c48701fe05ec084405589f20bd428d8055015504b65a18769005d047638387f501c2238c1a289bb01fe121a08cc32705da3a2414f408f86be06c404741119f3e12f2084cf9f0d55040e7cf85b081ff3e7435540fd9ee23e1207cce890d1d037e7d280de81c33e9424e40d59f4a135a04ccfa50d19025e3568574812b118c2ba409195b61be2040c6ad0df5018604b8b4080bb07dc59e404b962e0a4a01dc02f167a000c0d68b431676012c0178b3d16860c0c7b28d5b004e33440158ce7166e2ce43cf86571ade1b746e28dcd1b5e04fc45e84b10be208e43798ed3039a2cfc7498acf09ce04a40a081551dd23e947be80810076185c00e861514a61a62025c27103da0cec215403b80562ce40408ee90aea3e947498f7d1d12040c1418edd0b563bc478988e302fe26ec42e870b027a1ad40c2402f80062d0c0178683168100be01d802f167e00ac59c8b3705d22b644f880030f522d0c341884914ce1b542f2804a805f00ec59d8155012200dc0018b3b0076055402e802b16722cdc59f8fa51da6299c6ad8b430d063d947748cd10962339c3cf86570be235bc36e82391bde2a1404d8daf01f605040e685751e26230c236835d1d262b3c0d9853f1efa19fc2dd826504aa096c218841d082612cc3838095161a2c4c0308b3b0cfe096c12a8d5b1bde36bc6b78b43005e0bb40ad80e31b060cfc09c899902e60b4c07c40619d12040c1418edd11c63bc44dd8f9d0b1a3e647c28f6f10ba046414780611b861e542cf896f0e8902565338b39167e0ba456b89f1010a15f406a88d30fde226c3b385e5053a251448788fb074e1e2c399872b0efa07042e8840881232cdc0158b3913c627c459f82e90e3a18c404c80850502111c0a785550d92299c59f8ad7000611b40d989f100562d0c59b86830ac6024413287e681231b244948b3f1672052c088874906ae04dc32687d70eb9018609e828f100221640ca405d807617040aa403b812a000c59b802b00c22cec5a1803b036614fc1ae80910a1d00ee01d8683168100ee59c8633031a16cc307885f044e00ec59f86690f460ac441f85f313c61c7457180fd110a07a41c683730d962c4445788a112521f542ab836b0dee22244ec805d124102560308b3b00062d0c1ae800503661434048c1f30cfd01860158091012a055459b8b390f3e000c5a18b3f1da61c7423180e1013637bc38b86311082299c319885f00c206cc45f88370a4608fc32886c9071a14fc1ae86830a3e077a070c091167e055407081091bdd03860488b3f0bb63b4c66884b10056339c59b8b390f3e195c2f88d6f0dba08e454281cd000606cc0aa8daf1e262cec7d28e931efa2d0c01b853f06ba0cec28a893f0a3216ec20e8413021219fc07f825503b623746e18d5b02b612cc6ec84fb020603ac32140959b5e33442588ce7166e2ce43cf86570be235bc15086dd0472139c07d81291bde0ac4070809482131c740158b39166e18cc0c680610b66042411f40919676000c5a180370a7e0d740d98515127e3b4c2dd85190862107420980911b5e3344258802b19ce2cdc59c879f0cae17c46b782a10dba08e42738003006e03ec6f7897101c2087c04a81288123118c04881a51b5e33440158ce7166e2ce43cf8d6f1ab6)))) (q (q (ReplayFast.packedGroup 6 0x83c13b885f0499010e0218def10be06ac0278a79020e018459d861905b2057c02d80cf0a9d01865a08003005a0f8c2188af30d522cfc774811b008a3c4c2e78007024e2fcc4fe814f027a25e403680df1da6232421a81a3030a29b44b480431bde06ac57880c50176013c53c866f10be180c5a1843909222cec1c9843280372d0c21c801b081605fa021cf67000602bc6d78d5b05d60aac673818302a2139c73f86e91d261bd422f88c31efa2a1411787f511c626ec030885d1de2293428289a50f8205ec59d402d80062d045708b3f000e1c4c5f989fd029e09d43548a6d015e017c5a18439119201b412c8979061e0c34266810902621c8c43f80710e9a029c03a86530bc62c5c327809d00fa2cec063801b08161f2c12088b308ea04ec0d1820f101a25a2003c00315e62d0435485cf1cfe3c4c5a184391ece23240578daf1ab60bac155804519ce060c0a8806d04b2046c7748f7d17e625e40938007162e2a946f780df150a3a4c07d802d02be2cea016c74d123a148400481af0362370c5d982d70e461f047698611045e061404a89a5118614140708a4d11c63bc44dd806110ba294c0238b3a800f000c3548b4300da001c13386bf005a29b41ad8181061a215421a81a3072d00b643f85431675001e0018b4100be2d0c21c88c900da09645f989790fe2001c14e8a4b0e2e1d343c1891d041a2cec00481af036213ac063801b04d22ecc16b8723099e0f9c02389a909a20efc0cc802d079a03d2003c00316822d0c21c825912f2001c0d189d1086a0c3c1868b3b0dce102c391807101da1042003c7f100061aa40938a6d119201b40c280a5047e09ac1748cd30086001c0af8b3a800f09ac5a08b43000e1c8c3738b3a800f2d044bc80df1676000c5a08af31da601b41748cd3015e1aa409388c9030a173c6d78d5b05d60aac0228ce7030605442738e7f0dd23a4c37a8a6d1e26017c5a184391ece046c7748f7d12f2205c063801b081627fc6e1810509a21f042d4833315d222f41178505012a038452688c311c63bc44dd806110ba050477f83cf1bde001c0d585610976222a021c003015e36bc6ad82eb05560114673818302a2139c5798b410d5239fc3748a6d0b9e3c4c02f8b4308723d9c464806d02363ba47be8af115d625e452f885b167635bc53c8ad3102e057c06386e7081627d43508dc30e4615ec08f8343062e22f426886890c5e0ecc769845f0d8a230c3fa88e31376018442e8ef100a229340ad85051bde010c74940f5846e0f72076c07508e9037e001805f168610e416e830701ba105427480df0e1e1dbc24f8b3b00861dd2067c5a7114902964fd8a5f019e06dc47d88f4808b000c08d8b4317e62cfc0768bf300062cfc12c811b014a04c416d80f502c602944bc8b4300062cfc20f825901ea094c0d781b105c208f40228b3b09d6006c02980f10331058e1068163168104c6187830d099a2a3207ac41f0ede0f8a052c279167501b65a18b3900da2fcc5a1800316722cfc08d80ec80db01b45f9800316722cfc08d840300be085c5a0873502e21c7a036c0f512f22bcc03680a5167503d613f813081db115c26584c90872113416d8b4114ce058c0968267014d029659c841f000609645a184eb04f20bbc07a893d01e603b40d78a8b014901b65a18b391676057c275806c81eb03d400140e78ad2039a0c2c5690dc2021a089cb4115ae29cc0894181861a229a089cb411146044a096cb4115ae1aa421a81a31212228c26387f10b46232c096417f808e09020bdc8171b8505ae3f88734802718bc09f80951186004c0754163962e1cd2023c30f02c6011a0a5c8c914da052a0b4c3130f8202bc6d7416189e6139c2ee8daf055505564ef84888237232408d40d384b200340378075013a034a0a5c4bb0f490506774885d09aa1b5c239411b800625e45568aab152a2a9c0d98b430d062d0459d854306de299429d85b9122e09a413d873b1686000c3418b4114ca06cc2258ae109ea14dc59f8519169e0a2c45183fb100e12b409183d50936046c21a83e9074a06e4391413f867a1adc362407388be01ca070c50501c104de2d5835301d503f622f86c501f904d63e281d708690456117802b88be00aa057c0af1675042608a840481ff3df45a18b411ece137c4dd81ca814312a407f80a10211046646684348223189c669410f820e0b32081c45f03ea03f646187f511c603ae5a18f7d09be00ba074c60f15e62052070cee91da61bf428940df968613a42e340b394561ee42c740ab99ce356c4fa840f19ce2ce452d831f0e2902067498acf0101026e385809a814306f41dd409b81fa04441a284a902063e640de85ac813326942c88090812f128417b409186721eec2428600810b1b9c122401391c61fd428986d70025009e6e28b3d004e13ca039c7f500e502062e780908057230c01540739186238c017405d9d2604a42e780aa80ab0bfc1f240518b5e0ef201fc08112fe025a017c9bb0b2e00ba01dce930bad00be06a80ff037500ae3fa870711c603544dd80ff0c69001622a850a80070014001802f1686112c02840138b5e0ef47784005967600140018b43168210ec0aa802f167a04e42a08037035a117428e836906c605ac138821b158207840468838800b00ac59d8b37167200bc59e8003168600fc1ae8013000a06fc02e814b0142) (q (ReplayFast.packedGroup 6 0x2d0c5f9807d00462d0401d800b168600b40018b3b0dce2fcc08d800700e2008c03e8d5b15e63ba44bc87d1008a3c4c1758003015e36bc15584e712362d0c37387d10982370c1bc812f1276339c0c187c115d204a412c809f024201d40fd852b0bc601dc76982ad06be0bfc03784a5003e3a4c26f8f7d007a2d0c27284db0622140a01ec03d1dfa0f3c1c7881c807b02bc6d782eb0556246c1bc8ce703061f0457486631ece01cc19e88bd14b627d46b7403b967201143208084804727c401d401f8046007c0c7815680771cd406189490125002e789897915e62cec5a1802d025e24ec74984a5000602bc48d866300fa0ffc0388d5b05d636bc15584e7000e046c7748bf30b9e23245368031014235bc6e18f6701720de43e08ae9025200f403a8ed3010a190467389f514b622f456780fd1dfa002c1f5838700760f2201ecbf30236001c03888c901423d9c4bc8af3167600c46e18d6f14da173c5a1802d094a04bc001891b0cc61b9c03e83ff1ab60964774803d06c20b5c3f482e90086020201ec2eb000602bc6d782ab09ce0de449d80b90f822ba40948f131d262a741f58ce713ea296c45e8acf00163bf476980fc80172d0c005838b0077115c058402d800601f41ff8b43005a00ec0d8808f06be194c02d803d0482116c16982b5011a0c94178838f07d5023603e831b00b7000c01d804506be01f41ff8b3b00b6098a040c94514da1b6c2d289d1029900ee5a1807d00062cec37383ff0fa210d2016c0a5168601f457982ad000602bc59d86e709be01c46d78d5b05d60aac003811b1dd23df45f9897900f601d476987d1010a05bc425808d04ce190451d8e9314220904673818302a202dc5f487130e2e1fc40b58def1ade00b47b38a8501f627d466982e91e26123c039853b067a02fc04881771b0500b6038811b0fc6216c7b38ad3000602bc6d78d5b05d60aac0c181511d2601c459d800702362bcc7748af115d625e446480310e761dc46b78dc31bde1a8419a87c1150a026407d815b067a020401d802c816f29b42be40a5968601f4156800316761b9c1ff825912f2115c554840b0086029403d80750239029623a8549011e090203ec00300e22cec003825902362d0c5788aeb17e625e44648a6d01422d0403e8def0e2e1cec0d587c709fa115c554829b014a193c33a86bf10a220ec4b982bd0b0a052c25d89df0c1215842d388f5016e223203ec00700e202ec03e8ed2814b029400140bb94da2324357872919a633a431882e9057a02ea03ecbf30236001c03888c90142000c0578daf12f22bcc0038b3b00e200c46e18e7f1ab60bac15584e70842054454286891ade046c774807d19d227d47898012814327c439a80c312921b6a03ece7f1ab60bac00180af1b5e0aac273842102a22a1434480071ade29b4464807102362bcc77480c501421c6438987f11ece2d0400180af1b5e1f046ad82eb0556139c2108151150a1a240038d6f00e2046c5798ee900f9031605d8cd3066a3c4c00940bb8b4a081417486da80273d9c5a08daf0f82004a052cb3905de09e41f640a1800e01c4536857d15523d9c5a08003015e36bc3e08d5b05d60aac273842102a22a143448d6f02362bcc774807d8086334c789833500270264009403194da232400182591686069c26081390aca09c44eb857d09fa2d0422b8149006101c66ad82eb000602bc6d782ab09ce2cec003825902362bcc7748b171bde3c4c3f388c904c606bc0d3804f1b8639fc2108d6f167e3b4c0938071167e000c59d82590fce013c6b78b0d1ab60bac05c86af0dde334c25d81c680e305443e0806d150a1a24028809511c60d5401240519da62cfc77487f501661b7c4d280e100a23a4c36b88810e121c12036ce7f02a21f04542822f03ea106c44089a50c220612012c0031e26356c0578daf1dd23df407f806d0c4e334c35783350f82026401285cf1cfe02bc6d78a4d00a21414749841b11021c2430880ab030a1912012cef110ba0504529888100c60094470406d952e1c2c06a80a10689019600180af1b5e12840a88a6d150a2ba46f787c10e2e1cec6e184c308ae09c40184061845e01ca02dcb39002a217c069404f87fe1ae2022c1b100ea0d7c03240438c6209b2016c7f51de204da003cb3b00860c3c133802d000e299c4f88003025a2cfa021cb3f005a057c0038a6713e2000c464806d02362fcc4848043061a05c405386bf02d5010e21a83c1025900b65a180c702be00b40038a6713e2000c464806d04b2046c5f989790872017c2278b3f15c2189c56b8043168610e40af8003015e0964187801b068601ec23d847903f20332021c043061a05c409880a710b609a438b86bf0fe21f2c0e185548087000c5a186e70872057c1f1834308de207c1e4823d10fe0e9403a8652805b001c53389f1000623245a1897906c21dbc1ad8249014e2cfc1068267061e2b5c09684350d5210e40d185e1086e242c45181430b4e2cec2fa832b0065001e00188c917e625e45a086a914da2cfc003827513fa053c016835f05ae1c8c3608969050e006c59d402d92f22bcc0368b4100062cfc00380df0d52049c5f989fd029e04f413a80c5017629b42e78f13168610e4464804502363ba45788aeb005a10d41f181a31da610c40c289690c06010c30180af04b206c403a84c10ca6178c1d2880d0922) (ReplayFast.packedGroup 6 0x11601488cd00462d0c0098e930076000c00c8b3f1dd200147898daf1b0a360c0cf84fb0042173c14c86e1007a25e42a585450a722cf46e18b4f0a56011426e804880b7233412c897501520cfc143807b011e1f44043855314da227449181a30cbe23c201ec00304b2102c22b803d128a219405f817502da094a02bc2b50681012625083790cc600745088b45012e39fc05d86e90f821bd457489b71da603f47b389d703a20b02014c0231686000c59f825912ea36146c18793033e13ec00e805b1686000c59f80051b0636140cf84fb005200f422b840b0a8a14e402b40299686128c169800304b2360c02e845700520124129405d8076000c39d854280b702a403d805b050e10d4464804f0d3d016e2f18233086a26a402b84030586107427b89a680af10d44d48a30809305b40b98496805305d40bc84968027000c59f801300f601d40548a6d059e00a45a1841b087a1b9c27c876302de220402b88e1066e169c46480ac8053000c6c28d83033e13ec014403d968a06d40d38535000e2cf2009c013000636146c1819f09f600a620d8b430dce13e416e810d026a1c3c4a840138076000c59f8005168a115c009800d04ce00a459e80070a6a1b6422387bd136603044888944802700ec0018005168a0064009800307fe1fac01e82d6802739fc22b8023167e3ba4789825912ea35bc6d784a1012e356c00e8b43030e10f43b18b3d1b8621fc3438a45000e0de41088ce70a6a1ba4769872913ea1edc0a98def15d2004a014c271168605f43b140198032115c0028b45007600a44a7894d05021ce2014c01908ae00ec001825900522cf40058a6d0af900f621f8b428053006422b8005168a00ec00189751b0a360c3c9800710b6142431586d90f7a2cfc2478955159a251453f812513b600a4536857c80530dcc003803d05022ce445882e301d100660028b450076000c12c8029167a002c0248023000600145a2805b00522cf400c864b015101265a08a67094d006612c8663003a008400c86ff067e01245a081230a5e299c4f881de807b1c5c01e4029800a2d1459f89410076000c02d807300ba00a45a080050c1e2d14003807080ef0d842334029800a2d1400185c1005101ce0028b450076000c6c182ef015201cc4a08b3e80e72ce40028b45000601cc59c841f04f2096420583b101ca094a039cb4114ce27c4288857d007b0a7401e405d800a2d14003800312ea36146c1879306c20e841d18399073a2cfc1da87e316820174177840b01510176307806b08160cfa02dc005168a25d46c28d830f26069c59e800700b6183c02e89f1168201cc1b083a107460e641ce8b3f076a102c035833e80e700145a2805b00ba27c45a081a7167a183c0038003167e2504038c9751b0a360c3c983731686067c27d806b067e102c2a28539075625441f4406b93c6204202ec005168a01ac59f405b800a2d140d38b3d000e06d401d805b167209e40028b45000613ec4f88b431682107c17780a9081614e41d083b10a8a1a7420181d480b718ac4a7894d050229b42be4055800a2d1416d82e1061e14a201ec25907b500ee01d8005168a2d0c00184eb018e096440b8b3d000e2cfc60386a9119200f422b89f11682017c02d8054807b00f429a403b800600ec40b8b3c807709640028b451192001c01d845713e22d045a1805f089e13ac0638b3f00aa016e5a184eb0dce00746c181310e4605d4047812a80ab2d0c6c28d83033e13ec331801d086a26a40d18b4f0c3a14e41438198807718ac01d8242807b00b41214037804636bc67387290f8202ac300402b8c02269407385a88053150c59d4005800a1a0c5a1400580aa00ac5368003119200f438b835d167e00dc0d98b410ec2105c4518a5d00e220d400281a300e623d2002c03d00561c5c00188c906ba02bc5a08761082e3c4c41a8b11162a01c459f80550266334c0d9830b127e228c536803719ce18ec6d782ab09ce096459c87c5086a0fa421884130d7e049c2bf8b3b16863df46b7853f141e143419d87291da6147c144851902a2162423586c9027a001412c826b00ea13041c8823f0cbe2cf402d84ec800b00144258029122e1cf406580c905862cf46e1805b0106078c27d87c104c210246ec8a1f0cb22ba43508d5b06b20c9c30b8ee900b901ce5a089011246240c5a181170a7e147c2c440558056000c464803d0e2e0d740d9803707fe01cc5a081ff0ec2105c5a18071141e0cec21a805508aa0c6c06940738d062d0a01ec0030d862cea015cb3f167600f40158683168500f65a08683168500ae001802b07fe068c1ae81b316862324085846d0ec2044a015c073000604641ae8817167a09640d9893d0d8600f401b8b390d7e29cc5a1810b0d0611b408d87b7121200ac1f2872304d601d40dc8759047e1c843c8809d0ece067449c407396821a0c5a1405b9672180c311403d967e000c06d80d701b21aa42204037807a2af401b403d96862cec361805b007a2d04464830b04f2245c0ae81b306ca0012038c27710520e2202dc19716750116201825e807b1a0c5a1403b968a001c137402d968a001c163402b835e228c56b86e70ebe048c10c4023815e000a00fced31dd202547be8b4316823d9c26f88c3005603fc36f88e3134a0382009c6890025001e0038b3e8017069c2b2400780e22cec00380030236))) (q (q (ReplayFast.packedGroup 6 0x3c006830f00f202f438f401b8036014c59d401b80062cfc20f830f02ce03dc01985a70f2e29b426388a316822cec001841f001e003413c80ef01e2064c1cf801a80e3000c0da809100e1004e0098b3e809f000c12c804f00a1019e05580290129015e02b8cd2805b16bc03380f9027e021a002c005005901960028064809b0014026405d800a0172055c005040500a60028028809300140244055800a0152009c0050025007e002801e800f00140034061800a0182021c005008502a600280fc814f001408140a5800a03aa050c00501fd00be002802e813f00140d44077800a01da02dc00500b50166002805880af001402b409b800a1f8a028c00500a1012e002804a813300143ff4097800a1a145a24095800a14d2049c0050cf501160028044812300141ef408f800a239a046c0050c5500ee002803a8117238c043c0b3167d01ee31d82ab0cae0542011c0231b5e01ea042cdc31b5e02ac6738b390c8a039c0ad403d834e01f2016cb3f040600f4473802c810707d41e2403f8f9a00fa040c09512fe0f1203dcd5b06260cd403d407d8a86000a01acb3919d214cc01a4039968610e425c870f0072126a03ac075019101ee3e08098806300140188b4480df00540374077800e0dea013c161004d01364648a6d009901ce3e9874c80ab001c02a407182ca247202ac05506f501b6011853c80d302bc0014065968a1f0c2ef401380262d12003c0071689018605d8b448087010c5a2405d8d9e2d1202dc781168901660d58b4480af193c5a2405590a22d12028c7e7168901362708b44809703045a2404993f62d12022cad3168900f64f88b4480772c4c5a2402993fa2d12012cb3d1672180c33b8145040d007e46d8b448027004c59d401980ea1a1a009c9410026251c4a48019003e23242368b43054a07fc5a086e709be3d9c7be8003015e36bc2508097162e3c4c77486cf0db61e0435f886508ae099c59c8ce9009a0a6c13c8a8300b21ca46e180f31cfe049c76981510f82284452286e90de22ba4030401f8026251c4a48019162e000c1b086951262108c46686cf0db61e044fe859d120a17ea00cc0131282000c789846d06c2150c13181af01a200944718d6f1bde000c0578daf0942008423280030a86069c6e180af1b5e00843e0801f0006150c0278def015e36bc6b784a100522a1400c81508053000c2a1804f1cfe069c6e181af04c637bc0578d5b1da6189c1178cd302d2014200fc04f1bde39fc74985cf000602bc6d7809708421bd47898ed3045e007a012c361128200940018543009e232413181af01a2069c6e18def015e36bc774800b1ab63b4c09382eb1ade0aac05c806d01f60252012cf130cd6004c4a088c908da000c2a1804f034e370c59e81af04c637bc76981271ade0092010c00b0172356c175401d894205441bc86af0ad21b840e48cd2803304443574013802600644a0800304b22cec4d5801d0a8606bc16d8dc304c60d8406e8e931006173c73f8ce70c7602bc6d782ab09ce37bc21086f5086a274c7698f131dd223246ad8127030a060c3e0806d1ade26942828051149a238c7788021012a0d52010c94100060d8440188c904b22cec4d582db1b8600746f783e3083a339c21a89d31da603740578daf1e263ba4236800b1ab6049c0c28d6f13ea296c0a08645054e1acc0af825708062d0c21c878709a20f3c1a885eb1efa026a00cc3610006004c21a89d31006006200ecb3b00060b6c59c825908da25244d58b3d000e1edc58b85350d7e0af200cc4451681004e266830f061a000c0538013167627f4001805516721afc3f84013861e0c3443f800304b2029c2368c07167626ac59e80290059002e59d8003001600f40108005168a000c59f801d1b0636143ce8793033e13ec377801904b2002c13b822b10521d342a18263075e004c43f8069167a022c58683e507c6274c20183f50862107401d8b4f01c60a4408784710cc900f601e81b5105e150a01ec021000a2d140018b3f003a360c6c2879d00320964005803d00262e1c58b8b0d16261f9c131890d075e01a40458b3d07ca0f8c00389d30862140401d403d8006002c022820d000a2d1412c873d167a001c0108b3f1b0636143ce86ef00322c34589803b007a041c5a8858508520552022c005168a2c5c005402180422ce413c8005168a000c00e82590016004c58b87e704c6243403484fe80432ce40028b450096002a00ecb3f1b06002c0228b170006015c106817504f605e42a181af181e25d46c28793033e00745a183f70092008402e83bf00b610d201dca6d119200ea02ecb4113de0a2a024c01d0091015e001800b008a303c00c8a6d04b200746c1816d02e6232401d828716860fdc024c0a9096a116c1454045800a2d1201ec603101624e201dc9751b0a360c3c985bd05320df40d1807b028e1e92014cb1712390066001804f003200145a240198006002c58b85431675004e0ae8b3a80172cec01d8013167e00145a28b4113e2299c00182590afa2d1438c871300161fc43f18b3c8027198c00e801914223ba40028b450076000c78980231b5e128404b8d851b061e4c59f80131d262d0c7be84df0dce00a4466805b0042173c16984a3007a011414c854b07ea104c1e586e1167a370c1f4805706f23b4c1ad835f00ee39fc05d884b1ece1ba403286f50229) (ReplayFast.packedGroup 5 0x238c0438a4d1da5000659d8015001a000c00a8b3f000a2ce40008b3b02be00442d986a9167a09640398013000e0d6c22188c9001202ac02a801f004a182424088a90035005659d815f00222d040168b3e80032cec01a800d000600d459f8b3b02be0044354800516722cf412c80730026001c00a8001002e0d6c1868443032610d453684310346232409385710b7a002445480670c12181201acb3b02be00e45a0400d80062d0c006855104f609a40af8011006a001459c8b3d04b201cc003805f08721b9c16b823d15c201bc3e5809d0b960fda01cc011167e023c0204035967613ac5a1401180062cf40da80911239003659d8035167a00340088071167e00b45a08003008e0c3c21a840313522cf4006801100e2059c0028b3904b201cc0098007168613ac063843901320154464819b09c614bc051825700120b0c3e580390a720b4c1c381908083004c59e8007013100d6001830f04ce059c59e800d002201c459f84350806068c35489a9000a2ce412c80730026001c0128b3b005a2d045a184eb018e29b421c88c9033625a44548609012601dc0a78257047e1f2c01c82df009500b60098b3d000e023c04c40218116028200dca6d0065006603a823c800b001459d400b808a1c6459e80070026007c04f8e7f00da01a46d78dc3003a1ba4542868900c21f046b7812701363d9c5a088c9001618247698f13001e0afc77f8d5b00460cd4053808314b63ba4461806b014a074c47186450059003e59e8007124a249c33286770082279431e400580f239fc0078b3f00d236bc0058dc3167a008405587171ab601846b7806d003a1f0437480570d021a246e1800b00d236bc59e8021001e02ac38b8d5b00f235bc02b8a5b167e01843e0801d0d0200145a08ed31ece049c46482790036006445e8095000601e40078b3d1ade232402e8a7f10ca356c59f80130122027c02c827900d2002c003826702ba014c02d818b027606242c38035038e334a04ac2d71532068c0c240199e2609e400d8e7f03ea020446180a511c6021c1bb870906120c1400c405793ea0cd402b8ce88043000c13c801b00f239fc0078b3f002601a46d78259167a001c6e18def038a0934131884b036a0d6c04c808f1ade01b400e8f670042108454287c10d123c4c0118ed303ea020446180a111c6021c0688376804729b46e18b3d134a008c2b486e115cd022e1bb808a80f3000c13c801b0c82000c20f82d7003200541f7401b800609640d7815904a5003e001800f167614a400b801a80670df43d289690e4a051a00cc00310fe006411e401b8006107c17082d7069a064c43f8a9e801f006c59d80030022)) (q (ReplayFast.packedGroup 4 0x1c0058f13002602640478f671d26173c6e1800519ce18ec0138e7f00d236bc00e86e90dea003c6f78a85045e02044618d6f0e521f040118020801f000446480051672003c0018013000a2ce459e805510be29b4464800d167e0964003860900ca22a42408032801f1afc02d400b800600040088a6d167e232400588c9167e2cf40038013001a02640478b41112a012c5a188ff0dce01fc39281348017002c13a8713009a241413180d10f4a220416b85a711c1002e00088c914da2cfc0028b39167a002c304823f0502167405a804c8017003459f80051672002c66980971451002e00180111bde01a46d78b3f1b8600745428d6f1cfe001412c800f006e06c431780510015003e00180111bde01a46d78dc3000a339c03d8a851192106c73f8b3f167a001c009800d0132011404f825914da35bc01b862f001600ec02881af11021e5c031815d11c208342d3893904ba08c43d2400b9cfe370c0028ce70c76009c6f7842100d236bc59c807b150a1a242e7800111922cfc59e80070026003404c808f1ece2d04022809f001e3c4c15f800b1dfe0fc405489111226266c7744011801a000459f80051672004c59e80070156019c03b80490d7e123448a89130111003659e8091036a01f459d40099686137c7be8b3f0b9e1f3401f88c3005e) (ReplayFast.packedGroup 3 0x59d8003000a000440b80ab1686152c0184005967600f4000ced31676002c0018b3f167a001c009800d0132023c5a08b430dce000416882d7146500060018001167e2cf40038013001a02640478b4300d2013c0468f1316821b9c1568f671b5e0014673863b05562ce46e18e930086334c03d8d5b030605a40048003000a2ce459e8007002600340468b3f00860ffc12c80550e2e003c135860909021522007c003167a001c009800d011a00a40248005167209642478101001e007a004cdef150a00ac07d8acf001229440428d6e801f169c13380188017000459f800d167a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400a000000060000000000004000000089000000820100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400a000000060000000000004000000089000000820100004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400a000000060000000000004000000089000000820100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 59, 84, 87, 91, 122, 173, 174, 205, 207, 218, 230, 235] 0x8400400a000000060000000000004000000089000000820100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
