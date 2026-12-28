import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14fe9828c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be35c698c7)) (.fork (leaf 0x16224446889) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x104147) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e899) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1518f2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde19c31827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63d479873)) (.fork (leaf 0x1622b44682d) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x161ebc576)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15229c52889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3282d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1962ac45883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x159eac292)) (leaf 0x16e2cc53837)) (.fork (leaf 0xfa1742a84d) (leaf 0x7))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x181efc2a8)) (leaf 0x10e1bd)) (.fork (leaf 0xe21a433829) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x18628c41803) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14e86c)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619c31843) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e2444788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1546a128e)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422744a81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234467891)) (.fork (leaf 0x2022043e841) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc69873)) (.fork (leaf 0x17e2c4578ab) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x165ec4298)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2744888d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c457891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15e6b5294)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2781f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1887092ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16fed829e)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xca18c22825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3746689d)) (.fork (leaf 0x17627c4d893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e43b839) (leaf 0xce595242))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d62bc5588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1111c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1822844f89d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1478de)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x1021c43786d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1776e75cc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c66851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123896))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14c8e8)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bd)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1da1b43584d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c63867)) (.fork (leaf 0x1be2844f81f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744688b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14a864)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0x6a054))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1111a5) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1857032aa)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e29c4782f) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16ced229c)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19e32c6384f)) (.fork (leaf 0x106a0b) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x156ea6290)) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023fc7d8ef))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1a233c48851)) (.fork (leaf 0x14622c41803) (leaf 0x124898))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x168eca29a)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a23346284d)) (.fork (leaf 0xee1cc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762bc568ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1f43684d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2744680d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14b866)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10115f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21b435865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b635c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x172ede2a0)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4581b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0x122894))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2b45582d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x14224447889) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x150e9a28c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c63847)) (.fork (leaf 0x108a0f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1c22844e891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x176ee65ca)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc3783f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1626bd578)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10d1cb)) (.fork (leaf 0xf21d432835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da394668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b9)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4781f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2444688b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc56831) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15aeae292)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1ba1742a84d) (leaf 0x5b036))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1558fa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15224444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16bed029c)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1762744d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x1d62b45588b) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3544a855)) (.fork (leaf 0x15e27c4888f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1488e0)) (leaf 0x1722dc59897)) (.fork (leaf 0xfa1742d855) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b234464889)) (.fork (leaf 0xee1d439863) (leaf 0x11b806))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1538f6)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e234467891)) (.fork (leaf 0x20220430841) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619431823) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19631c61883)) (.fork (leaf 0xda1942682d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e25c4781f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c457831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15eeb6294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21d439835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15787e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6354698c3)) (.fork (leaf 0x19623445883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x150870)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x17627c4d88b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e434839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c698c7)) (.fork (leaf 0x15e27c4780f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15369f28e)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d855) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c63897)) (.fork (leaf 0x16625449883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d232463889)) (.fork (leaf 0x1021c437851) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1528f4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422744a88d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e2344678c9)) (.fork (leaf 0x2022043f879) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1656c3298)) (leaf 0x1722dc4c839)) (.fork (leaf 0xce19431843) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f636c6985b)) (.fork (leaf 0x1422644a889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x63e)) (leaf 0x202304588a1)) (.fork (leaf 0xe21b42682d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e27c4d897) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13a2344580d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c457891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(finish h)⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15deb4294)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2d81f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15687c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da39462865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1922a444809) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14f8ee)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda19431825) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021e43b875) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ca35462845)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4e899) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 49 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x157ea8290)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1548f8)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219c32829) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c234466891)) (.fork (leaf 0x14624c41803) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1696cb29a)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xd619c31843) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235462855)) (.fork (leaf 0x10e18d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 47 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1616bb574)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1cc32855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4b88f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x15626c45883) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x173ee02a0)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ce1a433863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c22844f891) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b235c63897)) (.fork (leaf 0x1a224447889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2d459835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15069928c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10616f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1822844e891) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x176ee62a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1626bd296)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1ea1d439835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1622a453889) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b7)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3a473867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15a6ad292)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xba1542681d) (leaf 0x87))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa25449815) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15587a)) (leaf 0x1121bd)) (.fork (leaf 0x1d21c434867) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239462865)) (.fork (leaf 0x13a2544681d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1121d1)) (.fork (leaf 0x13224444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14e8ec)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619c31823) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2744d81b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2444788b) (leaf 0x128820))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762d459893) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x148860)) (leaf 0x1722dc598a7)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x153876)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x17a2844e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234467851)) (.fork (leaf 0x2022043c841) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc5588f) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x165ec4586)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431843) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d22e454889) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19631461883)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e27c4b88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2744888d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc48831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15e6b5568)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d439855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x188f0a2ac)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b635469893)) (.fork (leaf 0x15623445883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1706d929e)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ca19431845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xced96242))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc5582b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x1c22844f89d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 49 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b232463889)) (.fork (leaf 0x1021c437869) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16629451883) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x152874)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043f87d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x164ec2298)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c32863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22644b889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722a452889) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2bf)) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43284d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c53867)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba354698c5)) (.fork (leaf 0x19a2744688b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622bc54831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 51 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x79072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x185703604)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0x19226444809) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x14f86e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x107163) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be33c6588f)) (.fork (leaf 0x108177) (leaf 0x121892))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x102159) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1576a7290)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xba16c2681d) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x154878)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32849) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x18622c41803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x168eca592)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3446684d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2b45588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4781f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 47 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1616bb296)) (leaf 0x1722dc5a899)) (.fork (leaf 0x10915f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1d439835) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x18c7112ae)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14227c4d897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12681c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1736df2a0)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45282d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16224447889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14785e)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a228448889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10a16f) (leaf 0x11a804))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227448821) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1776e72a2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce19c31847) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc2f83f) (leaf 0x123816))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15a2944682d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14c868)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21d42a835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22a453889) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2bb)) (leaf 0x2023045e8b9)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15b6af292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x6704e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x184f022aa)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17a2744681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0x19224444809) (leaf 0x12589a))) (.fork (.fork (leaf 0x10c153) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x16c6d129c)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x104177) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc558a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c72869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 48 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1566a5290)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17def42a6)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422744681d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e234467851)) (.fork (leaf 0x12622c41803) (leaf 0x124818))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1686c929a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619431843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x102139) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b42682d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15a2744680d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15eeb656a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1578fe)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e635469893)) (.fork (leaf 0x13623c45883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1508f0)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0x122814))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1822844f899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c69897)) (.fork (leaf 0x12223c46889) (leaf 0x129822))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153ea028e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742d84d) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437831) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1662ac51883) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043f861) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1622bc558a7) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1656c3584)) (leaf 0x1f22e45b839)) (.fork (leaf 0xce19431823) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644a889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1942a835) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1da1c43684d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be27c4d88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2b44688b) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c457831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 46 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15deb4566)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d63346584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1568fc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16f6d729e)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62744d81b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc5582b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4e891) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e23c4580f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 49 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1498e2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0x85))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc31853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1816fb2a8)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xe21a433849) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e234466891)) (.fork (leaf 0x18624c41803) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1696cb594)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x17627c4e89b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b23544a855)) (.fork (leaf 0x13e2444788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 59 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x161ebc296)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f85d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1cc32835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17e2844f897) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69853)) (.fork (leaf 0x19626c45883) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x151872)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1822844e899) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3e07a810902f10b363d78ccf0f610b2e07b8178858b0b14615423d9d6608f475a42c9984e25e4675897685570aac61442c58a7e14b2161cc270582323c1b642c186e2309a15fca0f023e285215ec7390f5d0aee4808a0e8573285c6748a14856f309c49d8b5512ed0ad622d82b38ab2149a158c55d17ca3092150ca1f05410abe1cf83a102bd0aae09b89ed0543288c0bc429d8f72332c3d942978ab2156c417429591d22b8c559428f934e26ac0b24137985227a409b89ec851b0e5c1c9815e85130e741cd815e850f0ddc1be8174850b42f486641e583ca3c62141c1e51e2d0a060f28f1484fb0794789427983ca3c420cec19d1c5d09ce0ce8e2c84e30674715426d833a38a2135c19d1c4d06c60d88e2084d306c470f426783623872130c1b11c35096e0d88e18837706ec70142578376380212ac1bb1bfd094e0dd8dfc847706ec6fd4223801637ca110c1db1b4108660ed8d9e842b076c6ce420583b6366a101c1b31afd06fe0df8d6e840306fc6b641c7838e35820eec1c71abd06be6a881dd035e350a0ffc1dd1a7d02666108098810f307404341fd92062b420fbc7330f6d07ce37d86fd186d07b64738ae3156907ae4738ae3123507a679689051e5d079678680011e1d073639e882a805b0d240168350837b35dc6bc80858c5a021461441bb9bee06146fc41b19c2a1cfc70b41a19c0a31bc70341719c6205c4719419d9c46062471241959bca378c6348dba81c7038c6e7400b8016377c6e78197001607640ed8ddf032a36446d08db30016076c0d98ddf032a37846e38dc91b7636bc6cf81e51b1d065e6338da6832b373c6c38c5d1b11002e0f4819d03b6368c0ec8d95039a36140df8d75037a065c0d081b10376065400590cb21923412005c00b1a2506560ca8d20837706ec69541b1836234e20d0c1a11a91065e0cb8d58837b06f46b3419d83b607640d981bf038e36dc6dc8da71b4236446c98d891b0235bc6b081eb035e06746a08d431a7a34c405a8d2e83d735443658d4c83d3076c0ec81b31b9637346dd81e11b6636846c981e59afe35dc62b8d7883c336ec6308da683bb0774696817d1a5d07760ce8d3083b7365c0c38d9883b306cc0e68d82836707640ed81b3035e06746a98d551a9a35046a18d3d1a6202c469741db838e358a0ecc1bf1ae107360e681c7037a35920e6c1bf1ae5071e6ad80031ab906fe6b481831ad506f60cb81b31aad065e0d081971a8d06860d881a11a6d06c60dd81b11a5106ee0dd81bd2192431c68141bd801634420ddc1951a3d06ce0cb81af1a89065e0d081971a6906860d881a11a4d06c60d881b3218e431468041b38016343a0d8c1951a3906be0cb819d1a65065e0d081971a4906860d081af218a430c67f41af801634320d0c1951a3506760cb8d23033a068486090bf19f506860058d08833b065468b4197832e067486190c119f906760058d0a832f34640cacc211a29002e60e8d0680130024655800a83270024654800a83230024653800a831b0024652800a8317002464e800a800f0024644800a800b00146238006831300146228006830f001462180068007001462080068003000461f8002830b000461e80028307000461d800282fb000461c800282f3308c60f8c3282eb308460e8c3082cb307c6118c2e82bf30746108c2c82bb3044005415b981e002a0accc0d0015055e5b9800a82ab2dbc005415396da002a0a8c919000d053648b80068297245400341399226001a09bc911000d04be487800682572434003411f9216001a08ec909000d046e483800682332354001411791a6000a08ac8cd0015044e465800a82231d4c003410f8ea2001a086c74f000d042e3a6800682131d2c00341078e92001a082c747000d040e3a2800682031d0c00340ff8e82001a07ec70d000503ee385800281f31c2400140f78caa001a07ac653000d03ce324800681e3191c00340ef8c2a000a076c60f000503ae306800281d3182400340e78c0e001a072c605000d0386301800681bf180400340dd8bfe001a06dc5fb000d03662fc8006819717dc00340c58b76000a060c5b7000502de2da8002816b16c400140b18b5e000a057c0070b5a0012056c0070b560012055c0070b520012054c0070b4e0012053c0070b4a0012052c0070b460012051c0030b420002050c0030b3a000204fc0030b36000204bc0030b32000204ac0030b2e0002049c0090b1e002a048c0090b1a002a047c0090b16002a041c585001102062c1800880fb15fc00440798aee002203bc575001101d62b7800880e715b400440718a1e0022037c50d001101b6221800880d71104004406986160012033c30300090196168800080c70b3c0004061859a000202fc2cb00010176160800880b7056c002405982b2001202bc155000901560a9800480a705440024051823e0002026c11b0001012e0588004809302b4002404781560012022c0a90009010e05380048083028c002403d8142001201bc09f000900d60368000806301a4000402f80ca0002016c05b000900ae02c80048053015c002402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x81420f81bd040207740ff8440871708d41c5436d944228741b682a0822b22b437181150f610e962ae83bc82ef0e946124121830a05dc0a08120889f09ec099820c8817000449888ff11ad0eee0c1861b0c2d0ede3de840a874f0614227812902410e5e119812d07760eda185c185061504f6612813d074d0e4e56f8ae1072e0e4a1b3c66506cd0c3e1878c2685d3060c17441eb800a07aa15ac2b51855130e3588cb90d6d064e20c8193098615f20d3c1a518da069a281c629030e215c51c865889ff14b461540b3830e02ca27dc52d185513d62938c2a89db20c461244dd905e309226cc82b18490f361e68c2889a7000446b418d831a2dda0c8c19117d91346002891a899f25dc61344cb832615f2264c1870cb113164f78c28898327ac61441498e7e30840a440998c860262169c00105a512fe4f68c288973000c305418b83162a5225ac981184d12ae4bc8c26895325ec61344a7830a04821e7c3cf18510f461e88c2887a70f4c6144487830a1c42114c229184908ae1158c24858f001c163422d845a30921b5c36b184d0dce0c98c1686d30dcc613425586d2309a004c009183508562948c2a838f060c30b41978012162205ec255017a37b46f186f51bc902f624382151b9e065c10a8dcf090e02f40e38dc11b52081420f81bd0402077422081ff1a76313469e41979b7636fc0cb81c6817b02f46d343419fa60d047ea40c9819a03240af44a3911a18ac3594087810a021a250ce630f8a399224fc0090b1107de3de81f6853b0a741c887c102f112765ab849b964a33b458f44418882353a10ac2151bad109e21390908923109c8474487842a37620dec1bd1af5107e20f8d8a88930c74190831508922c7a242d06b16b241b2240cf8106fe3e0a23eceb3107e3ad223ccfd3144a3f5223bceb3108a3ad223ac7d303ce05e4002817488e33bcc1548ef088df3b047618eb31d6a3a9c6428e9e88db3e044c48f8288d720a4612446998be102222ac4f516ce309a229c35118960d32226cb5f076a2c7a224cb5f184d111e5108a1d186d11164d682b3856630aa206c40d088710ac204443382de09ec137438789e6059c25b42a985522304612436f886210cc111c6410dbd08662938c2a84071cf43d741e196ae0af20edc3e1144a30a20ecc5f30bea06ee1b78c2683671dd43bb8164836305f42e141a18ee21da40b2419d936626bc0b240e39f020e1c7c1400b8342110c0ce81b1037e384c0dd82190406002c0d981d903b637cc6f18df503c2038c6d38de50d0a35e2071cd7f1b26038c6d38de50d763622071cda11b1e367c6da8dc701c6376a101c2031b5e088c0ca8dc28433088c0ca82191b8e37740058df4888705c471e41a19c9e393422181a11c7d110e0df8e0f04d209cc12bc1711c7506fe12b8443042a37740df82191b91110e6f882151bae373c6f78de518d6378a10ac1bf1b8a370c0f081c7835e36aa0dfc1af040636c20d7c215088611140df81c7088206ba222c1bd1af9110e20f8d8c888335342fa8d4a887f3bfc0038f0088733cec0028f3c886b3d241908f4a885b401c54590088853418426d9062884f42341e2908a884742b40c990ae844342d400490b68433080c6da8221083e07646c842038432108c0de82028847107c6c74227844e3092210cc250e7a22bc418441f9b0e190c6c444179ef63e3c7c88f811f063dd464b8f6a88231724357440b8e661ed2203c0010636101a201c98b0805101e16d82d2880b2c946778b2086771074209833b0d65100e4c8817888032cd459143ff8e7e190c413822687eb0f0c1f9c65b0cba05921f5c92107d32ccc59143e5984e2d7c15e83e511fe0f8a1f2c3b512ed0f8e15e816487bf1ecc1c883dd81d205e21edcab519c62ada1ecc9e718510e463d781010f650e361c8838d02e90f5626d802c845f08bc61243cb9642334c59343c98a5630aa1e3c0ff020e1ec21e2c54318550f0e37180f107831bbc0bc438b846208cc11b817507120e2c61a43bf8976130c61a43bd920628621ddcc5904190ee609681cf03510ede119812d041d0e2e25d838b06a10ed6499893902c9030e24d849d02e902fe05f80c302bd0ec6233846502bd0ebe6138a8b06e50eb661489ed19c627ba078c6e301e21b7a1d5c28706950ea64f48c28874f08cc11643a5844e08ac02b839d846a05d21cbc7030e0a30da1c9cae515c22b7c57181790dfe1c0461b438fa08e2b9c8244381946e28ec0bc4375850e0b021b8cc2902f2186c15089ee86db1f3461b42439d66090c75a43678c3e1aba1b2c92502c90d865778aeb186d0d7639c816486b3211c4208c3686af1edc65887b4868328cc5168178867f2ba45768c368677189c614433586da309a198ce691cf90cbe75982391d690cb665986e8864f2404191ca19197a284a18cc9f118510c4622882c4861f240c5b282c8861b2b546738ad886171c6c38843098e722b42183d075031a41da182c90115a10c0e53f82b886033e947dd42ffa026062c80a42f1a12e0bc217ecc9b0a590bee4198c2485f3114429442d585aa4282178c2d5213d0bbe5708adf186d0bb63728cb10dcd0bae54785f301390ba632d861685cb1c840bc42e38fc21c4216ec5410a550b5e615855905890b465ef82d0829f14140a742d5a136064484e42d18e7a20a204ec6df19821b8200cc0190139)) (q (ReplayFast.packedGroup 6 0x13ac25b4157968e055c56d4679984e2d7c2f984ce8ce70bd41694425884a29bc61440e781ce0384356409d8c820272081c1030f6119be0958ad087070e0c0ba46598f7a05e232bc641141d077681d904a835f3acc4248eb4832b06bc0ca81dc8cab3e2c329cf5f1ee9075e73181d71cc912d625a8c2683170db40c58c368ca30a8419182b911f618dc0bc464f8e662b6408787b68c9b40b481d464b909a05e2324c25704e5185e101873d0c2d191e73187d31cc919167448e908c77309439884ed021a1eda318c0f302f118be09982068c5b3acc4268eb487033f4c1c08fd489bb1374081846a8c532374269432b85ee283a192c32b064a057a311ce630f96399230dc73d16ae080c30bc0db0f6d18563918ae5155d184e7db86119f963f82307cf1b05ce3c7217bc2f705a518365ab82028c1740c4304d03f209912d64818b550969076e0ed81748c0f15f421682d50a42095c17882728c0b2d740044603855a30d2300ce911d4d17fe31081c6861f054450b42cb8be60c3a15fc641142a0afc16586e48bf72a1c2fd45fd800205922fdc6410be61b7a2fcc61d038d17de558810b157117be088810509d917763748cbd0dc5176e2e986ef0d69173e150817911ca13122cecb330b39173637686370dc9171e61585c38a8208522e0cc2911d62efc1d445bf8c7a071a2dec4df096d16ee53485d50b710b3e37782ce8b7318ac44b86ae8b6f17943d980e50dc516d6612873d0c822f7c23545b38e7e2b422cec5950b390cee20d86ed06750b9e47682e7185116c622a84f3099d102e471840a8b5f131c01d83488b5b0f141e445ab8b9606c22d4c76b0ece05922d3c16b02bd12a61c985950ba2130a1efc4cf095204741ef45a58c6a210c26c4143824e050c25345a3824e058425345a18ebe0c2a2cfc6270dda1aca2cecab9156e239c2cdc72302f1166655b813915610bee17d8ccd09b9165e090815e8b2b2b8c57281788b27074c01c81a68b2330ac2a083c88b1f30ac29f82148b1b0504253458b88c611840af41cf839e074c0ba45898ce2071a2c3c8fd09a5161609382068b0704645684581a05640f213ed0211ffe09f22bfcfd91fd515ee7d78fc88af33ebc7e145679f0e3e72293c1e91ee1148e7ad8f70887f3d6c7bb4435887e10d228fceb91d99147675c8ed28a37110475145179d1a3a8a289ce8d1d5109ae1358e7c82e305c472d450f9c86396a286c1711ca9142e7218e5484f309e428e8fb084f3098428d8f9e84c3080428b8f88840307a42898f7283d307a4100826104f23c8a0f4c1e91eb9080628482010a1e3b92284c5050a1a3b3a282c4750a163aea23ac4410a123a92220c4410a0a3a3a220c26b088239fa135c25b04d639aa12dc17104b6395a0b8c23b02e2391221bca8b086d10f63e581df08e90b8e3b381850e721c74171443b97ce23c2214c43d0875108e2bd8566811315e404441af835e149a0eec1af1ba607742148dea847706bc11d84231ba9109e28f8426860f0c1c291457d8a3e148a2bbd04520a515d682190528ae741148284571a08641422b7d027206d15b681390348ad73fdc14145699fa23f9a2b2cfcf1fcd15867e88fe48abf3f3c7f2455d9f4a3ef22adcfa71f7515367be8f928a973dfc7c945499efe3e522a3c2711ecd10e621c8f6683cb3b640f245459db60792288cedb0a21150e7588ec48a733abc76245339d623b1a296ce851d3114ae7438e9a8017002c73b4529801639d2293cdd3047506be29381af1b59149e6d48dc0844342941104273a1460882134d0a52151095e85190a8817b02f472f41ff817a3972005c0bd001639820dfc1ff1c8d02f6293825704e609a405e81bf1c21149e0ff8e4a8a4b07fc7244221a14e088216ad09905a9109e84484268a47421c2134491a10a1242290d08309210c1e82f83068a3f4174183441fa0b6107a216d059083d0ef682b83bc850740141414281a0060a0217fd00105fe10b480642ff85fe406228ecf9b0a373e1428bcf6f0a2707a47ac42719e5209c221ccf2b04e109b6793826c84cf3c9413344359e4209820f4c279086a10e478f81e91e6110e621c8f3e886b10d47a641e59dda0792288ceef03c9094e775825288e33ba412942059dce081221fcee3040109e62878279087e3b842388ef4887f10fc781450f9d96143675b850b9d42142674585059cf61106733826b9ca6096e0b88e40847737a40ee4171885205c4135825b1c12379c11d417182e238d2214cdd1084736a46de41bd9a7a06f2142cd3b037908861428221084642ca110c22121750a161428429084642c2214c22121710c1e1839073085241a2183c30720f9107e20f90710852419a20fc30720f50ef61de906f085241921dec30720f10a0e141842d20210a0e17f901c85030a04216900e85030bfc80d427d84fa10b4805427d85fe405a138c27104fa07a479c427d88723d1a138c4351ea909b6136827103d23cda138c4391e8909b621a8f5284cf099c13681e91e6909b621c8f4284cf10d47a8426184c2099c0f48f3284cf10e47a04261886a3d3a0f2c1e504c211c477e4261887e3c2a129c28304a611c477d4253887e3c22102c281040a11c477c4205887e3c1a100c27d040211c477b4201887e3c120ffc1ff04e202f4706826683ff05c471c41dd83ba09b413082531c1507760b88e36837b) (q (ReplayFast.packedGroup 6 0x1eea3f7c73d16ae2b423f4c03f03611f9e45586f10dd11f9647485248fbf0a840bc88fb14311f5e20c8c348fa3104c20447cd9176080a22fc6270dda1ad222ec45d08be1e3a3e2ca8701391f0e026878e8f7f3acc1268eb48a87318c13745338a8614cc7598eb51d563a7c6428e9c8df70ec427a45a5878a1ca22b7cdcf0d8e06522b6cabf184a0bbc2ca8ac50b490a0e141856e84cf0a0c2b64205840a099a0ffc1ff1ce1183e05e8e728adf1bec2b742ff8df640ca138c2ff1fb23fc2136c26d0c1e09c47b4479184da3d9237ec26d1ec50bfe17f86fc85033fd4140478f81a21e3a19ac2c30669004e00987908e8f027c04a893f0e8d1b8632f86e08f3f29a43cf46d9814e1b62314c91d0c511ef632f88a90de21b8a310c7e30c4216220a1c161028516ae49685aa873711841cd46d38da630a23dcc3c507911eae1738c1f11dd143e142850e8d4f1a9c61247a7927e24f40b247a580de30d2254c4a907b51e8e61583b104291e7e31588eb177e27ca3cdcff305011e662f987ae8f2f034c2c5479596ae0e423a9c9ab0c7a0ae2266c929186a13343a9427f84fe09d461a479382ca068439b87db0f111e462c586728f1f034c0af47898e3a121a2d5c5eb0b551e1657188fb15a91e0e33781788eff269c48087508efb0dec1a84685984e1a1433c47798c3e0ba2342c8fd0d091dde47d861b02f11dbe22b845902bd0fd62e281b0854b059415482a5054617ac0d0839107e91d9613d820a886b10d42b647619eae3d7a3afc25b04d60cc40eb8e5087cf0f9c23c8c288eb700dc020820a8eb324fc49e86c08eaf3f74024c6fd1fde0bfa023c0470096082a021c0430092082a3aac6b3195a1ad232cc7c10cb11d4e4a0893506a20dec61346c18fda1fac0b243e79fa60f9c7ea46a1a05240b482085770afa0b5435082f10a421b0421641cd97be07321b9cbbb06e51d4647084d28aff3e0464b8f8284fb15fc13e474f92ae3d5a1b2c92b06c91d3652e8a54856f309c48182b6835706ac62781a88e97104c61445f98fba18fc2fc41fd96aa07f238cc6670c3a1f7438c474982d205b40af474796ae068458f47458e4a2cd45584743840e01141064741984a3a7423e872b9d4e3af2305c6fb0c15105e20b86ba8d171a2c614439d84660e72297c3950a8214ba394cc2b0ab213fa393cc250d2a137415f42d185a2309238fc9b9137a059238cc9bd0c7e071a23bceb31d6a11dc4278c3687370e6c16c83130ce511be761846f1d3a3a9a38ac59515b106be0d7862d02f11c4e1a68c8b06951c4637d90308e1f021410445b38b66129a1e8cc8b07a11c3631381788e1722c4235470995b6332c56a4705911a18ac3574455898e1c1219ac335058211544828ad08e0f2acc6628ab88e0b00ec0d143ab862e0eaa380c90109a5079e7b58c271f163e342368f570a45077e7318e6503be079c0ba43c18dda0f02351c20700b2082a344c2df06a1181e2f986e28ad7198c359452598521a242604485890a181a213c485084d10d6351856a84fb407c351827c877b12141de42ff8d460bfa142c2850a4907a63078434837b0a1430781bd03d23dda133c60f04cd141614281bd0a0a3b4a136c60f04d9151e307854683ff0a140ff41bf850a06fa0b8c1bd050a05c205ec285017909e60de860f050a09e47e14201850a183c0de82008a4f06f4142860f0a4d146e14281bd0a3511d614281bd08e909860de82850c1e09847ce450d837a0a142864509850a06f428446ff837a0a142828ecc84d70a140de826a84b70a140de825a84770a140de823a832b0a140de819488830a140de84411d5114b6005852c8a57002c295457d890a15f2183c485060d107e242841e885b1214216456fa03e15ba2b6d01f0ad90a06351828085071a8c7fc82828dfb407c81146fba03e409237cc6650cd2059237bc145094d1b8644686d48057068c01581a88cbb051c11645ab8cba1dc42d5418182fe06040af46dd865e3b0236dcb2b166230da36cc0a90bca0f0a36bc1790b2a23e456b45838fd61fb4457873d0b0605942d480c504051b5645a876d110d18a647f86288da7130467084be8d1729743454511984e17cc5b284ce88733acc1288eb484a7183c351901f090a309474f832f0a2e3af428e8ed704a6144413684391ec615347bc83011f1e157c7d1856b1f6e15b47e585711fc215f47f982d505021a8481282f12062148481f904d08591b465ab8b24863f0c6c18f815e8d9b18e450946c99bca1bd46f146c78cc6369a362c17b0d870a8c13746c1871e41321bdc37906f630d235fca7b14a90bce14382f306d11af601d84d503591aee61384811f1d1aae2408f8a8d530b5429082f10d411a9e26c8cd708d51a964908b228a532ccc59342f98a9e30ac1ca82f880170a14294800b03ae3942005c1ff00150a1670281351c0d06f6142803f03791a8e7fe84251ff51a8685582208b9f173c614469f82de1a7627484b68d37128471f414b823a052c50b469795fa2b6a33bc165034219dc2f581b08cdf19bc56c460597fa181205ac0b501621b7a34ac6e501b21b7a187c12b061d0f4e042862b07a5038637780e10d691a4e37785d30bb61a4665b86b08d1f1bc43798c368d1b1bb431a86e88d1718ac1d4468999720c62343c1790bce0f0a342cc2716be17cc0d083de8d071bb431a86e48d03) (ReplayFast.packedGroup 6 0x1b1e48b884e8d4339e4363875e83cb0e6448b81e48c1f245c35042538732245c1294485922e12122b3c3990acd06f673c86c70c1e06f2282c6c71cf214122aec3990ab90c061cc830082e31b1c0b8427987321b1c73c860f04f1149e3638e790a4d146e3638e790a3511d63638e7908e91436363850c8a131b1c73c85088dff1b1c73c86fe84d71b1c73c826a84b71b1c12d41958d8e0652198ce790661110673c86c7088114b673c852c801739e40058e851d350b5648b82d485e3245c178497587323e824b9ce791d0525ae73c8e8092cf0e647d14965807e1e2c0d14963851607440d4495f94d217024acc351084a0984472834c8d7f24d435f4953826614fc23d495183aa0b1a4a7c88d094624de49b84c292931cec5684033806630ac1d184ad0a7e085216bcc27150e17b4267411983a20b1a019c94905ae046401942d785ae309a4a4c9491849250e25684a5026614fc23d8ca31285039e07382a102f204bc2624949985612b42528b57026614fc23d8ca31286309c4a284ad08fe13ea4a2cbdf12062b6a4a1c4ad094a12bc2588b570d3a1cf444a48fd97c202ca16bcc2b095a12945ab82d7062204cc29f8be108f6240c47e494186ba2252467c8b50bd61fd2019c4b1095a12bc252869d00651df663284088ea317b454385b082231ccc088889486e31ccc572889485f31f5c3be4033895e12b42528c2b09622d5c188813305f214fc5f0847b042a2b9c44a87090e7e1ce439988fb094e1be4157817d02ca0dc4149888f0066068a1b8c61f0ea229a447583710ba60f0435c475184c200cc1a483c1119d04663a88c2702321dfa49dc62b111a197c1e086b7094624de01f8931884a0d22495c129094d046608c84af095a1294258869d16ae24aa497cbdf0fdd24ae6158311026614fc5f0847b11fb2b9c56d4751926623f43a84679950e19e235fca5d181219b435f45af8cbe2a1c2e6868684c3106c2d742019cf20e6436382010ace246413046a9922e0c1c354451d9cf21b1c74484750a3a1414492c32f1d39248e09681ab00b6083207dc0fb1561215e2f287d310ad247e09a8ab2923b3afc744851692372cd43b18b208277147410241238276048c25349199ed615fc7b64917a1262f8484a43999f2e0e647cb89ad1f310e6661483991f3114ae73c8e830a552456756846e92271acc65786b6907f20fc1208c2484a309441268174922304a42c646dd984a3a7c75586dc8a7b30ac29e83950429243e7c0837f1f05243605680a911f6165438448c79852102420e88c6915730ac45584f490e340ec11dcfdd10e102ee363856f017636ec11d490b88b2115c3c7490986b60d42389c03906fa1c4a1d5c0390755241e5258a3f063123fe388903e91eb00fc1a448f18eda12722d3cae3157105ce0b985a6918b23ec46248ef8a3e07a2476c0fd02c9239601f86ae91c72b8c383411d823a0534384472b9d120cbc748872a82a314fc106411f823e054438448db91f61c240a883228c0b2a0c30244d382ca1c7c26948d98d8e373c364825a91af0e7411748d58d8e08ea469ce931d4e20d2468c11b02721c22467c4250d6523362f98a871305232e37e8f78919330a453488c78c560f62462c0ef01da284a460c87f1d9122f6493892d02c922ce5998ab89157327c1e448a78fc21f8c0b24247850e091c1bd48a598520f6467a84c084771b2411d48a3854227ec4ff869491432c946788b22913f2d5c591489d929e254435744878eea121a44acad719d22b62449c72107b516d661288bb0b69222e35a86b30eaa00fc14981a28faf103c3eb438d9f020e347c14881840a3af4768487d80a2089a438c04920591ffe08787b088e31cf456e43a7828a0e9a102c60f0409079630785331d5a079476085471daa153423883010dfa157c7bc84351f1e15c47d187ff090907a630781e890df183c23845458c1e1512430c60f03c9080630782008a4f183c29342618c1e098242ec7230781215e3b688b50f6521465aa8b2680ab015402981a8909f40e417f903f0aee12141c7904c908b30ac5af8a87056613d41588903016618f41da873915a1182e06786630bf5156e7af8f7b082e15247d1855b1f6e157c7e584351fc215c43cd860b0909105e7bd8416907b028c05085f30fe91916760846f08fa191241cc5f3116a0e4241bcf8113323e0a41ac32f1d7917ee45d85fa899714ec26545e98bd22664255438391761cf441a40e39f023e0c0718382906702a405685ce8e1b1c3461448318b920592417c00502f120b6119820c905718f436f4829855209ba386c70d05551f966148a1f0fc9209e2ca88fb15b508de11b82311869005600a800f055d077681681dc903b1cec243481b96ae1294592481988be32b42cf460f9dbe0a4c76e40bd8c1e02f440a8e58817b02f473848159cc639946408e5090232b9461485950c4e0aaa406c8fd0bda0592404c6410d29201e16d83488ceb24a45ab8b3316510a2661582890b850c461888c2a8ce319c433a816483ab07540e88c349007187c0e340b3941e33cc508404382ea0e7403f8043008e1d6c05948019cda12843fd47ff9f6e41347e5903f1fc21e6c38847fb9c7e143c7368e6f03ae394428547f9883a12fa3e8c3150fa11fde5ed8008897b12f42de47f583421eba3f9c8b10cbe1b923f8c65f110d1eee5ab86590eba)))) (q (q (ReplayFast.packedGroup 6 0x962798c27094a12b425783a1073e0fbc0f0817d004a0d2459988eb0c5203ec0b241e1855e049c2d1873f08a9074661584f50b860ac40fe80fd076a1dfc0b2818f8bc604de0d983f502c904662ca8adb061a23e439a817881db309c0c98903184a211433c4083984e2a1c2f986df01da01de1da856280db033c2b78285017a25cc29580c71b76373c364817101a642046158663005e40a425684a5095e12c45ab827b053e3ea4036842514d229741a8802d0692132c7ab8fe9007e01c481c838f00ee09ec2798c27010613cc61384f100da29a425284af084a0d44037827b1856132c1a48a5d01a6031c33184ad04c6219408c85b3024e063c37a82af042a14d40fa82c70ab5020e3628193184901de400896b1d2e14cc03b8b5710f221b443285b30dde1bb42ca813708120abc0e8889480ef3b2421988610552151c04182af1f7e049c25384790fca0dc41e084c30ffa3a2474889151daa21bc37e80770be62a1c37140779d123a446138f6d09020ddc7bc854b1f1e0c044b3855f1f6e10d47e585711fc21e6c388903f209a0c1c16a864905e2148420f904b207640b40248fdd1f8e3ecc4ba8f8b1eea3d7c1028ed100ee087c1c540779d3a01dc75382510721020e04182a906a201bc6158215081214d4545835b0ab61b6461382990be60bac612868d103e208c0f043919d663af21c5ce9f0e5507862ca830c83a31cfc0e6c127094d04de5ab8a8b06b6309c2f982eb03c211fa038c0cf09d2170461381270dee17ec612406d895a0a7c06780d3018e30ac33184a5095e12c45ab83a911d60e440e684ad053e04dc25f83a911d60e440e888e101a6031c6158663094a12bc5ab886500da165c0388127184e0f1c3c741cd88660e2c093878f055e085427a82d30a6a14ec0e684af095a0b4c48284a50962035c14c82b10fde30921c5c29f06e20e2a1e3c2af05ed0746017827b018e12b425284af096213cc0e88c2710ca1b140c98c24872300bc256829f026e034c0638663095e2d5c27484eb184e165c21982a90b82049c27584e9184e17cc25684a509622d5c2f8838b184a0e441e3873116161ffc1ed45c181a630ac3c782af09ea122c169459790f2219441c83c10d65115625684a5095e12c434084f30b2e309c61280f797be07f2072c0d90d6a032c06f87b280e316cc35780f701ba05e42ca873315ad01b63b684ad095e098433184a509622d5c445806d0526223c42d81a300e203642e0406d8cc6129425782610962222c2568b570d5e00fc06e834907de1064036828b08aa17243608c25056a176206cc0d901ca1eca038c76d095a12c42748c270be230943f687eb0d820ed403845f198560ad437b82ae83a3198c2d986af01ee00fc06e81d102f216543c588928b87240c158881115b507461a481a708320744036cc2b06920fbc10a84f50a6a01f4036447f81da0ed41ef438b911604dc1e0429f98560e542e14119895e0984331802f094a12c408c84a50962223c0d18963004a17c40c98c24823325642d986ef0dda1bd42ca847f084a0d240128685095e12940168c2b099613c42f8838b053e0462342c193184911fe22a86af0f1611fa2f8c4f109c230ac25684a5095e048415782150a6a14ec35f855a88ff1e1c1ed41e3870e13bc34e8261185617042128a5d0d32132c1a8847f07160abc10684a70a6a1cfc06b81e30f6d170661585d9072a17022eccc2b042a15042e0c13706e21c32081c10d020516ce261803f0a6d158e61385f3150e03c43424537922624c43594531800224042d9878e88ff11fc53487550d6a17640d1447f9116109423dc90908110ece0c2873908f61e3a06bc4bd09de035c1d94423895a12bc5ab85ab02ca061439c878f05ee2b4213bc277053209ba094c5270acd00ce4a48164805f30ac23f839f07420e8c256853d005e29a401984a5018e1e3c09484230c561702211c43304f6108a23fcc2b095a14fc10a447b95a224141694211851e061439c8ad105ee057a0e1c8e10d1506b64c781788327240c54380758c822f7c05940718be21fa2017c02f006612c4038827704de0a642da407184f600cc2b180d3019e198c61584ad094a12bc258826f010601c4094878f055e0b4c10a82110a6214dc2ad4071806612c413780830552158c06780d301a212b429e84af04c2198c0178c2b094a01d4211862b00e21f5c1a881930a6e06b406b83a3055e309c0c284a7150e16fc0e185cd0ebd064e25284ad00ea30ac258847b042a13ec0c98ca308fe0abc06b82b1094e1af4613475f876a1a1235ec73f0619108e03a8083185614fc4a98743040e083427d847f0845175e29082f08ac730ac25683fb0a7e0852017c133005d156e0d683b38fae0d42108c4ad095e12c425e81cd984e241433c85fb108a30920d6c06f039901b61a4834d00da1e92038c62b00e201bc1a88959084a0a4c35e81a9035a175c2dc41cd8fae30d4035840880eb30ac298847b00ea13ea03bcc250c8222ec03b40d789de0dea03bc1cd184900be25284ad006600bc3158c2b095e2d5c219853f12a609ec3fe84fb1946198c23f82b115b623ec4818c27128630941b882170782084406b89370d6500be61584330a7e254c13d80830e86081c106821509f600bc06b83b300ee11fc211c2170562021c2b18423011511560d1845511c90e661cc89170ab5) (q (ReplayFast.packedGroup 6 0xa2e0fa83c884130824636820a83ab103c20c87d703aa0a2c0d547418f1e1cc609386aa8e1b0cc474946f58fae192231acaad15520ea2248c28300921b1a1e3c3310a2d0d162c18b1e86871a2c75e83310872077a0d2c345068606921dec635078d0bc61de849105e11b367b08f7487c706841f146bf9f1625d47d946bd8c2e18c2355c27b02c606aa34cc005035d1a367318e6503be061c046468b9d263a743a08ea712391a1e7688204807300e41be834c8d0b36ec6e786c90a351a063cd85710e2240fc826842d0d5119c626d88a085f30c5417c4655920a0b02148c291099519261a88c4f069d18ee59886db05de2f2c56c45098a1207a2318c64f0f0518262b88711090b1824242462995320c62310c62116aa3354294462196aa0faa305c27b0a8517ee8238ae7209117c633881650bda06c22f1ca5912522952293c1650a0f18f431044e98bca1b2c36784e88a03149c2408566886f309c03b85f3150e20aa214c08100de0d6c0358501086e10a428345e18aa6176629a84fa8b87148c2b345c191ba1c022dfcbdf0eee1fba2dac0a5054218dc18145b188360d222d1c8e91575165e1da82d68b133acc41f8eb4801322dc0044587800a0f022b1c73f045d156e2e885318dde130a290c64301650a760fb81790bca0a72274c2a1057112fe47d8322897b0a6c13a826e89630f0426144af94461b32109c7ed042512b61e0814b8c7a052a152cccd054901f6728807c88ab037435944219eda309c7ab84810ca90ece3b487370f110986481892e842718fc40141e38672069a076c739112a2a7c243407d8a1a0982038c2a10c4e0eb201ac8e10b0d00be315895e804b01f461583a3072a0e7c0128663095a12bc2588b57019e09ec3c78071030a049c0e6873f112a2b8c57285b507820ecc01783c1019e198c25684b116ae187c65c821307ea0e42017c5bf0842129425784b1095a198c6158071005e2d5c03e839f0f1e073439f889515ca2b8c1e080c70b6600941d185bf006a034c09384550b6a061413d80cf072a084c21980ed095a129425784b116ae1db445a888f0f5e0e4401581a90bca29a40f144218426309c211843280ef01dc61343f5916a10ca1d9c3c5177e13ec10d820c8427033c33182a90426238429888a30a490ba630f863d0b11084631e89ab05d103b65df862b094a12bc370888d160e16cc0a783c081af07d4015407d895a30ac10c80d7095a08642478c2b16ae0dc4158807d12062b6c57180cf084501f661380cf00f9035e2e38215086614ec29a82a9095a08541e280cf01a603442478c2b004a198c25284af09622d5c07682b10b6a09dc06b8a690b5608441c842eb8c761084337863108d50986198869b0d4103267b68c271ec23dd4355407d985612b410a83c5053e086425884af05622d5c247802f00fa0dc40128663094a12f458c8bff17e62c1c3bf814f07820324017814f16ae22d417583711112098456f8ae105de299453c83f5072109864478293005e129425784b116ae0f6c55c813511d606a40d1826108f6215c01f842508be05e2064c0c7076616cc30f862702ca03240bc44bd916a0dc433186d51122222423f84bd15be2b841778a6514f20e4457183f4897b225456d873f05ee12f21fac3c107ea281c37243f58782111c61b832314f20fd418644bd839a1e3a23fca8900110c362e6817885d729744d283908593269435f42a5815202b408c42318d061a1a03ec4f3184e13842568219091e01f461584a5095e2d5c0c982b1120607f45438c2515b61cfc05982150aa62b8c57286430c6e14ec0bc85e7059216c449a82a30ab608c411741d183a2129a109c2a902ca0a942f582c683a3084c106414f91d2169a0a4c371026f1f9438640c98bc204da046c7cb0fa605e2041cc27010603f441e405791c21492012c663095a12c46158025078a2efc27d821507420e7c1ca82b10192074402b80cf16ae12c42568663185600941e284fb042a0e7c06482b106e20e8c46d83c1116a0234313830d02f1023625884af094a198c01283c5095a30ac10a83a309f60ac41cf80c916ae0dc446d83c105d5015e21980c704f61e3c2c28127094e08343a1821d00ae021c0a4814f0119108e45a85ae85d7198c06388650b6507461cf84ad09e6309c0fe873f0b461e3a064c4e90ab212346138c250bf607340644025985612b401283a301de07441758423095a30ac01283a30cc6074427a8b57134e0ac41b8890d019e11fa211c4ad18560e8c10a853b01a603442568c2b0746085427a807300fa129425784b116ae03b44d289a7056212f40d084230422156c2f58277097d13c62f58164897f1f34612447f81de22d41e083f502f218dc2e686e9140217ac4768ad087eb1b642f28a050dd10bae2568c2b004a0e8c0e882eb09e90f1e05680ab07821ba4659868285d713cc61380ef0562240c0fe80fd051e0ed43a841d189d20acc613860b184901b675982511d690096256806d03a20a7c65c866316ae0f1c256806d004a074414f8cb90cc62d5c3b687e506e21c34067886d0db2036417543c78866033c15483918fca0dc4386838b87820c3636c82eb8bca0b1e65e86e8843f1e9c0f0ca7f14a9074633184ad095e12c40384025895a01b414f8cb901d630ac331802f094a12bc2588b570d0213cc613802503a210cc15181931849) (ReplayFast.packedGroup 6 0x3245ec88c3095903268148fbf08f241544be82791d3e0b5c1f585171eda147c7bc81e90a921aec064896712ea15747dc8490895b1b64328415d82ba130a248c55f090b3f2c21a8fe10f3610a210bc27b185614fc0a88c2b01a2034c3b784fb042e08541378169055d10a681c9029071e1822210c57109090f7645e85c102c90c3e461847e85af1da445e85c1034109e631e875305da287c1b041118b5630945ef873d12b21fbc45d864111b6225426c811104f2196c27483e284f30f0461288bb0c8229a437286e9151229e44fc85e502f2189c475856d177627ca0a6c0cf0cc224a42e0837111da05344c3423f86e20a843cf418b944613120abc3310a25028e05180c6829b18f40d040a38146033a074c51b065e147a051cb57185626047ab8ec91c7e06fc05e89731b7623543fd896b1d2e1bd474989151daa21bc37e852b0a6621842a38fbf08f2415433180a301d21ccc39c873d1d3e234c76882051ebe105c7bd89670a9215742af823f120617cc543815717c2062c1a3897b095612b44a940e981462d5c61589811eae3b2471f81bf017a25cc6dd88d50ff625ac74b86f51d26245476a886f0dfa14ac29988610a8e11e482a889501d22f845ef8ce91d3e234c768820504f232f431e86370316309c4bd85f30ed212ac3da814d021e0f7213ccfbf1eae3d7c7bd8549082e259c2ae855f0cc609e47f48663185642047df81151f523edc7e58fe10f360a0c36380491fba3f1c7d98975084217cc54386e7061e0dc41e04279984e17cc54386e7061e0dc41e040e981463fa45ab8c2b13023d5c7648e3f037e02f44b98dbb11aa1fec4b58e970dea3a4c48a8ed510de1bf4295853310c2151c8408fbf08f2415446d81fd15a2309c7b684811ef215347c789670aba157c08a8fa91f6e3f2c7f0879b05061b1c0248fdd1f8e3ecc4ba8421040a3b4446980e91d3d055e54385f312061ce439988db078228641e18953118622b43ce8b1f119a2c8c0ab8159088d08fe7f4908118563efc6138421022a25d47d48fb91f663f2c7e3849083173efc7ab8f5f1ef6152420b89670aba157c7f48c2b210240e418a81151f523edc7e58fe10f360a0c36380491fba3f1c7d9897508420d8c32483ef115640a41c7839881d3190461383151202241444a8663117603a413d837107820bb43748a8b151229e44fc85f50bca0b040bc81870c4e1324421828705de0e5c5368bbb1021045618a839508261f44214864881d322ec2fc81a10fea257c27840a38cc60fec1fb83f101461ccc39c89870c7a1e9c3bf82d681470fec53f8a5d0cc62d5c44a898501462f845ec8bc909ea0dc456f8ae3078216d40bc82ed0bca1b64321863d022a0aa411380510f1e00040d088a10f6a2cc4074818a81473efc23c8f571d9238fc0df80bd0a5625cc6dd88d50ff625ac74b853310c2151c37a8e93122a3b5443786fd16ae30ac4c08663130a3a7c4698ed1040a3d7c7bd8549082e259c2ae855f07fa0fc432483f707f629743648dcf2102394482a88db03fa309c7b6842109020ddc11f89750d1a3ee428d8fcb0a3e3f840f485c31f6a3f1c7ee828105061b1c13882791d1218ac05183710ffa15aa4c3ca7f06060bb450f83c08ad70f042b54985912a29fc45d86830db216524c0cc2503262f7c39e87ef1176190461388db112a136408883c1184a190445d86630dd20bb42f28a8b14fe2a2453c89f902f215b43138a6d075a25fe1ca87d092fb2f7c39e88bb0c8219bc1b086e489233f847ee879b09210d8637883c10de61ccc1b0889492f7309c1da8346843f2974330821e92f3309c49a83468c532a5c314497789b6206a4b1cbc90db5257e5ef864111761f6c1c1864f107616fa4accbdf12021fba4a9c933076a0fcc3f4c63d05d919e647d88e909a10d1e61389030cf1084661389030cf224cc1da81a1068d028e315821112a6028c3f4495383420d1c16b47e992a61dfa1a3c7390f110b5e0d08b5707e605942f58953113e1fa426d8347184e240c16b495386421e9c2044949984a2f7c32088bb0e7a1a9a4a1cf8f0e22184e4b386130f3524de3fd896a92633e344ba491d91f23af21a9c41b06a5245e1e083f30d6924461438648921b17943744909984a1db4457873d05d503060b280c10fe923e623e8e9e91db2ccc4504837906e07a2472cb33113d2376203878e8bfb17f43c746f59b7638fc6e786c90d41166e57188f915b505860b089108487166c1ed423d862a08f4121823f0de920d605780a9015a1b5a120c835184908fe7598eb5048208fc14348b7926a2c7a449c2ff207d216e3b7853c906f0f1c28f45c39eae309c7b684810b8506b67c08f83106e06b22bfc3c105d9115622a86ae8adf15bc46a80b91b75079e4ba857f03cd215e7ba8786909f1a2c1978ebc908b118c230878e907f068424d482b9daa21ba196cc2b07f60344069858b043108c611883c106590a4620c82909047162c39440c38896030c4a94151826605422d8c03b0b61207e736896a868f0d1c1a448018c8e06ba3ffc1a116491f4e0b483a68d130ddc34447cb824e1bda307c79b1fba1c44024860e8f4b10f473247879f1625d21a3c355068d07ce0f985948f073af43c14389871208da3c1cf751da208147af45318ba614c23afcb2319aa2c9a294cb330a52335459147519f520e62310c9210c41))) (q (ReplayFast.packedGroup 6 0x2c7c60482e30df21aba035c65f184e136c18a8c0900d621dc43480cf04a501ae26d81a7184e0c5461288af0ada0d1419c81d4805b03746138261184a028c1648903064201dc0e281b903922d5c1b8802d014603746138b5706e2107420986290152033c211402d8c9201bc016806f184a309c48181c5037207245ab84d703aa2a2c040806b0bd208dc0f1402d805a0a440ea8a8b010217a41c481e385420e9411641d588120e7c3a040dd80ee037419083630c9225b427284fd038a0724207841904c230944818237045a148411740dd8146197c3638f6d01ba087c7f4807709ca13f419081c5037207240e581c101462d5c20e84130832103c1c88bf317fe2c0c0f1856d184a08dc1168fbf0aa6075409a86a900ee139427e823d21023ea47f48dbb11aa1fec4b58e891d220e3c2408e3f037e02f44b98e971eae40e423c852b20aa135481481e51182033c33546a982660f6c0d38393007e21a426143919eda12047ab8e3f037e02f429589731b7623543fd896b1d2e14cc7448e91122a15142a3854d08263ea4180840f083210745ab838f00ee139427e81c5037207240e581c101461db481c847920aa25dc36881a706721aa4457873d125e22544828a97058210c41c846a9984a3a7c39582371dae08b44378fbf0aa61bf42af81d51ef204cc7c7902912ce10d47db85711f963f843cd8711207e413421686a921011b1e190864901ba0d6c10f8077037210241cf87408a430ac4290465587421ba2020c227008208b22b6c8af125e0d1432a41e3866e078a1a2ca8b086215aa10fcb5706e201dc27e81b90382028c3b68c09147e24f449f88a1148e25dc5958b31034e00fc0048679043e0d1461280cf12f900265ec800881bb0c8405186c701461db45ab8c0914a228fc06e8705082600fc2b646c78cbe1abe051807703722d5c357864906b61b1c20446e9855e1dbc0b046c7873e1d02357c41d0826037233cc2a1088e222438186b080ef01dc06346678eda30945ef88af0c36160c175407780ee30aa318cebd027518be48e88d28b673f342d9462986e20a841d686270c3e1b5c39c83b48bf30a842ca862713e50e261c4839c8b673f843cd82830d8e14760248fdd022b3efc7e340dd8e0a128c06e811489d3299436d4449862a13a21a2c97705220c5401c84130a8215b4324803f00de0de41bb823707860a4c636870f0d5d087e1d686290c3e2502108c2a10b2a19e40bc40778146197c03b4149916a10da08acbbf029101de1a280a30eda2d5c03b886d10ca21fc4bb84490422033c041811501461db403b887f12ee2d5c43683450422033c04184490072219452e8a7f043e0d9c36c803f0ada0dc4209862e822b0454129c03906e20e2c150862f197210742d986490dda0f041bf85950cf10846051876d10fe11244bb8b57163e1f8c3f087a7089a309c067811506e217e449d4077814601dc10880a280ef033c174821f21022d5c1b880a3116a0e2c15082e900ee045418a86f5068a094c5f98bff10d21ba4069838f16ae04547d48fe91eae38fc0df80bd12e636ec46a87fb12d63a5c7448e91122a1bd4289884f1dae21bc37e83150a5614cc2a285470d92028c45a8dcf04f60d14728903908f2415426d84d5205218c420e864906fa0ddc1ad839d08120abc7df81270732083410283c50cce1472374c0390c5e32e420e85b30c920d841c9837f0cf119ae18a80a3116a1bd413d8b5706e20e2c33588690c5e00e426d84d50c6119ae84082528ccf1f94346463186e20e2c150859f07220eb42ca83c5010a0f6c09a820684a72d5c1b88fa9062a3a246dd88d50ff625ac7488513014622d471f81bf017a25cc74b89150a5614cc3b689770da21b5401c88890c5e0c5401c8e89083a094c324902906ee14fc1ce844e84a70e3c7f4831509023d5c81c847916ae415420e8a650c920d8c7b68fbf04a62f7c39e847f0c750e2e054838a8c5f0a841d68137010a189c1e2876502f200141ce421f96ae22d46048a7f043e173436c87390b2a225203bcc2700ee182639c883c8bf32efc3f245058a0a0812108c6e1181221dc06785f90a0e18ac5ab82e3177e08441b888a3022a1f94260811111c213c22fccb570dc221dc3b6864f0a0e223406782e311b60f0408884c30bd6032c0b282a1064d0d165ab80a3184a2f7c1a245e38eda3094457861b0c1a256439e8bdf121218c43f585830d8218e431386f9163e02c426c886301ea1ada1a2c76d184a22bc30d890910fe0d122dfcb3311d62ac2051c0a302c609ec0e4826e8b6b14fc3b782148b5709ec1374597984e240c2cb456d96ae2c7c4bb8321069115ae3208bdf0d061b9434a8595112a2b6c39a88fb078113a61ca841308f512b60b182c7026606d435543c3872e150402142d78cce19ac0b242c784f609ba13cca7f0bc508fe32785be82bb18dc264414d8c7a1de2088c3c1058e0f0a051c0c70145032629f862e8147028c5ab80cf029a3fa47648e3f037e02f429589731b7623543fd896b1d2e14cc430908108f2415437a8e93122a3b54437826d0222198c0648a690d2608fa064ce89065e144c75e8ed1040a1e4410b8371019240a47f490811f7e2a2c5438f6d1ef2152435d89670aba12446138c2b1f6e3ea41ca87d0819303244758b331776053c45983c105da18f431b82d70b2a126c2e9815c8193) (q (ReplayFast.packedGroup 6 0x3a547558269001614cc415826d1fd241540778b3311d60fa407d83c513aa08347d4812d01c61534180855f086a10a43cd8fe11f960d147c78f790f221a1c05d83428bc73d5c1ad848101763ea428585e28687142c1a14681984a22ec39e8bdf125e281c3534679984a25640d045e9934a1992276c5e90cd62da461288bb17be03ce612873d0c2e11ac07984ec8bd319943b88769051d03ce07985e8883718b41a9c4390845042e18a810b0836192201dc3150076042c1a946778e6e0a3a335c66518560e8c2b340dda0520d147e58565086a0372134c64504d2191c40f46658c4230aa1a1ce891d3a309419c8601068509a6760869904d119563208a148c7f309c7b6848110ad17be313836687d322f41f445e995b219bc2f7817884d33b0432284390bd1088613482208c5f2a1c2b5462988ce11943c74621804a05b2165cc27150e0b2a288cc2712062a1c2884613827623e428243df8be60f7a1c5c0a70715183e7ee82808b530a8c2d542eb8f223de2101cfdf0501079661288af0e7a07945ef85a9040602c41754605915e1dac2f582028bff0ac416e418b8c4e062a0f1c07703c517e63138a2313e512461a3835509210bae36082ea8be30f1410a42738e7a19ba12bc25704e50a9615288348bd3077c40f45e39d3a40a419c8e910c8a3a9c16a83430a9a0cfc18086fd0abe3de421a8f8f0c2610a22f0c37114fe22541c585cd0b29176653f856a81b303640bc45b3871604da2d0c7c70f9230da2c8c641150e02d42f8456d853e328416e4567891e120c27a455d994208522a9cf8f068915467df85788a8f0e54209877c8a8b0e7c3c74531855e0aca16ec39505b90d0e42783431d7a0cc4002880086b70c544bf841306b514ae0b186c28917122c10c45218aa21762243c7eb0e2e1cb4243416d800e033c241800702da309c28f8c2505660e7c1d087490f961e3a28fc5f311761f1227fc163058d13965ef890315a1135e7448e910a26213a264cfcd1fc111a6225853f0e511126744847511de24940a942478aa214d427f4245848e09141bd42138cca084a211c7a51cc50ffe438904a876705a43e543a5a08e2b9c824408d9cc6023473240dd9f6603721c8c5e50f650dce2fa86de82db30ac0038483062a0dcc2478493071205b40b482af09e90d6e1ad8648871307343c74373873e19ca1b3c179054213220c7c669012a063a1b1c09f012a233a136c54504d90d86430826c85ab15142a3426985aa09a212bc2d504ad0d564b3855c868f259c7dc434592ce3eda0ffc1ff12e502f605e8972867f3b5c43743399cde25aa073c0e718510c6642d8c2a85f31bec61542e98f4e19da01ac9a700690b8e2f08c2a85a3136c4b24013815e20ca007c00f0025058622c81608523135c14842618fb60eca017c02f1851094e4618604847f136c40d423d8fd61cec2d042058c5e1a2a0f4c8d30d1503a607481e883cb30943f6863f115e0b420eac5e50dc5072e39d80e482170d541ad846881fb22bc066cbdf047d028e09a85be800f031c00380a316ae0334332866907ba1dd4442849a819b001c0668621014503360038b570146033429440e5984a190438540cd8146072c6048fe9000e2ffc5f98f6d184e38fc0df80bd0a5625cc6dd88d50ff625ac74b853308f22d5c82a8927125a039408588a70d8223044318e89184a3a7c36e88611daa1cac4378ed104da08143c88f790a921aec4b3855d03ca3efc2af80fd065e29a40c1836703aa12043a78f5f019a3dd437a8f8b0a2e25d428f8fb903d2094c0ac40fd82ca03f444a8a690b3e14c42ca41e599da29a411e88eb117a187c1b389130ba6252c1c9889507b62ae407f8bb505420792085cb570146001c0e580e5125a249c6768bff19aa2fcc17481650216098405188690395098611e826114d2167c2988c2b054205e447d832317c222ac32a80d284c333b4496892702ca08f4612881d0e762a9444a42538a46159c7da423d843e0e4c0f185d30985042e39788950216121a10fc89501f20f6a0f2c68f078223ec57484d083ab30ac32a85b481db14fc10a40e5925a249c6048fe917fe33545f98f6d184e38fc0df80bd0a5625cc6dd88d50ff625ac74b853320aa178c07688a70d822304431886b1d3e1b744308ed50e5621bc768826d040a1e447bc85490d76259c2ae81d5185629a423c861f06ce244c07284810e9e3d7c7ba8f8b12ea3ee42b081591f663ea41ca85910562193c15088c506c107560b283e30e7222543db80db03c503b6496892717fe2fcc0ea82e902ca1ce444a8487026a042c6158bff17e629a447580ed07262b7c2fc85d309861ad433c8293010a0c642a0820683c70e4c2ca862712250756496892714d2128c28381650e72225437986f1067e0d820e5c00711e2028a003c0071855072631f85fe838b22c42d741c194da0dca0dcc89515b62f841ff4159a10216ca0a9c6ff03d103767f08fc70c1d02067bc8f8e80ef224444482ee80df3efc3a8406b886a3f84340402d981224d458f4007818e01dc051876d16ae00b45918b1f02b22ffc035834704c2309448184db038a07245ab84fd09ca0c541b186490832103c11b822d045e0ac42a9864315b60be45098153000e111a035c0a3005a2d5c3b68b1f18122c8c26d8c27089201dc0dc81cb038201ac016877f0146309c18a8b570eda) (ReplayFast.packedGroup 6 0xfec525867f04be24d461380cf01a2291c51f83f706420cac3c787490d5a1bec0e3825f0fda13d450781cd058e241424682a906e6095237dc7cb18491ab65ab80cf0cfe28fc5238a4b038e034419083fb126a309c12f832b0e921ab437786ed0b2a1e3c56c873f03991ab635986e505262194414452795ca149c56c432b8b1e0caa2e3c3c50429163e17382d90be20ea212fc2b109e9096637d83fb0b1e031c51f86ad0df619fc3aa86ef0dda0fec12c8b350be20b9212ccc290b8d074612c825f03a1101e20389050caf2f7c32b46ff83120d0237dcc2b01a2034c59a83b116ae1d7445046e9976a2eec61b46d18b2a2ad2363c2870583309c1608c5306d11abe3c781850f4d1ab635683fb0da21abc06380cf01a2034c1fd867f0c4e30ac2da8a4f148e1d745ab8b350d8e2c92368cc290b8d1b1e23d82e505361b642e88269055210ca361cb3505c91abe1fd83c5042a1ab606880d30d5a0ec461546ad8eba2cd42f146a98d520c8408446a9926a309a353c96315b50c36184869916ae0af4500864f0bca0c320edcfd507ce076a34fcc271eda140234cc0ad01522d5c4134681878205e431b86e68c4b189435b467984f61c4c021445d88ba1a72335c03f0695165e6138b550b2d19a66148541072a0f32332c8d718490826482896904a901fe03f82088cbb09ec1cb4655984e2a2c1d78c530581191626186b70d62021421283cc87972ccc1e54639903e128449b430996ae0c22319c2b109e9184e46f87008c172984349460396ca23322fcc4791f550f461028686857729fc15d43ab898e005c00d83aa808b05d402283d08097012c0ba43d7984a22c435341f3824e07cc106404780fe011c1eb45e98ee6178e5ab88a087a330a402583d1088116c674886dd1d5a19122c8cc2714f624d448184ce8883012c02283ce840b23541428e59103e3a4c22082050661124681484908adf30ac29f844b042915a653485f88a4f03fc559450588ea184a0a9ce9f02a513ce18385d704ad13b631981c689cb29fc32a44bf920623f2198c8d5050a396440f850b0662135c74484750a0a249409d44b1898e1a7a256ca8b086217320b9c173098e12da1adc32906b5127e53485d50d5901ae7df847900d50f7614783dc83c326940f0448b885e155c24f447d920a25c412a435b86b630aa23dc8e911c5105e59a829a870f0c042af4367968607021adc10908ca119c3c741f386ee0df40f943438d2a0afa14dc72115ca0f6a122c29b0c0507ce0f98244863f0a8425f817885f7309436080e485cb165455b814f05c909a644784b0849f223c3f8417b82f612da035cf5f082e3dec1a285491f960d542b4806a84970a3c29341f3849e092c0ba41cb876212da0dac23d02c906ce32082a111f62f7c50d41a598121e9c52a418f95be2b840f9404f8bea013c36f4147984a15640a3822682db30942ac865c8213131c1c340f78a1e128440f40bb9162088a05ccebd067d00ce424882f04a1001e5ab8007017630946158033021218844d389ab036605b427c8977017203dc067416d9856042431089ab134e2d5c0038c25184e24e41da86c1023330945ef81ca821305b401984db16ae1d7c003403b95ca04241ed403396ae001c05d8c25036a269c4d5811909f200cc32f80cf01ed00ce0b680bb023213e45ab8007036a269c4d581b3134a00ec6128c2b07462c7c2948315017211ec21281b3163e2fcc5ff8bdf019e02fc43b833b0ad628040198adb072616542e286b081ef2f7c458856b140200cc5688adb018a03da08cc1b5184a30ac1d18b57184e046449c856704d104665ab8007036a269c0b689ab036600ec61583a3163e159c5f98bff184e26ac4d38c2504d213944a282a501722f7c4818097031e1cd41c98595023218e431384cf06ce29dc42182ee823306944a2811901620e4c31384c30d6a299403b40bf90d2219c58f40b9984a2f7c33486f910f621d4019873b140e11aa01dcc2b036a0e8c05c803b134a06d205cc0b906862d5c00381b5184e16c418d89a7135606cc17d8c25063e061405f431f9356269c18f828e86872d5c003816d036a309c4d389ab03660faa18fc8b10b210bee19089210b610b4e17d8c24836b188461541a589ca1cec147416d817613cc6138193184901be34786e4800f02ec6158163058e06d400384eb0e6205b41d1884501a21d0418f82d30915001e61580bb02c60d0c063802520aa001c1d18ec903ae38fc2b7850f103e309474e81bf017a3a5c75586451056182c37a81e90d0e1e44005853304da09ec331826f036a0aa47f49039095a40a41c7806f0e820c6c331827b02c606942048a8b0ad501be7ab84790c5e4204613835b00dd0d0e4d2800684d3269c4d58bdf120600ca0f2ccf31191042e7c7835481ef1cd4571811081eb36ec6e786850d9203be477847d0891001e0128006818311b47ab40bb8cd62da433284ed01de309401280bb0fd61db46158269074622bc30b873d07d2269c5ef80f703ca03f4333892f140e03046138b1f09b2042c43180f5098509a660487a7163d02ee3328c250cd62da427680250bd222ec615908104f63fa4764905501de1cf471f81bf1ca2396474e80bd001619e43408e891d2a3aac299847917be03dc49780cd184e3db4503818709b23efc42681510bc640a46128e3f037e396474e80bd1d12))))) (q (q (q (ReplayFast.packedGroup 6 0x30a41ca804b11f62b6c5f08bc90f721a3c2d38ab70b3204bc09a822b0319012e1c98155112a1bcc37783c10e46040455b8ab50f722edc08b8be10d1e2b6c0c68903128e11743d5843b1345009e0228147161a03440698c2b0b162ffc5f988771106033c063888d043619f401382fb0946130c53280b700aa045c4e589d702ca1e2410f8ac1158a0c8a013c045028e2c3406880d31856162c43b8883019e009c131867d18520e54209840900962a2c02f85cd0dca15ac371878f0c8618f4062818510fa05945f0890115b60e2c2ca404b98520e5406880d30b16033c01382630cfa102454586e50ad61b8c321863d018a012c113822f0a2a07e41e6422b8faa06aa0aacbbf029e21741ed4055977e053c3158ab90bee0bbc08880cb0b2a214c0ae404b8e7e01443c485fc808b03440698c2b0b162ffc5f98877019e031c013888d04360994131867d04ba2bf426d8b35166601145958afd07261a3c5db8bc90d2e23ec1e0852710aa1c8c173880f010a18ac3a58668808b055461483950826102454586e50ad6190c02283d504960c141e98069010a0f3428a822704560154025404598520e54132826304ba0b6416f878f009a014443e802b035208bc28a805b0089055606382650cfa09744a784c300be1f0c16841479106227a013c02704c619f425980d1019e1b8443b8c2b0b1601be5ff8bf306420c546138a8716aa240c31782b7096a17343af8c250bce05542ca869703722f2403740318b1600c40a3421b843630ac22b84590f1d0dde1bb837d008510865ab8370826304c4416402d96aa00b21d3c06d0275093e61383150d8d057e3b1824e80c7018c013815e86c71db45ab8b1e86a32f8427d434d92022b5210dc21b185214f2125c351084a092a182c5850a6d092e1a6803f08a61ac20aec6ed1446057210dc42101a630ac132821b084230ac34280d304ca092c15780ec8437113c16280ed043624ac157424b830a0e9c0b0892b0e7e2d5c1b1830504951a165f082c488431084615853f0aee30943ec80d304ca039439f892b055e0852210cc2b0a7e113c06780d3018e099433e85770d0a309421084f28d0b1a1439f892b055e0852342cc250c8222c407284d910ca2134424817902220f042c3c0cb098515de5f084fa89e702b405480af17be0c7a210c9ad01d903de2c38174809336ec46a8285017a03dc74b8dcf0d423a4c48a81e9067e1bf4005853304da12042a583010abe3db47bc8f8f068a3f2c7f0879b05061c4481f85770842413482a84f30212107c728904b0d0a40ec81680491fba3f1c7d9863f1ebe0cbc09d46a98cfa30244d28a5d14fe03ec52a467f951619043f9467b8c7a30944588bdf0fda13722f7c45b0bdd036641c80d88b132f8427a443d9cca398c7598eb50b12216421e4679950e02ea12fc25f09b116ee5f088aa893f16ec44b862b1982127a245c2a709de122a335cbe109f50aee3208bdf0575187630e8c268caf3d5c465462d8c8229fc458867b0dc918765aa83b51645166e5aa859a8c3323dc05945ef898e17ba309c71f0c2517be18b869c81e730945ef80f28bd3119c15745998e4a2cd42cc42298c86190411442f385e605d22e0cb5703ed133e5aa8b1e856f0c5415b41b1899e260c0d8837f0cd5154602485511fbd02d632080b4806b24cc01a455d985615741e445b584ba082a2cbc76d0bc5163e3ae85e286232f8418842bd8be62d9415e4585807e1ada076c0ed185515fe45283d9083a10221a4c7f905ce0d222b6c32f0c5a3092290c65f0c4e29a437685d5111e1ae2227c53f089d141e05680a5015617ba282c66114fe0bb2276c65d0cf107fe0ff8e63017a06fc71f8c7f1cc91176613837f13410ca6282833084d70ca422e420584d608121e8c26b07a112362da8c2a84f3269413c447d812a165a237c16f0bd1042618b8108839326ac0e442dd85ba30aa234c56d1855101e2908c2a8317062c614400996c60022123c247185510064d385c085fb30ac17e84f484130c841044373951611f21b3c89b06cd00ce4268032865711a461542139356084a17dc9ab0a0d076e0ed8fd281ef03dc49b401d803a005c0ef42b18046007c0ef428192b63d5a12cc75d080100a61b4802904a9094e2ca817911f61c2207dc0fb1855071e30c84ec81f7096471f81bf017a002c6dd88d5126e3a5c2998a4707f6292c1f880cf0dea3a4c756846f125224d47ab8c271eda120416a854d038e0dcc612868b067e1bf47bc8f8f06aa03ec042861d0c3e0cac2468c2881f71e9c1408373184a24d461380cf148e0fec52583210cfe1e9c357867305b60b641738c290be2241c27a82b11442287432088bb05da094c39386f10db603ea140c1850f1e1cec203828106420b6417b8656850330a47d48627068a40a461289291eae24f449f89351f7e11e45ef82fb1f96157c7f090811d92099c3438f5f0c7e3ecc7e38fdd050210a482a8b13163a1aa421982a90199071e49a8c2707f628fc5258321038e1e9c0c2878f0b1e19cc17b825f06110dce04283730b0a0dcc17380cf148e0fec33f81850f1e0b6461485f1120e13d41588559143e2d5c184837113fa15fa2c2c7a70c3a187c614848d84f60b642a085850f1d0dce49a8c2707f60fc4190832b0f4e06143c7867305ee0dcc158830886e70fec27a432b810a187c33441c78c7a) (q (ReplayFast.packedGroup 6 0x28a014c02704ba15041ca80290e8601343c7805f0826011a014c0d101a6162c2ff869916ae01a406880d30b16009c2ff83950a820ec410d825d00522b9444a8adb01fe1cd44818c25184e0c540798b33156a0f6c173802c8053033c06880c704ca19f412e83c1017e031c013821b0cfa09740718913010a081c09a802913ca16fa05fc2df01d60c84031875f017e0134168864481e7104c16f83770c9103ae16f8413078203ac209828705be1922075cc270b5e21cc42f8877080a191426d88f481c7219c434849a80d305d433e82650062033c06880d30b160ec40018b5700f2010c067867d00d2165203cc87310ee0284592406995ca17342d78a8b14fe25fc613404396ae225445a83710f520442016c25d0052009c61485410e86309c03480d101a6162c063867d04ba009c0148c290a82081c042804312261bb410d86ef0b2a17fc34c83c107622ccc5ab8529005a2252034c4131221010e43480d101a60ec4478402d81fe03ca014cc29004e031c33e825d009a034c06880cf0f1e0a34031805f185615042c583b10bfe03ac613802910d223c407140298cfa009c06380cf009a0344031878f00be30ac069858b076230a42ff80eb184e1504146825d01c61db40138135025a086c5998031018e00b40268c2901a60a3406880630f1e017c0308c2b0762162c33e80cf0bfe03ac45a8c27081a150412e8029004e04d4096821b166600c4063802d009a30a4069828d01a2018c3c7805f00c230ac1d8858b0cfa033c2ff80eb184e103412e82dd0aae010c04280f311c900a6612864101fa0214334820b079e0fb420a844100f20b04034817500520e145ab84fd186a126c124887f05a503f60f6891301e60f04590887f09b9010e6138c290a8219a410583cf07da105411b82c1070a01a402140f39226227437786ed0da103ae614859b16aa240c0fe8adb020a104c2d783c10cd221cc42f8877010a101426d830481c7104c023812d122100b60678c2b009a30a4018802704ca09742a080d301a20fc41fd83f70f1e162c1d8805f00c2011c2ff80e30b362d54016890303fa21cc56d81050b5d038e1278923166a165a050c4db166a164a040cb4b16562282037cc271eda038c2a64065984e3db4071808080ab281c38440318062034c068858b185500c610d8b5706e21db40138e890a5a39440ff8e950a66098c33e825d01a6034406380cf1b76373c36488d5116a01f4142838b1cb20d0431c85b109ae0cfc136803110fe30244348bf317fe03cc7f48c2b21020cbc1d8905500aa22d45ab8371014218f40a4806507821a642ff81a31851019631e809501420e2c5ab83710dca2a2c032863d140617fc3bc8c2880cb1a640bc81c7051e0e8c3e88c2880ab015482a832f16ae0dc481c876d071e40a437683c1072603f434c88951d3e17fc39c85171f520fa409d8f570f223efc1cc40558bba17cc61380551eda3a248148bdf0bfe3a7c7d4851702761e447bc85490d760c041a28561086a10a43cd8fe11f7e3f2a02ac69902f212b402a8c2b1812167c313815d084a08e40378409055e14640df405592fe30a2018c0cf0cfa22d41c580d101a62d5c1b8876d008a00c406780450cfa22d41c580d116ae1db40c28739057a1e3c03185e1112a309c0328595095a17342048a7900ee0cea018c0310c7a01544328c2b076204040aa812e80ab011445a80d101a62d5c1b8876d0cfa221c0758c2b07622c7c592832109b62cd459880550de2087a018c0cf004e3a242968e5103fe3a5429980c71b7623541428e590c7216c46e786c900fa135c19f826d0cfa0344069821b185605240228b5706e222d41c583410eda3a241d89055089a127458f8b251eda3d5c3d384810dfa15347bc81e9065e089c1b883411d120cbc0a38f5f0276145c0188e9e844f1b5444481471ebe04ec28b8e9f0ad61cf453c863a83d32d5c612873d0ccd06fe026820c834726ac40141558de629e4372412f911201dc0d1410191f605e41e080b7038d00c64128582804f086c33e802710fe21b443c88650fc21f8c3ec8c2b184a3a7c09790550202009c0aa88a7000230ac01884630f1d00c6013887f025e033c022803110f20554453800110ca21b4132867d04ba031c3c7804d0f5a2c9459882d107161ea444a859507261892080ce51089a07fc6138f6d0016040423184610f1d040624e836316ae3d5c19087a7164a0dc424084db166a2cc406380cf1c7e1bd46dd8dcf037e2364364838b008a396419c83411d2e07a429986dd067e0b5437e854d1ef2051c7af81011cc6399440287cf00aa087e37983c1072623ec0d14147984e12047c78fe9210218fc0a34031825e009c43c887f02aa229c3ec8c2b10da098c33e80d3019e00c42ee86ed0dde1bc43798045120216545ab81a283f32ae46638ab483471a9c5924155825e009c3ec8c2b10f221b443f82630cfa05f40188b57163e2c940628b31019e177437686ef0de21bcc022818f0db622545e48adb11f61ccc0bc41479f7e1242097cc2b08ce11943c741178e4a1e32080c51b065e04ea013c02718121b82013c0d301a2009c1d88c2a804f009c37040b7940e28043724055818e099433e825d0b0a0c140d1805f0f85012e16f8648808b2f6445c8b5308fd009e06880d30436099412e8bf317fe30ac2c58045028e2c34013839302aa) (ReplayFast.packedGroup 6 0x18fc7af813b074e035c759406b8382019c55c4069808a2b8c3c2814f0db6204c0c8406795ea2be4095868f151202ca028c67d006e21b461480cf018e2194033867d000600dc43687ed0fd630a406780c700a6309c3ec825d000223843c780691516017c0288111054205e42fa8525030e189c0ae83c50b8e205c42683f9095e018410640698c8230a43f9869507820a844798a1680cf1b04279806280cb130c05885dc80c70f0408880b109850186482812506e9017e61488f3143e1f941e285770645014e3208c290cf208c454385ed101a287c1478a16809b000c06386a8808f000c14f4037806e3094026804700c219f410d8037184a190445880cf02aa014c26e887f008a017a030cc2908d1011e39a8047006e309432088b117be1cd426c884902fa137443f83d70006086c33e825d008a0184614805f019e0552030cc2b05121504093820c80bf309439a84d91082211c36d803a80a700dc5ef8c24809b121c6124047984a2b9433d8bdf069a059201ecc2b0ab20bf201bc4210006099406987cb006314c4615402d88261a242764029a10240a426b833f0dfa3de47c783450ac210d4214879b1fc23efc7e5402782ca0d94309401f8f5a1ea444a4003800630aa00cc023003e04b40e786aa8007009c12e80030036008c00c85410bfe04b41cb820d184a094445886410e7a136200cc25d04ca086c0138031000600b406880d30b16033c1d880c704c619f46148019005200dc02f8595008e167c1268a6500c6097433e82650436009c01880c701a2034c2c580031852098c0678019006e062402f8ae304d21724023824d003e0134029878f007a00040304063841a145409e88b10d06210c544806a80c3084c0da405f805a008c00d818907b604d402f83db0e3606241e28515029e2ae409e826911c2084c418405f841a09441ce8043184a05e45ef8698806f008c00f812d039e06aa016c4db166a0ee2014c867111e21a41dc84db16ae2c9200cc38b1162309409e812d046614541064003800622d433e80cf0715000e01380c7003230940018005004200a4614802d0e7e00f411c80430e6605e2016c0271d1214b40638dbb11aa0a1405e8e950a66033c3648dcf02e218e42d88019184a3a7c395833f04da000c0028021005230a423c8fa901a603441d890550b1600c410d867d005a05e41e08627006e07f42d7805f150e22e42e6405f979221cc42f88771152167c2748404806f309c03780370602223c2908819210216147ab8425050e0c5437e8fbf069e01942af8067068a01a41274037804e3a240638dbb11aa0a1405e8e95019e1b246e781710c7216c400c8c251d3e1cac19f832f0dea145c09d8791005230a4001800501a2034c2c583b120aa008401681790c4e18dc1e0852d0a6609b423c8fa90062086c33e8f6d00de01947bc8301068a158402f908100d200dc489885f112221a40aa804503c500de61380211eae0a1c18a824f1ebe019c01b814680bf2d5c44a40518dde029c43688650b0e0442021c62702b900f606780d104c608bc11680990a2a026c02f85b4806f0fc4324402d95ca2d5c44a40198006001401080291852031c06780d301a2162c018867d17be01dc00c867d019e22c41c5401982f21cd40514003805230a406780d101a6162c06380310cfa00b40ba801900ee2f7c34c800302f21cd40514019805200b40ba800301a2034c2c580cf076200c413282630cfa00f4021805104ba19f41318265004e00c406380d301a2033c014802d02ea00f402180030b160ec428a820d0b6a0134043878f00c6022c0308019013208bc39f8b5700f22b6401b859480a308b439f80510f1e018c0308b5700f22b6401b859480ef1904458815517be1a0c313815d10960ef45458a8910861b6c035824f120a2d5c56d406b80ee0bbc2cf815b0381010e61280031852162c11c80470d32010a01ecc25005200b40ba800318520344069858b019e0ec40638031004e086c132826304ba2f84044823900d616b4145803d0b5a0a2c0a7847b09b600aa01ec0a1007902265f081750006033c068803104ca098c33e822d0e7e01443c7806300c22d5c44a859500f200da01ec089082e00f4172408983a61aaa035c2af0a32013443e8099040e026c02fc089010d011e5718ae50b2a00f61e086370a0d00de5718ae50b5e173461382870ca900b661484791f52009c74480c71b76235414280bd1d2a033c3648dcf02e218e42d8821b01a2034c2c5838f0762415481c852d0a6600c481482630cfa097400b81870872011c5f08bd917be42046128e9f02ee0e743958fbf0eb600dc01e802d041e0cfc1e285350a763d5c09a804d04da1bf43c7806300be01ac60488771fd20e6409d85170dea0e2c361406b9b76235414280bd1d2a1b246e781710c7216c419f8f570dfa14b4299826d1f5230a41c790290cfa02fc37a8517027601ac7f48a7f07e20fdc52e82c9134a19246138a550c420de40cb89510999011e067867d01a2034c2c58187008e028a05fc88f166a0d9c2544069a0520fdc03440a3916a2d5c1c5871480d33fa47df8484808f011c11a873d1849011e39f81871852033c013821b04c619f412e80470e7e005c13180370e7a1992023c20b041e0f1428a8135009a0a54116878f1162084c39a873b000205e408885df02c900b6105820f078a))) (q (ReplayFast.packedGroup 6 0x68c36e40b3950e02ca0edce9d078d07566128e9f065e3a9c05c402f805e30a20b8c17d0e1a128471f402f91d62efc0f2802e81af14b406b4147832e068c29986dd028d04f609e817083a73e441a241cf9f220d1a0e4cf9106a9071e7c78346814f1e4405341c58f223dea0e0c6fd014d06fe37e8f7a836b3afc19f41ab9d7e1a1a0d4c1ff1d2d002e0ff800a817b02f474a41a3817a3a5a0cbc0bd00150656350851283171a8428b417d8d423a4a0bbc8d50a1d05ce46a828482db0bcc613416b840a0ca207fc16b01fd02c60588c2a82bf10c433f415d88b224aa022cbff0089056e493840082a7025c23e40f18fba072206cc0f101b1035e29980d6828f20ac1b040d781ae0d820a1cb5f07d5019e3b68066827f309474f832f0a7104f60ca828480cb309474f832f00c904ee3208bdf070504d641d8042825f1d9c45a82bc81df11d40778152825b058c2d480028257269c193410f8c7e079c3c34107820e043c1ed4125851e15a208fc78712622464291411d89ee065a065c0fd01961b9a08dc64f0b6e05e208cca7f00bd041656f818c82030c7425b40ff88ce073207ec6910d690156504805481f7212411c8c2481f330ac2ac82dc81e73db461384810a9903ae4a6821081cb24d442840e38bca12e204cc5f30131037672884a100e5035e2d8882a806f04b401b820c80fb01f428b40bf8eda302433a40bb9202134a05bc6ff03b502d62318142816314fc22584fa814f15242a589191ef1028e00782f7125d02864818602813723542854099950e1baa045cb570eda19c2044c8e715c607e2043c2410d0d01e64d2874c80ef30241b140739cb2207a037cc2b072a0f22035c299054e30d2034c09f11760ba453f80b480cf2d7c45b40659d563b02030c9290795017e45d822280b73a24197850880b3246c3ac815e80af2d5c2384007800e30a2028c321062e2c7a024c0c701f5011e2ca818f03a900a647d811f023a07aa001c047184a000c132826300a200a461582b30ab205b427d81f50dee0e7c3c7403780b2016c0d440298052000c14f4029985200a433e80c7019e1bbc01b885f071500de26180cb116a1772014c0cf185200dc150821b00a2011c74f8c250006099433e80d3018e1aa47f48029185202b41088049078a17c44d6866b063d012661488e915c61b2423c8fa9071e40e481487e50b4e1c1c4d682811c7e420427a8fbf03ae2f842cd8049184d00a60bc88b51b9e065414280bd00161b246dd81710c723a5c29986dd00be3d5c16a8c2907823fa423c8fa90b5e309c7b684ad09020c54084854d20aa0c040148c2518560abc093858c80531024212881909461bd40144051808e00dc001867d04ba014406980d1018e033c0308003008e309433e8263006e033c02b803c80c3018434c8be109f630ac17e806309e901865ab88b507161db461285af022205e41e08c270bea17ac0c385cd095a18dc14f8c290542189c0218239062a01841478a03061901861d68425081201840c282af1855018603084c105ce23840b28c2b07760e7c43f8865060a136c11f81731649018e1e283a30fc901866138315078a2efc335820d1856284c03082ae80bf30a431388eb14d2062c1ec89ad0be1015e45a838b184a30a422285a50fca16bc0888179184e17d40c384ad00860c541618c2b04720a1c2ac813f0459014601b80030cfa014406783fb116a29fc1c585cd02f2162434c405389b6131c45040518eda19f406788b514fe17340288c27126a2d7c1ef405184ca000c0238c250f96031c1fd83fd0f1e1aa433982d91851011e33e8265000600dc023805101a6033c0638065116230a410980d10d52014c03388b11852084c02b8c2904261f9402f85f118560abc0c284f080af0f0433f8057078a17c42bb8c2b09f601bc0e682ae80af30ac0318c29030a0e2c02b4063855e0c9420484250b65014e613805300c606143f28c2b055e17c202bc5eb0542015c0b24067916204443f283c50be215dc61584fb00de0abc09384a680cb033c0018051185226b46158633116200dc33e807700a230a44d68003185618cc06788b1008e00dc33e844501ca01e402380511852000c22280870cfa086c01b80cf00a230a410989a719e6000c4d685f1185618cc0328047088a03940348a0115121cfc27a85550c8222c414b821500e6269404485eb15f222c432081550bba1f9c03386db00d50226614821b11d22a2c61385f101a2099412e891f09a2129c1bf878f064a0bd41d7857f118e10242718085041e09243eb40698c821fcc05d8a11078204ac08d80690bd60592043c119051d01e608885eb0ced01de34c87ef078202da037c73f044a0392035cbf311220702034c0f9156501960288c29135a000c61586330c82018c543861880c700dc06781c480a3000c14f404d951629fc4bf4047818e033c0238821104a1fac432886d006e000c33e829f18520144222828f0f0a018a023c21b0cfa00dc4368865008e30a402680c7019e1fac028828f00c6019437888e900061fb40298c27121e00144d68215185618cc2f88cf30fb23a2432081551fd211e47d4908110fe01a47df806b1eda309c29680c71b76235414280bd1d2a14cc0678dcf0d9205c431c85b11d3a086c132825d09b62cd4599826b0dea3d5c82a868b0a2e0b5419f854d0dfa0c047bc8f8f01ba) (q (ReplayFast.packedGroup 6 0x42c2af43458216158219fc1c90ac105f60be891482e31e1c7da40238a02008a0abc17102ad0c8e3698322807b00f4615421b843607a2105c20b184d05c609e8170818309b40604339886225fa03dc27b12461a8c03d8748816f413405b419d927e30a452e87a70c3e0672038c07118510c2e1858164862f116c18b41c398522efc4d781c2820305bc080409f813e0a3a194cc290b4a111409b42e188b612c2061c2e101850c6e18d878e822f225c08b43278c46029404641438252074c7b681431ead0c962fa837286470d24260413d827a03720dbc16304f609bc0db8740862f0c5c25841178f82174408b431991760ef433140f581ea062e6dd8dcf0d92062a185c73706150c4e0148178861b03ec26c414d82e605dc0d1817d122a20ac0e98553029a0f42043ce9f1b76373c0be8086860f05f475342078eae17e410342f783d23942160ccb10b99029605280ad05ed0a2e5b2837084d7068435e412591d62efc534862b1666056c0448ab10c2a1c7448b85d30b9604942ce423380520f02043cea7010d00f62c5803c843f0cac81442078af6154208ac115051103ee07d864a84031ee447d81fe83eb1a0c38a41ed9c7e05f4744815683d72f6461b41cf967609aa0e3c65f111e156a0ddcc2705ea0c4c0dd40f78e8600dc01580f711150616330827883030dec160416d890605b20acc68909d9043e05e8196802f04a400b855281c718dc17640839b7607b203ec65901c501b66dd8dcf040100b6067801a8043153c016401b9b7607aa00bce890042005c00d806d0d1a081a037c06f184e17cc119406f9ed636ec0b98e89017a03742d880831d9220ac7488c27019e147c74f8ea7184a0cbc44082eb01ae030410f806f08f2373c364807d11de30ac0ac810f056a0e841cf81810309043e0418dbb02e63a2405e80dd0b623b24415806f08f2033c7488c270a3e3a7c7538c25065e22046e786c900fa23bc7b582eb01ae030410f81591fd230ac81c838f1f7e043c7d48541072a034406987a2821f01bc23c8c2701063b247448dbb01ba3a44067851f1d3e3a9c612832f11023dac0b980bd0b6220ac1758dcf0d9201f44778f611eea043c0e3861101ae030410f85610f360a0c2b88fb31f8e1d5c449904d039e412c81d902d042e40a20accfe9184e3dac1758f611eea043c0e385610a3e309482a815908d20cac7d490291f6610d4264879b184a0cac8148fe9071e0a341408257047e10b4826828b205a1d5c7df8fc682b341547f48c2b02b23ecc7d485ff03e901c60388178810701bc3b680cf0cbe020a0a6c02100361a32041c8b5184e2d94041814c83db373c364807c829b309c2f98153150e04bc1f2828f029906d605c81ed03690bde340866281eb0bdc72880f483230d640c840b7816e073a182c65f116a026631b86ed013108063648200844b30941978e9f1d1236ec11288ee81eb03d41a988ee85ef15b44774295a05e0a52037cc2b18521504037846917c2033c0facc270b362d7c481851106e22a1c18483b50782198c3f441858b56198c3c78185055210da0abc1f505ee055c34d819485ff2cd43ae8b2480473dac613802304010bf61c7828c85f70344069831885ef08dc0fa42f38e7e0aa43cc42cd8e7a2d942f988bb059908ee7e3823a83eb3a747538c251102106c0fa40dd82e6037215bc8ff20aa0ada16fca7f101106ce53f89a503650b4e59a858e844f22fc541822685a3415421642c9926a133a128c25102310af611f82bba09a107a0ebc9b90575073e20f81ce816f17ec05b83fe839f09cc15e417b89c205ea0e3c1c703ae073a10fc10b043e075e2368760836317b40d8407383ae01ca15ec23f04ad04f60eb813c856f0a0482682b704ad08ee11d828a856f10b411f42a7a05a0a2a060cf6b184e153406081c084e33f74138429785fe15ca14ac2ff20810a36388857285171c4482042899f9a3f8a142cfcb0ac9065e0cb85328017002c2994281a10215f2139d081060d08fe84085d6817702ec0b24069812a025c034419582fa06520aec16902b904a611f812882fb05dc0be426b96aa1a9209ec13d103d09a65ab876d164909965958b470ebd098e1808560846708cc613425d890e0592025c413009504fe005813e84870bbc0fc414f977e053c2ca8242841f2d5c13941cf838e083c0e741299ed6309c175825c804703040944021804600841c6401b815a02bc0d64017802e006c1c6425d8aa603040e94105968e2cac082416789d6116c0b342518f421eb4592416782ce0402127c943207d055e0ab8236823f047c7d941d58e1a0752126c787039d08fe175823e83a73d7c0e9424b8e1a055a0e9c1c503a509260018ec883cf208c615409f812e027c0f34241984a3a7c1978836847f12042a94237865e2202119cb550b2108c61fd8fe8837f3d7c0df422d9ec210fa115c8b11011089e5fe8b530fed0896364818a84470f142ae40d98be603643034101898e04020d6c1ad0902309a10fc10b041e072206ec17701ba38fa03fc23500fd074e2a981d3041f24647ba420b837632541b54191888e06420cecc29033a0eb20bbc177103e0ce440a809a840f0f1c3184205878a0f220ffcbe10ab22b6a0fec1790b2a168a0fac157110206ac0f6c32f03b507ae6e786c90a1907a60b185a883cf1be4447841083cb21dc43f846a83c7) (ReplayFast.packedGroup 6 0xd631a85e2800325240008662803b1b3c01a40019852000424f875d16ae033c02a801d14ba269406580e701e100766148001019e015426a801d00d103c60a683f081cf0edc65881f6819730a41a982a1112e18ac2dc875510320aac26287810f161bcc37883c101ce0c7c5de8bb9027206340f5406998520d4c44b8b570c562efc12c8b350e4a108419081fd054218dc376833b05da16145458323135a102202ac353082e2efc59a87250b321b0c1ed83c10c6e2064021850315be0bb45328a6d10a606f2000c66300aa007461489a5019e297453f8c29177e10843f2807100020f0431e80ca80ab3ea400e8c29019e3efc23c8e3f1b7605cc0bb81a30d92373c0be81971d9220ac136805514d23d5c0e0838714da29947f4903901e226b44d589a70342037c0e986110f360a0c07085bb207210845ab838f0d3201a2078cfa9003a30a40678fbf08f238fc6dd817302ee068c3648dcf02fa065c764882b04da01545348f5703820e1c5368a651fd203f409b8e3f019e1b245ab8ec9010e086c39e80f1026a22ec5ef895904d504de0e986110f360a0c2108bbf185211e481c8b571f520e3c3f2806881fb30a423c903916ae3ea4814838f177e10843f284350ae20f04140815304ae309c7b6823f0902232c12782d081df09ec076813705890386814838f056d037e71f86c916ae3b2404381e9026a22ec06640698ae20f04140815304ae309c7b6823f0902194c16886bf04f101566148bbf1852037c4d6801d1c7e033c7f48fbf19e601a42dd88ab0c560f6421088d1019e2d5c1e08aa300aa07fc50082ec80d3373c6148479207218ac7d48ec9205204941c78bbf08423d5c07083d9090223a403480ef02f1037e00e8421003a38fc0678fe91f7e03f461480cf16ae18ac5df83ad0fca01c450e800107820e2c22a87e9118622644fd80de826f0e7c1d087490a8a09bc10e815c81fb373c81c8c290c562efc21080e1026e120403440df915a0bbc06880d3112a1c243b7873f120a057415788dc800330a45ab862b07820aac35980fd0bca0e2c14985c501be0aa4295826f01a21dcc3a487b500020d720a9c9030be62a1c30386e70552230c45682ef037103865ab83711852309c0a989030be62a1c255814501c21b5c09b8739051d053626a852b02c2067c3c7831b100d01a68148c290c563b2422a819b00d103be6dd817302ee068c3648dcf02fa065c415826d03820e1c21a85710502095c11f82d111fe1e6c308855303a6232c0438f6d11760ef2058c1bf029901a67288dbb02e605dc0d186c902fa065c415826d16ae30a43158fa90c8e1bbc2f285db07a203f47ab80a703a6037c180843501de1afc11680e91d3e1cf445d87b0803b007433140358d960ae2018cb570be600d41f1401d80620072020c27d052a0b42018c559006222ac3e98544806330a41a98417177e2cd439282a103321d141ed86371032272c5638ac3142500762ac80b11852033c018831509023efc71f86c91d9240a40928bbf03d2394400e8a871852033c01881930be600d40208169028a1b7c151838b033218f40d08794803b01a400e82b10c8e188c0e1819915162a2465e8a79030e02b40b6825a8387033c3238623011a02b40cc40699f5230a423c8dcf1b7605cc0bb81a302fa065c415826d1eae07041c38f6d1196154c3088267071e0f4432986bf1f8e183c146828104ae08fc16882a70eae09c47f485790b8603a474f80690385023619382c1011900c66148c27032600c217bcb57184e182421b425b9852398c73286470c4602343e787d506520f042818a6d186d07566dd82f701d1066e149852a829b0e1c0a684350c221e6c47f85750502095c11f85fb05a100c661280d101a6162c1d98030833330a40bc87e5088a118c230878e82d30aa445a8040828b02ac052412382e604f40d186dd1d3e096c18381d5087a02e2020cc25062a156406880d30b1600c4159814502d2048c37b83ef008209bc143819b03320d2a0deca89186d06ce1fd80d301a2162c27a410b9196194c126810b036610d47d5857108f206f21a9c8970ab50ab62ac852f108906ce35f82ad022a06ca196c55906590bc62ac852f01a21e5a13ccfe90a3a224a103c24d02e204543cd88ff05a207247e384350ae20a1412b82f12096081c32641e188f209e40f08f57126a074c7b686110ca6099c35f835286b30a1482582f104410a263268288855b3efc0e4411d855a1554217811c86171b0418540c3862a20642568358806f135429f8133006e00ac3a180c302e90d6620e8408838730a407881c30f2506ce21a81b2856f15c415b41b38ae206ca1aac8cb0aa6184413385710502095c11f82d111fe1e6c3078fe91f8e302435f8ec90f050d4e7e385710c1e0ada15ec1c50aa618443cd82830d9a1afc7e38757112615d414082bd04ad06964d28a7f14ba19843168213034a121c1e04059916201621a7c8930aea0a0411082bd847e0e3c16841579d12055a144d04b057906f630881b385021e6c12b88ff02d70b4411f40ef9f8e0a243cd88ff05fa0a0412b823f074a0b42057c16b01de3d840de40a9815202bc0d9434d82d20732039c17300e60372139d04d04e50b4682682d0869340b42c041c59ec20712178d05505e10a0682a8280850b4154213410b82160a120e4c1c905090c061808284868f)))) (q (q (ReplayFast.packedGroup 6 0x3fa4240838f05e225fc2ff866320721a6454582070782017c2e140298baa1d745ab800100de0b4c06780e705e225fc2ff866300522a2c06083c100fa05e202fc7e900bd01b68148001184a0cbc6dd81731d1202f40328e9f01ba180405c8ec9110200d425082d31ca200b412081c51fd2043c13680a700de12046148fa908f2154c1a2843500da3ea4814800105a63fa43ae806f09020e3c0e78f6d0d9a1afc264879b051a0a0412b823f1f7e021a036d029000200d41698fe900de1204612832f1b7605cc74480bd00ca3a7c06e860101723b2444084a11ca200b412081c5021e09b40538fa90aa630a423c8345086a0e3c7ab822d023e13243cd828d185211e481482d31fd20e3c7df8fc70eae0a9c168828504ae08fa01ac32100023094037806d125224f405284d500420004099827b09aa30a452e89a5185614fc0648085006a1dcc3b4803705ae108407b40a5814a01b449e8cf112520c845238a51019e309461585ff08262d5c000806f0a820ab40ac84210d32136c1e087e90ffd02960008c25065e3a2474f8dbb01ba1804764888102e602f403280b900da24a47ab81bf00de120449a8f6d0ca60934087826d014e30a409b902908f23ea435f84c904ce38fc1c780cf1b9e08942e1857b0c1e3efc2bc8271007901b60008c25042e40a403680af185501b60008c25065e36ec0b98e89017a019474f80dd0c0202e476488811c7e01b40678dcf044a071458b90291fd2043c13680a700de12045ab838f18523ea423c8143068a10d47df86110f360a3404483eb1eda1b3435f8fc70eae0a9c168828504ae08fa044cfbf185211e47d48001184a0cbc7448e9f1b7603743008881071e3d5c116811f1f8e1d5c15382d1050a095c11f406da05201b40578c2a80db3fa45ab8c2518523ea40678fbf00da255c0ad88eb12aa20fc0c1865b1356187c22f85db0752173c06983c501a901b623c800100de1204612832f1b7605cc74480bd00ca3a7c06e860101723b244408e511c7e373c11281c50aa618443cd9029021e09b40538345086a3d5c116811f1f8e1d5c044827d0af201b42e186470c462a1c4b78961014a0842057c00100de3efc2098fe91ca236ec71f8321184a0cbc0b98e89017a019474f80dd0c0202e4087826d1d9222040538481071e151c1ca82f11b9e10242ff86632072108434c86c9044a2a2c1e081c5011a1fa4057805f0d3e081a06ac1e70841025e32f80d4812b025404b8b5512060ed40d840cba052098c06540d5984e04bc0a440018002000a01fcb57007d028654380d880bf240c18483b4807f0dc434c81108003033c01f80010e32198453f81d700bd00f614682a7014100060678c2b00020e54069803f01aa1f440688a8b0cc62d5c45d8949007a15aa02fc05f0bd61e4a06ac03f0a3e309a01fcc2503d200fa065c43501f902c6814838f051a23fc050c28105a208fc12b4089852a40a41c782fd01c500fe01f82d3000200fc61282fb0002104c3ae8b5704b22cd43928117064230ac1ca85470812035454580e7018216540bc8201156d021e11d82d080f32d5c17f403f819e000417d80b1185600041ca866114fe030401f860b166616740448223014100fe81480b1007e29345fe8bf119e225e418a8c2b0002104c7648dbb02e603740a381e310561b2471f8087014e198453f80c11b9e12046128e511d3e3d5c08581bf2072108403c8f6d0ca609347df81c901963eac23c861104ce03843078fc702e2170c07486470bfe1942050c42102f101e62108b5701420dfc201864902a60b9c37883c1031e07e436d8bc90d3100fe00082fb016225e418a8c2b0002104c7648dbb02e603740a381e310561b2471f8087014e120461280610e8e3d5c7df803f1f7e3b246dd817301ba078c41586c91c7e021c05880611eae06fc8148c2b028e029c3308a7f0182373c4bc8481184a394474f800108f201e44d28347126a3db4329824d0c22099c0728c250ab206ca072d039084203843078fc702e2170c07486470bfe1f7a01fcfab03a60c04085903901960b2408a842100c2198453f80c112f22d5c49a82c901ca02843b484db16620dfc201834b0c92054c01f840b0782052c17441158ed21c7a065cf5720523db432986bf022a3f1c13380e10c1e080c7e98fd507ce15e41f081df0196170a085cc250ab206ca071c2d106920d62058c66300020bec0588c2a81831bb407140b1800203040678ec91c7e1b240438dcf01a23efc7f48c2512fe0e5454580d3007a108405882ed0c6e042c599808902f20e2c34988c3115a25745388a670485042e00084130182033c4bf8a8b1d923fa47df8dcf1c7e1b240438c25072a0c5406880d3007a02c481c8dbb02e603740a381e31056029c240838f20523d5c0858f6d06be181c32482a905b21d242d5413f80da081a058c421207236ec0b980dd028e078c41580a70d9240a471f8b571ca2309437786f30de21bb41e08595068223ec34c81ff17b22f2410286db0b3a053c7ab8fab016103066138e51027e36ec0b980dd03c63b2441580c11ed600047df838f20523fa471f8c25019e2a1c06986c9059617cc0438f57028a034401e9039051606b40854139854e05aa09bc479067d03f6308879b01c103c661580ed121500060008c2a808315e402040cb9b9e3a7c6128e3f1d920752034c6ef1219) (q (ReplayFast.packedGroup 6 0x12046dd817300023a2405e8dcf0d9204f42d88ec91056043c1b080f31eda1d2416382a91b7605cc0008e89017a373c364813d0b623b2441580090c822f7c39e8069005a085c186844e806b3fa4069840901a22a2c24680c1004100b661484791f522cd414d80cb00e2154c5348656804311e46dd817300023a2405e8dcf0d9204f42d8882b166a0024320829b0196154c4658b571176096403480eb1ead00160028c2a802b0e542a0855d002900160028469002b0e5420980090c822f7c1078421078214142048a8b0cc600b2002cc2b185200240028fbf03260054004864117be1cf4010812d03c9008600488b10e7a2d5c66a87b70c82197c0aa8bf317fe309c2408f6d185211e47d48dbb0d92373c0008e891c7e06545ef8173017a04f42d8838f021e21a443f81e502760cbc11c810d022602e422782ef04da03cc8148057070e0d543bb8f5714d2167a00ac0051f7e002461481931eda309c23c8fa90c822f7c5ab88bb002a3fa4113866114fe26942728bf1023214142ec8155068628842fa868f0b4204141bf83f7058500566dd817300023a2405e8dcf0d9204f42d88ec91056043c1b08e3f11b207b405383870252120400480cb057a085c74e80f5036e0e7c16d84570145001661484791f5236ec71f88d902e6000474480bd1b9e1b2409e85b100120e3c087803509023efc0c98f6d000a19844d280a914ba061413d81a51eae3b2401082d5105607b435f854d025213247e383870c1e0784141834f205209c406482170af2021474e85c30c6a094407a40059fd230a401a848108f23ea46dd86c91b9e00047448e3f032a00243208bdf02e602f409e85b1071e043c5ab88bb061e005432f826911e205545988b2b1eae11dc16a80b90a9a232c1c385530c221e6c141834f0ae21d5c1408fc704421afc11f865305a218c447f818b20523a741958004802b12046dd8e3f11b205cc0008e89017a373c364813d0b6200240878ec910560d840f680a702520e1c06582bd042e3a7407a81b7002a03c201ac0090326309a016c00916ae1cf445d86d903e900a6604805880433b240008dcf1b761b2401081ed0ca601847ab40278be61cf445d83190f7500866dd88d900f238fa004c0090005004e1a7829720720a041958221205204e2004cc2503d23094000806f16ae004c3b68009017e30ac01380f905ba197c19c802112fd009e612801300122ccc5ab852912ae25344aa8c29019e1db45ab865f116a117c1c5821108421ccc195810706ad00266158001184a004c0138c09001201bc3b68b5700a2022c38984130d1209ec1e14027984a000400480130eda2d5c037839501f2197c19c82dd0fa200865f08a8b0d3222d4060811a801300246154017852e0a0412b823f05a2224c153821f2071002606780130042302403b8a470012165c598866d184a030445a80470716009c195902900023a2474f8dbb01ba1804612832f02e602f403280b91eae004c0108c0900ce3db44658fa91ca20b4c71f809b002e30a423c806f0902020c31886530d7e1324087826d03820d14133866d116a0e2c3648077148e03046e780090b2e2cc452e876d010226941c785591f7e3f1c307803d04e215e42e1805b1cca188c211836d065208d418184890451009e6148b57084222541508739033900866148c250002004c037802106560012010cf57205200040378fe9185211e46128fa9065e36ec0b98e89017a019474f80dd0c0202e4087826d0382004c3b6848116ae0e3c0678fbf01060e1c022865f116a18c421a838b0286032c30890390f360a341408257047e0b4415387571f8e1afc3298f6d0be620e45438305014208443de898d13161ba40cc40058002108429f813309aa0c5413d844f019e04c43a182390086197c45a838b02f2001434c81750cd611cc01c4013984a00a40108c2b002623943b887690ee609ec2a182c70552198c1c5802d004e29fc23487e90bfe1084119402d800201bc4bf85ff095a0bc42108312802723943b887690ee609ec6148a6911d60a3c1ee81830c3e004c1d483c50a860b1c15486630716034c06a8070804330ac0008c2500de00b401a84d5062a008201acc25005200b4814803500022d5c32e806f04f615041bb8315019e104c15681590c9219842ff84210d32014c1738a7f07821da43b887e9017500d6612800116ae00a412c802d0cba01bc13d854106ee01fc1978e891d3e36ec06e86011d9222040b980bd00ca02e47ab81bf1ca238fc087826d014e12041c78fe9019e0c541568fbf1b9e012c81c822503be08b409f402d985600046128217185240a4016800100de1204612832f1d123a7c6dd80dd0c023b244408173017a019405c8f57037e043c13680a708f23ea40e9834516ae00a412c8e3f019e373c112822d0d7e13241338fbf1f8e183c0589039065900b6000806f090230941978e891d3e36ec06e86011d9222040b980bd00ca02e47ab81bf021e09b40538c2908f23ea40e9834500522d5c12c8e3f071e3fa406784351b9e089411686bf09921e6c14680888047008c0204029984a00a400082168053309401a806d005a25340148c2a805b00d43ae8b5700020b4c03680e7205230941978dbb02e63a2405e80651d3e037430080b91d9222042508e51005a09040e2810f04da029c7ab822d1856000403780cf1f7e) (ReplayFast.packedGroup 6 0x2e0058c29134a30ac3308979002a033a005c0190cc6309461580010016114461580ef0005002e0018c2b184a007c0008c29019e015418b9039071e3fa481484791f7e3ea40928f571b763944007806500160b546e786c91c7e048c0e08387086a15c400a89ab134e06840b784c70916120418e8277086618a400b82a905c616f47b687d7150e02540184019985600040688541072a034c3d1401598522efc3f28001063a2d5c263831706e2006400a838a803330a4315801902f2202c021401f8cc60004067809705ee0aa4219401998520f042c28018802f40e47f4802f1eae0e3c4a48c2908f23ea476480df1056005a00cc2a10645005e0e986530c221afc3cd8fc704f209cc3ab828904ad005615483f4802708fc3ab81dd0575002e005800f80e606a2003c1a708260cf4003400980020c7425d817a800b2d5c33780368003033c0048001062a147c61340019856033c002800f00020b4c00c40018002003c33080130a820014004806f16ae0b4c45d807b07361762009c0cf000a002445d800f185219840c48bdf134a29fc16f82be801f003c0678014801f033c614800503120024007865f00262f7c1098017166a223c11e81c7054204ac0b285c909860f0437684f3005a26b400f4017800a0064009c009001e22c46148b570eda185c1098035000a009c6e78c2900523db40078e5100360024458876d16ae185c6dd817300023a2405e86c9027a16c408782b1049606d413680f303120e047d484810f7e0e3c71f83310252098c7df80170491003e6148029000a002400980190c82008400790388027009c2408c2900523db46dd86c91b9e04f40b980011d1202f476480d70a9a16c44158fa9000a1efc158838f1ca2006c00981291f7e11e418080171c7e00840119038806f2d5c40c875d053900a60c98008804f033c000806f000a00646138b55001200a423482a5004d00a66138009032630a2002c005019d004e125823703b606aa002cc2b00260b4c001801300121904002903908d230a40118193001d005e0b98e89017a04f42d8882b1fd2005c22486cc801f309c27c811d052202d4007816309fe2a2c42284bd0552198c3c7824706f6013c0dd4023801222ec39e8b570eba1edc30d80e7000201bc166846918522cd45ef803d0ef62a2c03a8651158e26b42b783da802730ac0029039002630a42344013802629fc01484811b7638fc46c8005207205cc0008e89017a373c364813d0b620024087847901520a4401c81a51eda3b24415836103da03cc17584691f5204a41a28075120a008c0b1811d108a12f41fb84070301008e0048bdf134a13945108a1d14fe01d45678fbf000211a47d48dcf1b761b2471f88d90152069476481ed02e63a2405e813d0b6220ac13d84790cc2089c320838f1ca222ec282838b011a112415f86f1035e1b3436d801708de211401b8231056600ec12f4013800a40e40118029001219045ef80052072004c458865f008a084c0aa80411516057c1b784ad045601d4378859511f6240456483c1090e0594062875f04ca2cc436d86e9032101060148039002601040029039001d010600482130cbe22c45ef800520722d5c3b6838b0c0a18342fa804705860dfc14381870b2a08440208056804730a42344017825218443cd82830d7e3f1c3ab82970502005c12b8e9d004608fa007c0b5001e034c157404780122d5c302876d0426197c4588a8b095a01d43bb804192020972009c02900720a4400290390012004c27c80b502c6047427f878f0a8a211425e82a90cc60bd4007840706f601041b740139f7e11e401484810002001481c84691f5236ec0b98e89017a373c364813d0b623b2441580391eda38fc46c81ed05d6154c308810f06c203cc1c38fe90f360a0c004803d151601d447d8ac70026198c00488bb151602742f2873d16ae394423c84811b7605cc0008e89017a373c364813d0b623b244158e3f11b207b417585530c221e6c3208bdf071e12b404682ed02f2112436686bf1f8e1d5c00b84d901f60b3c086844f07b62c141ab40139ca211e42408dbb02e6000474480bd1b9e1b2409e85b11d9220ac7b68e3f11b207b417585530c22043c1b080f3070e3fa43cd82830cc62d5c00488bb17be11fc545809d0bca1cf423c84811b7605cc0008e89017a373c364813d0b623b244158e3f11b207b417585530c221e6c320838f02aa12b404682ed02f2112437886cd0d7e3f1c3ab801309b203ec1678847089e1b6c1ed40418bea082a01ec00911761cf45ab864117be003c1d183a1073e1514279874908c607341d984930932136412a85f50cc6040c088400f8ace102406880d30b1613d424b8495069a0da43c78333001d00e628f80088053309c28f8008804f009c004400598560014001401f801208f41098763166a18740e380290cbe22c4061856f0b2a197c00488b117be007c01f403591621d8c5ef85c10c1a0a842f5812b061500b60e3829b05ca0c7c4e689d3013d001600282d3000a0054010c6631f523efc6148dbb02e6000474480bd1b9e1b2409e85b11d9220ac08783610012064c0798c2709023db47f4802d07de3b247f48fbf0012064c7b68dbb02e6000474480bd1b9e1b2409e85b11056043c1b080f3184e12042128819004203b422b84590f1d00b601a83a309e60e7c1d083a3184e))) (q (ReplayFast.packedGroup 5 0x9417380070c4e010c2568009019e000400580150552198c1c5862904f6131c0b783a30a8a149409383c5005608340e88033184900262f8857e800f0a7c000825302f22f84335806305f1001618b8420800700140018510800b00041ad4003864200040058011185200141d183a1000e000c03780d3055e0ec45ab8009001a09ec148801501fe040458e82a90e7e13bc01287b7112a1ebc1738ae30bea036c0bc82a10a4a0f1400e835103e612b419a400d96ae001c1b840098006000400c80050742034c1d88b57073e00541c48b1d05e5000e0028001000617a40694003801a00141cf8011185200044818193184a0a8c00186c50f1e04840a081fb03de19ac004822e801b0004613835a8013190c0594007800e0064000800b0bde01ba003c167000100160008007000a002422d84e70201002600380050002002c58e8b130012001c00280930122023c122800309fd0026037848b085e13bc61287cd125e17d410440078002002c00380010976006419084df0b7a0034232878e800f01bc004846508ce1e3a002c0cf003e002c037801b0032004461480010642000c069866301a20ec4024802704de0aa4011841d0832103c3eb806b00ba30945ef873d05f200b40108005094a001a011c0190002000c00583210036007c03780d301a20ec4024802704de0aa40678b090cc600446148409151610ac0148299184a2f7c32080750e7a1b9447d84d90782008c01d402d8642123c24a869d163a183419b81d8805330d41df84ca804f09d413f87d70885007e0088c290002007c000846508ce1e3a00fc219042a04245f08c2712062a1c5aa8003032612fc612864305461b1415a81f1003d006e29a8001042a1194233878e803305bc000401180020a7c23284670f1d00360bf800d0022072a009cc29134a297405580ad00e1003e005838f207236ec0b98e89017a03742d8882b0d92373c728801b02ae3db41ca8fa90252035c0798c2908f2098c7df86111fd21e6c141857100de108400083a309020cbc00980ad008601c411c83ef14d20eac7ab86530d7e3f1c13c800f205209ec0a840139b7605cc0058e89017a03742d8882b0d92373c728801b02ae04a4308879b08422d5c0379039071e000406682531d3e0c44041902911de23fc00c80128047000422880ec80432f7c5ab87ef007e0c942b5400b800609ec4a4852b0015004e1398fc70026095a00fc56315a1006636684810d7d005e3e08390801f17ec05b400b803230a4067800b0a3e309c09a88bb1856000418e873d17be2d5c13082e112b21c541f9838a8017002c0074015800610ca007cc2b00020a7c23284670f1d) (q (ReplayFast.packedGroup 2 0xe2c33140078182198a002c0cf0002000c005806f000a00541548b5700121d7400b82a1062e09ec069866301a20924314829f0202001c01280ad0026010c061809905ce0e8c2a2800f0a4a049c61283c501f60832004c0010016000c037801505520c5c0678005063a034c33180d10c520e2c14f81010542) (ReplayFast.packedGroup 1 0xc2b018e033c0008003000a30a4005806f009a001c2ff8015062e2d5c154837104a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a40080000000008000a000000004000000084020000824200008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a40080000000008000a000000004000000084020000824200008000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40080000000008000a000000004000000084020000824200008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 45, 50, 53, 59, 77, 86, 91, 122, 157, 159, 175, 215, 226, 229, 231, 235, 242] 0x408a40080000000008000a000000004000000084020000824200008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
