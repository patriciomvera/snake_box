import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3446684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x102159) (leaf 0x11f80e)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb4d62234)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a29451825) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10416f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39462865)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a859)) (.fork (leaf 0xf21d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2ec5a8b3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043f879) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8d6a236)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd8daa248)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda19416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13625c49883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd0d9a244)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c71867)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc39857) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62dc59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdfdb824c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a3144684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e634c59873)) (.fork (leaf 0x1101a1) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1da3ac568ab)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x19e2444788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc758723e)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb6d66234)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x124818)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c43786d) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xced96242)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c71867)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12689c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ba354668c5)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c234466891)) (.fork (leaf 0xf61ac2582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbbd702de)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846c8a1)) (.fork (leaf 0x102a03) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1d439833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x103145) (leaf 0x6604c)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c53867)) (.fork (leaf 0x15626c45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4781f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12789e)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3346288d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c48821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc658523e)) (leaf 0x3783f0600bd1742b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb5d64234)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c457891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 3 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b857)) (.fork (leaf 0x108a0f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x420740c815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc51833) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdcdb2362)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb9d6c236)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x10f19b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe05b9370)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3344684d)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3ac578ab)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb7d68236)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10314b) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c457831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1181ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122814)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac3282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b724c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c678c7)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbcd722e2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0x104a07) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11a804)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x123896)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1622b45282d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc4581300)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d452895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe24e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da374668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b44682d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0xf61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb5563234)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0xea1cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3646b897)) (.fork (leaf 0x10716f) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39452865)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12222408809)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x120890)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x2022043f861) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb956b236)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23bc758af)) (.fork (leaf 0x110197) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846f8d1)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16626c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10215d) (leaf 0xd159b244)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c4768d1)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3746684d)) (.fork (leaf 0xee1bc34867) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1da2b45288d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc758730c)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10114b) (leaf 0xda19426845)) (.fork (leaf 0x1622bc48831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1131ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124898)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1171a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c437869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcf597242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5)) (.fork (leaf 0x1762bc5582b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdedb624c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d638c5586b)) (.fork (leaf 0x12223c46889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbc5712e0)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22644b889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10317b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb355f2bc)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c69893)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105145) (leaf 0x6a054)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe25bd24e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346284d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e638c59873)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x106a0b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x17a2ec568ab)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d239c54869)) (.fork (leaf 0x15e2444788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc6d8623e)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb6565234)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da3345686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10a16f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xce595242)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdd5b324a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xba56d236)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba13425845) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12581a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846e8d1)) (.fork (leaf 0x10117b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd259d338)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11519b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45282d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc8589310)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043f87d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb8569236)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213425845) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd85a9248)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437831) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x122894)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de39c678c7)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x10116f) (leaf 0x131832))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x121812)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbd5732e4)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x10817b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb4561234)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd45a1246)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f4588ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc4d82302)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2d452895) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268225fc2dd0a2512f61228220855f0abc15482a4896f170453d44b387fe101c056842d0591113e15c844e8963123424786a6895f04bc20d44ad8dc612ae5108a0c89530b4430e865b0c2d127e1108ac50439126e53d89131456297c3fc88911642224a243ca1b138a297a23fc75108cd11c64188b1f106911a64aa8957054d119e420883b0595119648b891f15111166465845888c724344838a8888bf0d241a582a488bb099c44b8459919e0b2a227c2b3054901fe03f8704889b170453980c3089303a407582c8888f0d141a182a484cf29ec4498267112d0d7642f835c88870c7419182c8884f3bc4780435186a234fa20ec3511a7910661a88d3a882f0d4469c441586a234da170c2e118a9104e1708c5288230b8462843fb85c2313a1fcc2e118990bde17b8c4687e70bdc62243f185ee310a1f5c2f718810f9e17b8c3e86070c0c61443df8606309a1eec30318490f6e1818c2287b30c0c6104347868e2f4a1ebc34717a10f0e1a38bce876b0d1c5e64305860a2ed2194c32917490ece1948ba2865f0cbc5cb42fb865e2e52172cb8705ca0bec5bc43af85ca2dd21c8ca6d0f9d0e165368628810329ac040405594de01521c1c099079e03721afc87506bb247447c43598d622bc435743578bda1dda1aac34105490d4e16785bd10d616e21a8cd33000234d219bc73b0e7a1cfc3a082cb10b2216c544402b81ba00ac070431390d229ea188c95912b60a9a031ca7905d2018c1784303983a0b4460f42f79876190461e42e398562acc616415798ae055c62c42e198920b54625400b97ae002c19c8347180e0b845e28bd317c6002c6048be917e50b865fc8bbb15562ef2005c35106a60d1c5ea8339178e0cdc5dc832917560c4c17182f706060c44170800b1dfe3bf459d400b80162d22170c2e116ad0c461888b6086070c0c5b742f785ee2dfa171c2e3171d0c4e1898b9c86a72f5c5f3435197d22fda172c2e516c60b345b242e585ca2d9a1a3cbc905a62f2a19cc305066e2eda182c339068e0c1417d82e517122e2c5c18b7716f22dcc5b3818d16c90d1e1978b9886730ca45d34337866e0cbc1898b9a866f0ca45d4432f9722000c5c94329973e0b3c5d0431385c60c145c642e385ee0b8c5be42f786060bdc5b6430386220c0c5af431186220c4c77e8efb16710c4e0058b4686230b845aa430585c60bec5bd42e385ee0b8c5b542f786060bdc5ae430386060c1477d8ef9166d0c160058b4486070b845a942fb85c60b945b442e385ee0b8c5ad42f785ee0bec77c8ef716690bee0058b4285ef0b845a842e585c62d6417282f71dea3bcc59842f780162cfa172c2e116990b8e17182e51dee3bd459942e580162d02171cb4f05c329bc5a5400b94d62cf2004c00915d6002a16fc00915d2002a16ec00915ce002a16cc00915ca002a16bc00915c6002a003c0091592002a002c0051532001a16ac005152e001a169c005152a001a001c0051526001a000c0011522000a168c001151e000a167c001151a000a166c0011516000a165ca7114da2a12164ca6f14d62a0a153ca6d14e22a02152ca6b14de29fa151c00b14ce0022150ca6100150a7e52e800a853b2954005429b94a2002a14cc9f500150a5e4f7800a852b24e40054283926a002a13fc933001509ee498800a84d31fcc00342678fe2001a132c7ef000d098e3f6800684bf1fac003425d8fd2001a12dc7b3000509663d8800284ab1eb400542538c9a001a127c64b000d091e32480068477191c00342378c8a001a115c643000d085630980028417182c00142078bc2001a0ffc5df000d07e62ee800683eb176c00341f18baa001a0f6c5b5000507a62d9800283c716c400141df8b5e000a0eec5a9000d071e2d280068387168c00341b38b42001a0cfc59b000d06762bc8002833315d400141958ae6000a0c6c57100050626003856f0009061e003856d00090616003856b0009060e0038569000905ce0038567000905c60038565000905a6001856300010576001856100010536001855f00010506001855d000104fe001855b000104f60018559000104ee0048557001504e60048555001504de0048553001504d60048551001504ce004854f001504c62a580088247151c00441218a86002208ac541001104462868008821f142c004410d895e0022085c4ad001104262558008820712a400440fd87ba002207dc3db001103e61ec800881ef0f5c00440f5854e0012079c2a50009039e151800481b70a7c00240d5853a0012067c29b0009032e14c8004818f0a5c00240b9852a001205ac269000102ce13380008163099400040af84b60022056c13d000902ae09c8004815304dc00240a7826a0012052c1330009028e088800081430434000409f815e001204ec0ad0009020e054800480f3029c0024077814a001203ac0a3000901ce050800480df027c002406d813a0012035c075000101a6037800480cf01b4002406580d60012031c06900090186033800480bf0194002405d80c60012028c061000900ae02f800480530174002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f405d82e7154a16d22bbc8cd119215dc22c449b85be126a344cdf31bea16cc34447bb80021f7c3dd47d582aa190a3e7c2df14bd1f264dd89a08f7313cc33d45fd800217f2089c2d10232044a25ac03b0b6101ee167809700f509ae000826f04d5013e025804f13c21a9a219c2d102b604ac08941d9839e0762193ca1f1296283216cc48305b210cc19384b48f6f0d9c56883688f6b17bc36f83528f67019402880e48f63020c03683648f5f01bc04e83648f5b0dac55483648e1b23ec57c89028e1729d43868af30e15050e16a842f024a06a408d81428a83150407147098e1229d2383c70714e91ea600387ae8f4700043dd47a185ba295a2a2c2df0a8902fe05f8a728bc70b4c2f14795913229ea3c7c89514f51dd6000826a8ba3026c53885d08ee7225c53d45ab800616aa16bc2d712751dc640b8a788edf205453c476d85a2044a1f0c2d707c11d9e167807a8187030c5394759817629ca3aac0bd14e503060608a7285d30ba453c4753859a00b23a8c2e714f11d3e16c84b480e3000c038474d85a2185a130c00704c10bc61788a7885df0bbc53c42eb85d629e23a5c80f14f11cae16f8a5e8e0b204c53c40098012298a2dcc70514e9153616785b8886f00242a643dd886610dc54343c38e7a1392197c3dd065e30546068c0b01e229ca197c3c317d22fb45eb832e8587090411142bd857a0b0c15245af94861bb42d747238a0204bc2d3471f849a012c06e471d99121af464545278012149c2a6457b859a16542bd471b94e603bc05e471380ce0b22381c9db1339186e30d8b848ac7158c76247018ac63b0a1e1c3c3180518363068bb08c0f181c5df46ff94f200ec03482ea8dfb0ad44f0899c8df729ec3e5891511251be64088a788def29d439f87088deb26ac4d885048de7124c2418a868ddf368c1928da48dcb336c3a18cdc8da337cc4688df48d9f00ac16440d594f20ba406a82ea8d671b2c0e082cb000a0b22351cd190496345a34bcce919b62b1c66e46939b46210c6d2468991b22a22341c99714190bb61768a788cff02ec539467b8522109233ac12f084519ce53c866b85e22a741764661923223e22fdc4670bf60b2a32dc52f0445193e2828a891432283a326c9e11339192e46688c915111926139842d080517062e08a7301862a7405f46478922052c23046458cb6198415346438452086a31dc229043618d60eb81d5054918c63388673054d169e24b85a68c530b342bd43398cda1994153430594ea1c3457e8708860718dc39e873085ef21ac43382a685c7037c55480e485c323f459188f880170b8c31482e105ee0ca461c830300162f5c1828bdf17d22fc2005cbe906722fcc602800b183518a60ab8c6285c731d4639862905c63192314c329186a0fcc20983df82ae3182194c3df0c520f0c602832906722fd2314cc19078630045fc8c17181a2abc60543c386522fa45f8432f85ca2f6a194c2e5060a2f82172c3c30c5218c4194832f0c360b92318c60d176518a63038bc08c372e042cc8b828c2b34940038d268c27357c0028d608c2338bc1e98e2c8c1f3a5c23e8e9887af3b8416f8ee2868f3ba40048eea86730c145f283470c0e0ce45e2430587ae183c30683048c1f181c5e1460d975a29d425b8bae8c17354c1498d508c1318fc3cb87348c0f2eec04d8bbc8c0b36746d88db31b4636946cb8adb1b1d180e16582d3059117f614482bd04d517ee3e388168bf31cfc39e84668bc3000415885e08bd326e44cf45e184de09aa2efc70b14e908ee53a8a210e0d08ae53a823b04561c1a2eeca7503ba0b2c12382530e0d176e355823703ba0b2a2ecc5b70ea6136a2ebc89114f517563818a74846f1a9c11b86aa8b6f1d543ac84668b6b0cec19982c88b6737cc6fa88e114f516c60e081748b5f282c5928a1086ab0cf41aa45ad933e2c344d345a99482253c50540cb86c2032c1b345a78522106a2d2c15508de05e22d1c94712920a9a2cfc22b048e1aa2031ca7905e2018c20383ff01e6167a2d0c449007202f22cfc0ad059116763bf8a73007a02f22cdc42d085e0b222c5ca7b0f96242c4348a1d0af9162653d8897163622622c2c44305d515f64498a7a8af3237447182ca8aef1b14544447d88fa26f453c4575885e046c2014573885e046c202439194f229ec133889304ea0e422b8c245028e127a2b7c68502f62aec0ba456d850e10b42b5c425156a107a2b4c91912462a222b3c28706ee0d8a2b2c87f0bde23e2266c87f099900be0178a728ac73afc7608a2314f515863a68a888abf254c4a882a68abb323c652455b924a24122acc7c11131155e44d8a7a8a0b28d4282455589b620422a9cea905b23aaa2a8cac10435153e12680e48a970b2c2a4c7c71135151e3d287a901bd150e51a8a3f09b5150655380de8a6f371c6ed45338cae27844d045259c760b5c71e451f93c226a228acecb0a29146e12280de8a13142476a45158a123b4a0ecc1d914ea1cf439b451393c22682288c6b70d762a22287ce79086239ea286c83715e220d2285c80f14f1142676782dd1da1141e3fd88308a0b28fc54444ff8de21bbc15344fb839e086227bc6571351139639b8b170e5d13763538b050d51136e41e883f151113663ee882e88bb117453d44d78f86203a26ac42115a2108a268c875123a240a266c87d054d13264dd865713c2) (ReplayFast.packedGroup 6 0x25b457a81d8932f1f743e189470f45265639f82ca931f0b0415d86348ca3194432a82a6931732ec667498993062c744c3498594f2160c4c249878b1e2784419498593761c1637c8b190e09260e2c789e1106126062de854c92ff1cfc399497d8b7e22724bbc429090a108a4b9c73f0b8e1cca10cc2191576087a4b7c57f0c5125b631989698e7a1cd24b1ca7913661f2c0e3c74b038e1dc22a5ca7b08ba11642df854a92af11b4323494194f61f2c516857c9277172c2a649398cde190a49bc227046a087a0ecc63303b124d612080dc926728bc53d493194f616fc46b46fb94f628b437d492f94f211bc01e82e8925b13cc2818a0a8c6f18dc39a492993ba0022493c959062218c4314491388360d84320809b09c9240614988c306c123fe3bd87498ca61dda0bfc179156205fa3a2c4670e921d12333c6670cc60a9a47ec15105491efe3df87d30f4523c61e283a08d77275435d86aa84bf20bc418825f0bb5197632e8659054d23b62c0862891d319a44f0899c91cf0bac56582ee91bf29ec2de8a2d11af29ec3e5888a8fb30b2c23387d9106d23563e187a291a71dec32f87768bf717ec53c48cb94f616fc38482070ee5232639b8b030e6523063e087ba917b197c4da89a8917700c40a4875291730a343ba48b7823605f20e9c1d303a20a92094c1290ed922d60ba8ab902ed22ce0d481ad059122c61e283a0915f197c4dd899e915308fc1148147044500ee01d81ad02f5229650e89451419058e01981630ea517962f2854c9137245453d4899858a0b1c152489792962534153474589b61d1423348958fba1e8a3e6c90f14f509d613a87cd14f1224e70188919bce372c6e9427184e2222e53d890b0af9121e21584ed08490b7e48882df0f06121a3fac501025a106a306ce7d0c191fce72c8e6a8833393471184188fe337e470647ef9b9e378a3f6cda91b7d1fae1da8d928fd335fc6c946159afe3662309c6150c251f9e6708cf68fb7338467e47ab8bee332a3c5ccb719951ace65b8cd087f30fe4652415782ae3202351cc69190118ae0ab8c7a8c4331a463d461b8c161fd46fd460b8c161fcc6f2460b8c161fc46e8460b882a1fbc6e0441587e21fb46d543f1876a1a8c6ca43b58c160ed41f884151a91182e3058d80876b183c1da87eb1a1d183e30787e919f1183e30187e719c5180e2fb87db199917de2fb8621197117de1fc861b194d0fe61f383f919210f9e0ab83e718f9055e1ec815718d5168600e801b0b4229ca016c00f001a0b3402682af0059174e19d884910a20ccc30145638d8606e4359453d8f060b7c48989c51456297a29cc7ab0f1512963d5862a894724b42fb44a193d6272a1eaca5911cd095e52c85d280b7095c02d408587aa0212213c4a5094501662528058875f14f425041c98a7a07221c0c53907010b961728bfd075e183c60943d985ca0f642138bfe8aa7154c2b147fd8ffa158a404c553101122263fe8808910f39dc74348859cea3a1a441ce771d09220673a8e8490bb3954733485b9caa399242cce190c0d215e6f88e06909f37bc703484d9be23812425cdef1c09210e6e38ddc906b37246ed48279b3e36d2411cda11b6920766d08db69037105c6c543519a060d4240ccd0506a1205e66c8cec902b335c676481399b233ba408ccad1985203e6578cc48017002c64e480d8016326a172c80d05ca2f72406cbd917dd0d1e76c834688273b5c1a343f39db23b721efced71db90ca61948c8487670ca4641400b8652002c643432f876631b2194c80d07be104c1f9832f065230da406c3b318e1202e1d98c6e868f3b6c1a345099d9a14222b1cebd0ac5202675d85628e033ae438048019d6e1c022a9ce950aa51ff674985528c2f3a4430b47f79d1e185a306ce8d0c191846745860c8c0f38ac303441d9c521072292ce270a4a184471a45258a4a390a3facde10fe737343f8cdbd0fdf369c3f6cd910d47182c6be44179a9e105a208cd4d08210fee6a583fa8c27351c1f8460b882a1a8c3098d450c163552309c6131ac51a8e6b68d6e86a334541a843eb9a260faa1edcd1107b5185668683b4882b1fac20a86151a161a8c68d46158c2a34a23f5ccf50fd3337c3f3ccc90fb732d4310cca30c3732341fccc7907cf055c63343d998220eba0abc60f02ae0fe41f38c2f181e0f620abc15718b5183e5fd842797b22faa17dcb7305f50f5e5b882fa868f109c1a383d71dcd0d1e1a38eee884f109c30783d71dc9183e1a38eec8aa7154c753860f1d3d154e2a98eb08c2f185c752860f1d39185e2a98eae8c1b1834751860f1d3518362a98eac8c0f181c3088e388c0f1494723441d883a184471b441d8a4a391220cc4190c2238ca20cc5251c81105e20b84190c16357220cc6131ad5105e6b68d768823104420b860b1ab5105e3098d68882335b46ba43fb87f610443058d588823184c6b343fb9ada35ca1f8c3f107f6182c6ab43fb8c2635921f8cd6d1ae10d461a883f10d46348a1f8c6151a610fae20e83eb0d4634821f5c6151a5d0f6e20c83db0d46347a1edc6151a590ed620b83b50d4634721dac6151a550ece1d98411065e30cc1f843b382ae317a1d7c3af07f60fac1ed8c30875f055c62e42fb876a181c30683b305f60ebc30d42e79c3e38744878a7a817b02cc16880b107fe106c31086410c2d02ee53c8a73007a))) (q (ReplayFast.packedGroup 6 0x71c134496394f21f2c4d9877112c609a613482ca9277179c49d4b9981d2023c0704b978eb201dc3aa4b958a622b820e0cc89191606e40e082c897270f3c5c8c09906c12e3e0bb80ab02f12e36320863f083d2e2e07680ef150d2e2607a82c8970f1e7447f4b858a5a283259fce69110222242848e711d021fdc4008515167d2e0e01a8b8182a605da1eccb0707b12dfe29788a496fb24942f688f896871f341e9838712052b5616a82ca8c57225c46a43f984ea1e8a17dcb4518ee29cc17d8be90c56157459883f885cf2d0c1738e491b6637146d68ad4938b2d0c1738e49138926f65a189bc8ffb2d0c3fe485985ce216220cce4905ce1062306cb430c1918465a186108a4b0b9c292480b968a202a309ca310c250ed65a28a3116820ed46cc43fb94620fea208ca310821206e518881a87672d141d9432f968a0cba0abcb41168a055a194cb4506510fc65a28a3116820fc23f5cb41168a28c43f547ab968a2d043d54603968a2d04301460b968228c45a2860a882b2d045a28a31082a36fa5bdcb41168a18aa307cb451682183a5bccb4516820fe21f3cb4516820f9a1eccb4516820f62172cb4516820b922fbcb45168217dc668481180162042407c00b101d22265a188888aa72d0c2a948099686202230bcb430c2d1fde5a187f690bb392442e485b9c92216a20ec2e70839181e1738e1b0c0d2dde7248e5096eb3924729427584ea29ea5b9ca7301d600dc061444b889611f44d04b718bce21fc47c4b6f854a0d545b6c28d06c12dae0bb806102f9057e0ad815f05492da6225847d134105960b2816705492d9e337864c8eb726ac4d88a888eaf1d6c3ab82ca96cb0f3c07080df012a01341524b63845205540bb4b618f3a19a43bb4b5f81822a6c05f4b5d8fbe296258cc78f16321dca5adc86f10e20a9a5accda30ba636921bcc37106f22a1a25bc4b714e92d5e15882b705492d56376892c930f27844ee898696a7053c3214b51912e0a9c3e28964969f090410f432184520554110431f863e0c845434b4d923a24125a5c90b11f52d2628488010a2a2cfa5a3c72f161e1cb236dc6db14e9271e4dd89c6901b26cc4d3400b968a203400581b118ed002e1d9800a968b30ac08e8c2c968727847504b4185f629ca518ca3114f52cfe76f83468b93179c2e4854c967b09145234b3b80de01b405f4b398836107c09889a49603054c5804b3782aa122c2304b358bd616444764b3394e608a4018875896631c746324b2785222c96245841a964318cc36186ae916f054c57b4043808600bc3a94499893212344d040f9835222da07bc0f901ee0d9a58fc3b907412c761498291163721044c347b1906608dc23347af8f621ebc0614b0d9486253c50a4b0b854e0ce42f585910c512c1e60680f1181506560ef8195054d2c1614883c106d52c0e2f385eb054d280e53d8a0314f112a6153855f0c7a12a252aca7912162952580c04d15ed2bf64a28a14851f1dd4574828f15f727844174af990ea2bc257bc0310ea52bc65228a0e92ff2914281836a8b8b17144bf426584d209943c74aef891a1182312ca750e7a18942ef4aed937613da3e7c9b70f9d2bae4f08597105d27c637c82650e9518b615383390c5a27c2127c5b9049e1c22574c28b0ee92b9e01a875292d329d4115896895cb166c26a408b8116278a274c4e915c7138426f4ae18452055410e4add8d6a18cc1ac4ad59b8627166ec8deb138927f64fe877095a7123c4184ad189ea137a044c08913c52b3635a82ca9597166c2014ac9856e0ac452847bd8f7a1e8a561ce6d1cfd2aee092842f09a92ae653a873f0b7e0f5a559ca750f021cec3854aaf934a15aa1ebca750e0e2bec38442e597d20b9217dc3d7007e0bea555cd831b2d2aa64cd8a0c836332240d88c8a954b37cc1be8df4953b0b244598a99806e05fa54bc58f05952a564ea8a93908226222bbc5770d552a46280829106c22b841b64a8f8aee0b5c54449f1862227c2546c41f159e108a545ce5d1cd929ae53a8a7b03f216fc11d427794f609d45358276950b0f7c2094a8399121b2c6454a818a0613cc5074a7f996632ea53ec6330d5e094c39b4a7794022672538c6330e6a094c3574a6f806205fa536c59506212616420898494d3038c065844894cf298439b4a6592b229622bccdf30af237d2531c7f90af929860fa81f10ee5297e471877283f3081c0fc877283ff155c0ff857c94bb0a3420d4a5b8c660f0a52cc7c10f45295e11c8249134910ae276842b083d295613a81c694a70b0415d82a494a3072c0e682a4949f08e410e4a4990622c744194a478452051c10e4533937614ca51dcc890d86322a518cd4104ea350a4d2c42b134928be3e58964944f336c3ab8cdc944708b41138a86943711243aa49c590ae224c42c8e1510b610744e24a0981360d824f5c73b13d5280e3e3877104d2155a4fecaed0edd18de39e863693ef16f415349f5896e1d624f9c28d0ad527c615386190e9927be16584590fae231a4f6c24501b927ae3a08a8893cf37ac70046b183ba06cc35849e380fa1d9a4eec18302e206cc2ed44fb848213ea084c109150d275623382cb139f1f5c41b49cb935e26e454449c78c8a267a4e2c8811ca626f47308e711d0126fe3f289d9106d26f644487f70a1220041ef8515082526962148a86934708a42b84999839e) (q (ReplayFast.packedGroup 6 0x2f3c5cb8b8f0eaa0194164827314e629e401e8c9887f31b6c31a83f8993b288453a43f9895629d2192c59708fa25644f0883907f21e8c3fc8a790b2e2784575883905560c941784c9b8a0613cc5094c998ea202ec18e8bf686cb1404048836495ab2b541644ad389162b4a64bc0f101c132463e6870d10d229ea647c36706ca0f4c1498836991b012c3a94c87924a097a642c09917d52c3e4f08b0e977b21d45de407586d601d41b044ab90d212aa641c03d16c505360b4814d0b2e30ca368c6d11bbd29fe67486970dca29fa640ca750bf21c2a63ec05305c52e9610e8551174931ee3768a3f141d160e53c84670bf6160c36e4c798f9a0e9447d886914f530462c78c108eaf1d5c53a46eb8f2e1bac15386390e6d31d62cb879d046d31ce6d188511b4931c66738cb10f1531be2ca882e98db242c4814c6b823a0ffa634ca750b7a1b9c2dc46b98b1e1ae43554c678f9a242c4974b878dc22e1a631cb25091602a6054842485af192c16b4c61846616e2551c08d1545317e485870c98bb26b44e989a88dc71b8c37382a6931327744c44bcd875a2f3262dc63d0e99316623e899e961b1b645864c578bd62c5a62ac497095d314e04c83c506c1306e4a28c1a98a3054c0164a37946e1d043984b759a1208cc683432996ea0ca455f8c7e86530ca464b4abf9912322c55f8c7690db36ec6dc886d14f5085653a8a1f0b7107a60f48215054d313e1d083a707462a1a140c2810ee912be27a84ae927b24f44ed89b3135131360d781ab150d312e5448741144a1c22584c9a716122672624c53102c2088a623ca7514421b641eb4c45878a00aa621c68f0d2216e2620c6350ed930fe649871d187530f660f8bc6987731943518c93192a06c463b8620987308a42a8c551043930de53d890f0ee530d63e082f70f4530ce19c86a6986337f46ff86d11bbe1fba27bc9e109ed30be4348a7a983721a440b4b1790ea248447c4ac79b5a1bbc1344817943a216a409c8171026336c66e8cd3158e331a42ec90b10d2241242dca0d162e284a367c355078a032c3674061880605f40bb80610b35181e303885c87f7181c42d43db87b60fea1d9c3b3192d2dd61948c9890bb2dd442e4c0996ea398a20bc5251bf2384a208c4111462105c6c64b7788223622364c4111b0d14962928b76883b385c20e46c594f615e436486c50d1108ce1198a7296a328745a84c059782091410e4bfb8b46306a5e9c15d17f504f60a0813d17c90fe64ac83f88c57057431549998db62662465c8cb14e924ee42f85bd12752cd64348bb49273218c60446558caa2cd2480c66912711b7e28189008bcb1b7c2de85e49183219c46041638572058a33ac4f50ce904fe0b4813e9633012c602466b8cd629e246ac8490b6a214456a470590fa23522e1c58117a516ee58c8a7a8a9b1b5c2dd85c30a991b763828a788bc30cf414685e08cb31b7430e86590e99239e4738a78810312dc04046a390161a8a616c08d01c1059e36b81669857092c1208b46985329045094c279442283a612c10b150d308e3708a0c913b1f2c516889c98431f2c53c4c1f9c2a1072256c95b095930762cb86a698370a9c19c86390daa304a60cc4730852101a60bc79704bd30562ca825e95e3218c51086d915e1303e4318c0e9827187c3a64c118d721ab2395ca2b0e55303e1888c08981b092c10e4c0b839e2b42604ca210db22ef22eaca750baa16e20b3c5bd02cd12a61e483a0827f053409f86d509512a860708aa101c5216642c885a980f35ec6c14c0582922bda601c3e716f215740d88c769547038455180e4980337f45ffcb771c22149228dc0530a352b3635c8acc8dd71bac37482a697fb249447c4bfb8b461f143d14adb8d2629e23f8cda315b6369220cc7f108312fde492859710612fd62f885ef0abd273e48e89ce97e719c44a9899c97e311f44d34bef8e662bfc3984933926629d25f6c42f024e2a325f5c24101c12f9e0a7815305492d7e5af8a7297cb276c587c3391339175658785d48203269408081070b352f8e6f98aa517c3039c1644bdf998e1b946678ce487b329cc5f483d897bb1f345398b9714f600f45edc90b14f1108e18887a2819f106c06784228d6b1ad431986ae90e721cc43b82a682cf21dc2e6854c8067059c00682b900662f621eec0ed01de0f7422449f18bda2f6a34bcceb0d2e331c66746b18df227c435882ca97b721d449088f8969721a45a54bd98ea60a925eac3d3124a00aa5e9c6550af52f4666d875719b92f3e1148178897f0dec25f41bf94f211ac2c241bb837606fc5434767812a1d9a5e6c3ab150d1bfe06a86ff05912f2e7008e8117933854738841d178f2dd473049c18efa27043954bc5891a106a5e1c48d08452f062f885ef054d2efe25b888a977b291450a4bbb85261eb23f0c7a30fba1f843d64bb981320d9a5dbc0470a812ea65d482c8975f11bc5d74bb58dc2288450a4bb38dda290c50a4bb180060ddc1644baf807a05da2c2ca79055a16125d6c12b08352eae46e82ca8ab329ec48585589753000c165494b94f61f1450e85568cd7036c073866a8fc71f8c3d148d5929623525d3c9bb13512e961258734974703b4130477f94e61dfc01b8754974304740bd4b9f8ef61dfc0bc4b9d81be01bc06e4b9b973200ac06582c884d3363c6d68daf0d2635ec3f441c78ee2) (ReplayFast.packedGroup 6 0x93c22e40358e7a2652016c03500591db608c876c994f1c24385893318d5323601a8c8c994b04742dc410f92562baa084c40302120ffc087840287f329e41d2892e87e32b544368bd707e21fb45a083f896932c8c4048b489947339c659878a994321a44524c9f93d212344ce4703929e1c0a64ec59713c21aaa64dc7db07b531c601e8c708b5f253c2d74c71823230f623d8176986b26cc4a2899e97a31e6436988d2975b02740338be09727110c4734b91879a10da5c0c7cb0f092d9e53c847b0ea12d164348c2696831fc46c74b239d8e140c764480f95aa32ac407469799aa1a5a4bcc6410a0625e45464129823204a256acc9f0db63282556c595149128c629887d4930301941644961978e39c24a5c4630aad24b6334870291fb056447e48e58fd220e63f38612906b29e41648039037d17f61a1826f0bf90da61b48aad06d5201e1208218900b09040aa82290a5a088a1f3cbd717f22c1c1f347a3854e21cc3d1480397ae0f623f5ccbd199e31c23e8c6c91b351e261528787812e0d822ebca7b0bae2c8c3c7478594f6242c2ab47178ba6143233fc291175919c6338874c8beb05640a8845e80bb017401482ec8ba3023c2e845ab80622e022b3ca210db22a0229cc37711ba2b5227fc03f007a1dba250c50117210f56148850117250e466d185b51b490a566d886051b4636946398d8310922f4412bc3db19ca33ea069cda311aa3692064c9e1133a19b406984ff161e21fc2fa89e1133a19b4069825709fe2c3c43f88e90cde0f540f18b0914e608a449681df0b5a11f424f824b0846128450a8a3f146a032406988e913c22674337866d04ae2c3c1ea81e3161229cc114856710fe2d0c3e684ff0b5a24b42508a15146a28fc211849f0496077c23e8c370afa0a542be8a7b14e608a4403803d072205dc3e8811d0a7229d411d8c690e760a7c3c2429594f226dc4d687f9100a0a5453a40c9819200f401f8a79136e26b453a867f07a60f141e789030a0e242434a85aa8cff29ec44585bb12161fe414a45f5941a29ec5108a748be71f6c3f383db0c262ddc6c288230c0a1faa2e8c37d0f6d16ae4f58736852b099c52d8295006e16ac53d81f90e7627ac165856911b2163c5dd88388b571cdc34a84a305260a44419429584ce29ec0bc8177023a08ec53589eb05960a542d544a380ea128a2d5c58f0d9616aa2b3c0d3161e21fc3e685ad07aa12840ef89610af9128664e8a7a8847134c267821a81931d5450d80c901a2032a1eac9e1133a19b40698b0f0cde2c2447485ad14e613fc23e8a7b14ea21fc4968229059e16f44c08a210956026c50a87170e0e04740bb803d006229e442e8b4b07a614bc5b780170c75095e4f0899d11d219bc12b8a7a84b32c0c5fe42578cfe29ca069c95910fa16b44748b6704b212842b380d304ae08a45394257848229d424f82210db612ac53d40d384b2128443e878712b216b447480d304b212840ae89ad136e21f40a089231232095c3e08a7a84af108c14987d314f62d2c4858a750db2326c4f58a21142629cc2f98a150aae07fc25b82290bea28d42828b7304ae0f543c985d111ca13941be84a28f0f240c4858a7a8cff0904114849f044229d436d84aa8acf1f7426888030f45128e2cd8b8c81b3036450544a192b229d4250893914f5128653a86d910fa29e441a895911d2278458480d3146216b40ae8b6704b2285451f8c9b08fa05045398229007a127c5c78177023a12844d589b1094612dc33f80c30f9a2d0c06484490ace252a251ca750baa1c1c39d89eb0f0a19843c484a30be51286114847d14f200f40bb811d093e092c5c789a314ea1b644f08b41096e1754383829f0e7a1cec39f87150f0a1e243c384a3094217cc4e48c790532286c3548005152d2d0601e867f01862dcc5a180c9089203a413980cb098a12ca599c615158d28c65108a7a8677368c19d8da4906b256443e885b14ea288453d47eb9b8a20d46eb884b1bd621647008c3d167d09663f5825914f225644748b67000214bc19f8a31056e22c41d28a72946318ec539481980ce038a3f5c87d12b229d453d8a2110b509664ac88e913c22d9c12c899c809b166402688328c3704b4089452596ea14945a28a311682186c70943db96ea0f6a309cb750c250fae5ba83ea8dff2dd440c435196ea0d421f8cb7507e110565ba87ea87f32dd420a425994e608a443e8959000209641c6838f1202087453d83f914ca00c43a982930fba035c37f425984b2242c53d425992b205040b482590fba30d453d4259828205a412c8c3514f50c96148850c84b329cc114887d00020a4c12c8a7b194629d450984b7017e2ccc1fc8643044203241924ca3993629d250dca73171e286a64dc92d1626326a509ca1314f5326653d84b7142728842be46ff96860e3c1c5836112021b6c4964325872e0e741b040d99626284a069c95916ce27844ce88e914f6034c492887d12b21f345a18903071e0e2c5398229074a240410e8a790db6299414987dd125a03641b040d392b216b423e89e116122d9c43e8a7304523264539895911d22d9c00080d300620fe45398229043614bc53a86d90955034e43e89590b5a2494192825914e623a44f08b09045211f45b38bcf0eb22e5c5c78755096e1bfc36d8a750956034c24f46ff84360e7c37f8c9d1115326662f8a79007a)))) (q (q (ReplayFast.packedGroup 6 0x162414e87068d6b29d45168923123211143698a75190604744f585de81e71ad42708b2301e62e2c117875d0ec62ebc2e083e9194903ce59180f31a351ad620389a5045e05e403480af173212ca113c311184629d2079c4e116462e2c0de80af1972037a02ec04108a211542228a7314f21ad46778b7d01e6017449740f394e6010453c8455088a120424486b510a2100c203811d125e138c2708b8b126629d41d58b230da629d43bd85b9044e170202ec42f0ce603cc2248a7907560eb45a18a5705c62e6402e859a90a329cc020845114f2115435a8cef13d222f44a389491782319c47d46b594e629e4020845514ea308c2568959178231e449740fb97820d72031c85113050106539845507f2319c481845514e6018c22886b508ae29e42228c67007a08a453a821b125e0eb42448a4f15c22dd427381d703aa1b6c24083d3123a01041a184c317b203342e080fa808308a410d81d703aa293c45c863b00822f62443c343117113ee1498b8c80c71ad453c8a7308aa11446778cfd08a229cc031824b15c1018e228845514e629e435a8cef1c12122c6c78d7b19e60f64246880b18ee31fc61f8ca908ae32c465d8a7509f62f7c67d83db1b06365c3728cc7160e24945fc82fb0f161f9c3098269196a24746ef83291956330434b8d0107d61b243028caf1bb237ac4498c1f0fd2111433989e90cae203c40983511036366c40e884310ae181c56e8ccb00c61ae416588491b4a1fb46908bff181233d47348e71110e338c4da8945135133f6633890299c7395c2878e810af20b2c4248da50fda34845ff8e5d1cda39fc30b85530a122a1428a87010c1a1fcc20c8dcb0fdd332e36d864297c721244e74ac1859622962c786aa80c729d453c82d30b7e1cfc55c8305126628b4119840700c6127c1d583ad14ad1ad66bd83d910160ca44078cab091a31dc63f8c3f195233044098cf306a2206c539844508aa19cc53c848b1b1e2fa422b845113d23acc5608a7309163acc6bd83d910160ca44078cab091a31dc63f8c3f195233044098cf306a2206c22284550ce6363c22b845113d2195c68f8e0914ea32c45108cbb0d2e33fc1f586c91b36207435a8a751442347c4928bfd16e217ac188885a8d6b2fe45838cf50db20bec73488a50d66395c14a850f195e210c35a82290aa11ad66638bdf15e21b9455c878b19f6377c3f383db0c26360c30a87e904d232d46ec8deb10ae224c42c8c1f11022f1c7388e811692185c73f8e6d1cba2ffc69087ed1b4a31cc42486b515c12b066328cfd1a060fe45708643125e319c01e82290c4239a44528e0904962b0464884d11b962f3c5c78e57198e2fe46ef806917c6143c65b8cd3160e332c5548a75196229fc65e878b16422f7c3728cff0fb61f9c5ac83eb07b6184c67146b58596092c35a4d219baa379c6e58c309a3f29cc22a83f89a3b17b44928a249a3708bc0bc4d198c7a304a2dbc08f1541058e025816282530744094447f8b6e11fa68bc6230e1534565108b0c9a270cfc1d283a09a23026406e40c787a624740708449175a031c1b14d0f978223ea515c91d1205289648589048bcb28ac5128a888b97172c2f246ef882a0fc43f686ef1af134364a78a411769299e39f8a669a171fa43f64d098f821f8a131c33f074a22c212ec26304ba155a0fcca750b7e07e41eb4d07919e16ea682ca79074a0ba2681ca730452115c22886db043533f64a78cfd0db612ac53a4cfd94e608a422b8451043533e65218cb7141d308e5108c2299ef118c6644cf594422c3250bca17141d33c63e987bc99df0cfc1d288f099db18e43a64ce38d922f5c41388810a6e338a652c407080624cc6524ceb8f2e1dda4e5c7930f4e272a671c84b10b1336663b8cd899c31b6453a4cdf93ba260a66ccb7b199522563e289471129335e55282c919a337cc1bb8df4999b26cc4d44ccb8aba2cc456a4bd79b1e36143028d97195e09a46eb8bd6999315a44824bb19be637d45528bb10af1331636186cb05952f5e6f58cb51c02374c5eb4cc384ce00d265cc5990d5532de5108a74932b1b645218a0e89d713ac571402f805e2652656ca7512821dcc13383ff080e174408e859b0e0e30960018034981b10543f640d782322d8a020c041004a035c5c787b701960de41644409981a266207dc2e905da03ec53a840916e9300e42482ca881326942038409145a162408e84bf0e861c1a527c225149d211e39f873d13d6211c1654bd79bce307c6fe8bc717fe39c472e8e811cda202473f85090c2e2a14400c8010a292dd617482ed01f63092591c4e109c62a1a436c59900a917ce591886d0a1e3a24359878b19ca17ca1eccbd707b12b5656a8bd7180514964368ad517ae149259fcb23167d0b9e4368b2305cd0bee5eb8ad505f5271659189c4937b2c8c4de47ed90da1fb21dacad517ae2dd41da484390da210a29bc86d0a6d055e5eb8156882b2f5c56a84148f572f5c56a87aa8c072f5c56a86028c1721b456a8bd716ea182a5bdcbd716f5183e5eb8ad50c1d2de65eb8ad516f10b965eb82e48abb2b542ae45f795aa2f5c2fb481195aa2042005cad5001632b466245099646142228acb230a2932d64368dc299572b546554ca995aa32a2657c86d1b89329e33489b3128a147a2ecc92b0b2620ba182c305194d11fe2ec847f09b52656020875288bb) (q (ReplayFast.packedGroup 6 0x263c45c86348ae314bc6c944a796461002042c085039e129c2b8890b09e627a409185190e1a240c1e9809917d629cc1148d330cde053c0a989a11656111c23e80cb021115c612082188a2b15d416444a794f202140e784f313d229cc114803d094e08a42798291061a0c6418b88b70f0e34a40a78d32894f0cec04c8241044219bc0a7815316562684223847d0aea2e6c5a1875516ce02ec207cbad191d0cee53c8a73007a11ec5638b8f0cde2cac2ba40859092143c72b833b121631941978329101e32ac6588cbf102633cc1a88a750dca331c6698ce919fe0fac2088e091b2239a46ef8e890d2629cc5f483d9187632a465d8bdf19f60f6c5bb8823010a103c62f833a881f2fe44d18b0718ee0bec3c587e70c2636143028caf1086103c2798291062e34c46b3440f9b1e365c6c38cb51bb237ac42b889310b2307c4408bc71ce23a043fb85530a122a1428a87010c2239fc7368e5d17fe34843f6841514762a0c2bc8dfd1bce372c6e9408594e608a427989e90246240c1e98571010a2b142798291061a34c461e8b011a52044c20784010981021626084cf1832100424e840d0816129c698807516e60206042808090930cec53a89e913662684406866d11be168a3d7c94510190cee69d8a7908f615d42878e571a6a363c6bd8cf314ea32c41ec8c3b195232ec5ef8cfb07b6360c6cb8c65065e0ca44078cab197e204c1a886e5198e334c6748cff07d610443648d9b103a333c14a8caf10862fa46c88a73045238247348ddf13d23a2419d8d3b14f211ec2ba8a7514e600f411484f30246146451086d90982133c20083ff081a10b41ee811d0f5e113416487550e0e000c4878cc286772b1c5fc83e7160e268c4248c771b9632d46eb8dd31bd6379c42b889310b2307c4408bc7067639c451d8e8117621fdc6fe855317fe142472e8c3f15092b1e5fb870d0f9a02ea424cdad158e2d643098a3b109134d653c84f30522367c0a781531a6a36861e78d309b3f29e45398229052213cc1e7802d1a6231c469a4d999cae143c2c44d938c862d4c6c94d958f8e23743c24d9394a630f2558ca3b176110062038ab10801314601e8c511a6a07545a94d9194ea3452483c9071232240a6c6c5bf11c616ea6c5c9330af908c623c84e304613626122822284630e9c1188544821303b40778109089120ee3e3883b0edd361e3498dac9b03157c4ce4d7f854e06646194d7d8a5e28345104d7794422652625cc4b14e9359e114830d1ace30f410d4d67861a2c046b34d7597ce086a6b9ccd1135504a60a281289ae3026412680dc818f031c5b34c3d829e054c61e8be69adf01ac3ac4d1b8356346a604cc091ce135b61e082ab1a2531ae11282228e9b18f43a68c1318d535ae14986b49ad3348420e4d658c2626ac424cca30fcd0cce6d68da314f231945998dad0c2636943f38849066635926b3c1d5187a18d26b2c9ab0c05346636a8d1891cb1e2c4728d2098e72b543c54c039b4636946398c02987b111c1444b339af62ccc53c4109823604223f8c229187909a665a87f104d1358e6cb8d269ac32f045a54d5f80620a926aec8b3189a0ee403a4d5b936635642f785f10b46269a6acc90b11f5053631c814c88830f142204d57924a2c0c42e4d559be637d46a9c37306f62a1a6a8c0a5151930f601e8c3c9a9f04140804d4d85822c026a5c59b171a1a9a6a4c3111a8f0ce44ce440b881a102c21786b49a8b08e41104b8388f62e0a6a1ccff07d535060a9814f0f1114e63348b2a86fb0df429c4d3f94f200f46824b6d89e60a942238b6c9a7b029420f4d3b928a032269cc07517c301a45f04c93992632a268fcd1f05d12cae4d08b2b133915be0dc856e9a6f053c30d478986aa1e2240bc945102d34d61578d289a67090424f4d31868a1102697c08f06fa0d8a696c29106aa2ba43c44d2b8ac6322a3c3c3450f0d17262de85c89a53111c57482a49a4f36b465a4d2594421b9c5064d23807a2f3a68fc2f50ea1340e54e84490b6d33f64858bc111f533d6180830d0ce5338e1e983971205332e485870c997300fc01e874a8b931b5c2e4460f9be637d466b837b06e606ea220c09506c1089e1138e7a8677363c6bd8a791bbe3194307861304d232d46e988931bce307c5e38e711d021fdc2a98509150a145438086111cfe39b472e8bff1bfa110419d8cd6925f377c5ac8bb11b62212c65788591bae22046f5892e994b157465e4ca38aba1e2a61fce6d0a2a39fc3088700979737cc6fa8aa50a712e263088b758e021452472c8e50fd92c463f480d30fd92a7e6c28d968a73238c29c49bd8f1620e24d8cdad196a374a4d5cc89191607041698cc4917b32f445e492f979626f245eccc717be333c65145899bbe37642c4485199f60f6a3adc55d197a333a35ac36b00ea2e222c4cdeb10ae224c42c8c1f11022f1c7388e810fee2d22178c0990e3d0bbe1778a7885130a243ba42ef85e22a7c177444198ca37f46188aa519a21fb40e087e9087f183c309429d812a0372113c43f08820b22079c79715b901763e58a1d03fd01062468489090229cc222845508ae27a453c8673008219a402e83f9125e00f43e683ab075a240c38688fb168617bc2f8822714ea03cc49189190cd21224240845713d2168c4d489ab13621ad453a8a2d04662c443bc8baf0eb6047416e8b8b0b82) (ReplayFast.packedGroup 6 0x2674146894f03de107a05ac11502222a1a033ca7314f2068c4f480b5024202d4539822914f200f41d28b970eaa068c2808a7513d2019c53c8b2b08f606f2033c5e108f62d9c69f806707320e4c1798d41050e1452090cc390cde268423e8d3f1592201a05aca7314f200f411481a30a0227a405a80851c1233cc632832f065232ac6588cbf07b230ec6548cbb0d2e33fc1f58d7b0d9229cc53c803d101e204c1a8841104522fa40d18eb314ea3a242b88bf9013209045838ad50d6611ec17f8d8f1a7603246cd894f103a0a542ba8e69195e210c6cc8cb5024232240bc814718ee180c6738cfb07b6360c6cb833304c636b205ac0b514e629e401e81a30ae2090423d82fe816b34ec19d85510cde054c225809904822d3c2ba8a51051a0ebc5a1875505d22d9c05d80b5081d0ebe1b0836301c202d433584488243048c4f4810d031e1ecc24e83af0a7614d40908115172e12ca17fc38305fe0c2c176457194e608a44f4833b14f200f438687cd08f6347a20ac1cd03962dba1dac50105220f0469682bb0f110dce4a2880c85e729e423d8d3f15920e9401e8b67045215c45e78b8f012e022c5f087b6837b19bc53c8229007a0e9469f8bcf171e1d441cc8393037a19b45e982931a720daa0dec94516fe1b9c58741a394ea32c40428cc703460bcc53983d919e630ec6548cbb17be33ec1ed8c1b0a1e395c3728c65065e0ca46558cbf19a633a467f83eb16ee2fa4407881306a210446bb86d90ace3acc6ef8e89095612b44ac86931aae208c5fc8b3d160e31dc17d878b0fce184c6c28605195e210c20a8d571d1233cc7348a7317d2395c287869317f22c1c59e8c7705f61e2c3f386131b0a31941978329195632fc6698ce919fe0fac5bb8d9d101e204c1a8841110461814657884306e638241e2822907b20c646a681bd07160d545a980a3151a10b421784490eaa038c01b83b4837b0c340de83a7095110566c78d971b5a32d46ec8deb10ae224c1fd8b3f178e107469087ed082a28ec5418579112237f21dacb3b0b350dce6ef8c6505ce18541da8d791912322c51d81b91b9624ba179c373073a31941978329101e32ac6588cbf102633cc1a88a750dca331c6698ce919fe0fac20883d9187632a465d8bdf19f60f6c5bb81a30d26208c5f48a73010a1b641b98b7f0a1e395c6be895b12b214746bb85671d66377c74481bd1b1e366c6d88caf10861c0453982290db22dfc23d83a5007a15d43aa83a5073e0dbc17947019af2360c6cb8dad196a37646f588571126355c1fd8bf9167e2c1c5e38ad511ca10722c4c229028e15b454e436f975a162422441bd98ca0cbc194880f195632fc409835119a633a467f83eb08222ddc34988230a1e395c6ef8e890522125c1e08b0500ea31dc38086211af2360c3028caf108606f42ae878b0fce184c30a8d87196a37646f588571126355c1fd8bf9167e2c1c5e383f11ad106f66448c8b038206f41b783750de51c0623d83a5007a0aac2ba844305e517ce5ab8ae68b130a1c3d643738246068c632832f0652203c6558cb1197e204c679835114ea1b946638cd319d233fc1f58411010a35dc7348eb31bbe3a247048c5f18362fe472b82e50a1e29cc5f48c3b160e32a456a8cbb0f1622f43f38cfb0c260f6c6c28b770c0a3674657881d1086162465a8d870d26365c30a8d8f1af2125c186830108f600f463b82f30aea0ed40908c891b96183c2f941a3996233cc53a80850ace29e41b981a314e608a41d2803d0eaa2e5c60d847b16ce15d469f8bad00ce0b2415b8649050e04641aa83c506d515c653c847b045234fc6388b5683471b94632832f065232ac65f8cc719a633a467f83eb1af61b24407881306a210446bb8e690db23acc6ef8e891c12306c72b84ab095a143c4ac8a7317d20f6461d8ca919762f7c67d83db1b0618146ce8caf103a210c0d189c486e733cc53a8cb1010a15c41ce86e518ca0cbc1948cab197e331c6698ce919fe0fac6bd86c9101e204c1a884111aee39a436c8a211d663a247048c1b141a395c25689590a1e0dca2b8ca79010a29d436c856719e632c42b88b7f08f615d45398229074a00f469f8755172e1d441c98bad00ce0dac14382c88ae31b94632832f065232ac65f8cc719a633a467f83eb1af61b24407881306a210446bb8e690db228847598e891c12306c5068e57095a2564287837394e62fa41ec8c3b195232ec5ef8cfb07b6360c3028d9d195e20744218589034732d459982590c262fe43f38b0718e50216042852f0346073c4034263944e2d620d1c0850a5e29cc13181a3148d098e042857104c629cc4f48373052610341468701098e1ebc20047018a5e29d451082191202190c36c87af14ca092c5b48be708060b3c08e890b14d621246a44373810a098c1e289e914ea29cc38084c7067e1b6c3d78401045213cc03a836b06e612dc5b9840a86e729d45108a73045214bc19f85bb06e6162c20082310b36295c01b80eb043a1d543378b69122a32b2542c92515d521262ca87b08f0f119c5fb47018a5e0cfc2798a2104321b6412580c914020f143d683611b2a026c6158733184a128a0a6c7a50299098e042852f067e13cc4f48a7914e608a41d2803d04c61d5438d82b1056e03b431a890109be08644d0813108fa2c8c308c10b0ea115c619f84f3052211045398d4d0ae2))) (q (q (ReplayFast.packedGroup 6 0x29e423d8b670216040a031c66f14f200f4114891d08f62d9c3f88b8f17c6018c08e85b5006a20dc38387dd03391ece6958c8885df14bc177890b00aa2474481471f9aca1fa2380c9330f090c365f3849e85df14bc18682ef00a90c065228afc85df0c0448e82ef121e240a37fcc89198a322a335c34915d110ce00b8c408067075421940118022003c01944118dfe10421a8c351082118b637f881a8a130d4440d43f38a120fca1efc50907bd18ae65788428c2732bc6ec4605995e375a1d9c3b319550ca61948caa87d734041f54603992a32a20fcc1f914f51726371862c8ae3363453d455d9b2a29ea02ec05d14f514fe0e788048a7717b45c3453982822f4a29ac1410c55145e0a5846d15dd076e36d81da8a2b21ac2e442318a2e08c227dc9431a3112f64378a64870b04741c241e99a4229ea0cec19d03d100b60a9802c894f00dc07581ad008a01c2063c1cf018d12964858b4c87c323441f0443d8c622682084c0ed01de2e2c0848b23087a1002251cb8b01c112760758bb68857161c4b7427d84fa1dd2207c2b7081d109e25289cc829305240a282a4881f05246464227844e39e207eca4d0f2e03f21f4c7970da61dda1f1c12908bd0f6e6728c9a87b3073c120865a87ab24744df43af92422892183c307061603721b9c78b13561572199c91d18dd0a565f3863a831f09040e7821882df242c48140fd8c7e2d1a033c4b716be03a44fa8b7302d605bc5654055831e01540338a7518461b845108a0f12b625644f48669134226b44db86690dc228d44858bc119d61de4664406780aa29d4369806714e60a5453a8055031e0cfc1998373075e0cfc27985170982100468a840d01f90ebe1188495090a0f142798d1501fa0a4c2068a65080213845c58aa10136023c1d787b50c610ebe24c847d0aea16221b9c05514ea28840338333078a29cc14a818f067e13cc4f48669134211f42ba83af07aa314c04c8293050e1edc5cd84491b1a092c1b98540875f0a5402a818f14e6019c4f4866914ea26744ac8a0112b6268423e8575135a26dc510879714e20ebc2068b1d080604744858bc114d633ac48282cb0ef215a43e388db0f090ebe3cb8669133a28041e2833f09e61eb41b0809b168e1ccc251873f00060b2c46e83c509e60cfc334899d14021e5c1b0809b168e128c00e8037144208a422685ba872f25d44b88b4681fb15b424a8ab5090a0f143d6842b083e35745c5840b006e011403882e301fa08f459c43738b321ec21b7c7fb14c50cee1f183e902f705f454d817a8667063c68e805485ff0f0454842f3987632a2173cdaf19690a5602a89e90cd22caa131c4fb0f61063e53c806700aa29d414a8067031e29cc1314295984628843708a81128a11ec2ba8a73074a00f469f875114e629e41d281ef07360dba0f7ca73007a07ba131ca7908f60e9401e87510aea0cfc279836f074a00f40f7c755045106f62248aa083470474383418f80aa27a43348b2a824314bc6b641118622308a05dc4b716bd02164d284a680cf01544f480671ab21dac2f785f1133a0c42033c05516fa29cc53c8067010a11ec28085750482026453c803d11d225644ad8bc10175031e5f382c281770b8463c80c6810b27a429c406780aa27a40338d590ed617bc2f8899d0621019e632832f0652203c6558cb1197e204c6638cd314ea1b9467486ff00aa0f6461d8ca919762f7c68083eb08222fa4539811116fa2c1c5fc8ad50f161f6c1ed8b771b1e366c40e80850a1e395c11480671c12377c7448a791af611ec6c186051b2e32bc42180bb14e608a453c847b0aea13cc01e86d30cd223a44ac895b178233ac63c859d172e2d9c0758449175a12cc14384c50f5902ee7598c23095a35dc4ac8bc11cd215d463c82e70176369208ac0ef0205044602a8a7313d219a447489a108fa33d46ac85ef0be20c42086c229029e31c2042c05513d219a4595406780aa083c10b820514ea29cc36989e90cd2019c6ac890b1ab626842f6876119c6240c23e89b7135a2e64030811d0e161cec3a0856880cf31941978329195632c465f8cc719a629d43728ce900aa0f6461d8ca919762f7c68083eb1af61b245398a79007a1e5c3348217040a203c40986ff08222fa47048ddf13d23a240338e570a1e11ec0bf8b8f031e2c845d88b7d19ea23a45ac8bf91b1e209c5838ad51b361e2c6d887db195e0f6c4218d831096365c42c8dad196a37646f58e01183e2f1c0428a7314f211ec01e8217040a13044ac895b08022f042168c791435040e59184b28197360c6b140859d6635dc59f40678cd227a459540598cd233aa02aca7513d2068c539806700aa016461c814f02a60ed41e28c390cde26740a7815306aa051c510808505260a345f38a51059e025c10c83110f6e36341258848810b053c0a98355094101664f48a75010a019c02a8373095a29cc0d18058816b1b9467240598a3a048c2808397073a03244ac8d570132090425080e10f6e032c20680ef01da04242008103016901560338a730452068c280808513d2317c48587af1206026412083d301ba03845cc802b01de03b42cd84010222048c02a8485028e12f438f80b514a20a341b140558b3208a44f48123022a14d429f8059084e01540918291090602d41b1405580aa12740a98031021a05fa088c5010aa20864337815314a2) (ReplayFast.packedGroup 6 0xc45e780af010a0e8c58f405b80c6016c0e880bb101a05642368a75091e0e6c2fa838b0cd229cc24584810912018422f84a500622bdc08a80c10b321d5425b8a49046e08cc24d879f0ec611fc18240bb83a2018c02d815908da29d4247880d123a0e6c2fa8a73091612042448061022a271422f80bb05a600bc0ce41d180c6016c539846d14ea056451081d10dc2123c245818507de247440684890902045411882070cd2115c51280610456092c3ae824f096e2d7c1d18387010a1504070822f0b32024c2e5828f1abd08ae11b85990a820e1c5af84b704561abc12382530e0d081e53a8a2102e62034485838d072a2d7c2a084b70b32129422e822b0eba1d7c25841d1891629d4510848f1281056653a848f0916226c48e89c50b7e233c39f85c7144a15643da85f10dd503de36586a880b7016c539853e80c3074430d405b94ea2884244848100c611b453a86d30f2e242c247806118da0f4c4928a73022a016c0b981890e7a18cc39b809b01c6166411b859f12521d7c47d405b80c601842368a7518da016c49189190da6123c07b85bd0cd235642f884c506220ffc59a89a918ba04744db850513d61de42ef40f780c2242c53a857d04ce1f0407b8bc11ab103de36987970cc618e42588a67152d016e245806118da24941e984f309121204031846d14ea1b4c3cb890b14e604540ac817303121cf4319873701360d8420684010806138c08e8707125212dc1198b5f01c617040618b7301ee00c41d8805b10d905660318a7500c2115445c8207096e16f4236866918da248c48c83d314ea1b4c2478d590be20c4459a89a918ba28d44db89eb15121de43858229023a2dcc0ac4207891631b41e984f300c629d4369890b091e054202dc05b076d0566205840280c329cc244848100c611b453a86d30f2e123c1188061030a1cf4319873701360564245848f124a165c1bd415982120f1407185990cd208da030c06304620cfc24584f3091212042368a750da6242c24781030212056419f890b08a60e341ca820709e6018c236848b14ea1b4c247806082b323c41e288b9074602141178151096e030c01881550c6a08e432d415188da15d453a806104ce16ec0ac81510ba20a941bb80950ae21eda103c4b716bd01862ba82670b7617441bb82070dee1c1c119811d00c10dde23382cb0006163c164883306ee2eea44dc7970da61efa05dc96308ce29242c784590a9616ec44d80ba9283258c233894092e3335c3078a98833f067c3b7493f867e24fa4b7c6350c8524ae1f584108b9712dc06143ef9256165c4b785cb07de20ba4b7c79d1256165c12f493f878a24fa4b1c5bf1a0d2506524890b12e124c60ff81c70aad1436233850c86f719a460b406380c612341bd455b8bda156a497cdfd0839236e0aa8c38910f2ddc6cd46fb9bfe10721bdc06306f629cc29f43ef8fba199a1bdc3ef00c6123c49787cb14ea28b437d87970da6122c46d83c509e60cfc244848114e6040c0858931128205640a884530cde221c47882a5074e0254220836705260dec3d88b8b0b32165c4024941925e242c53a8941096e28b449887cb02160fbc03186fb14e608a442489628a1b122c569850d0b1e097416549638f2e1f2c2478445136619a44b18cb9164205e246dc90b123a25f43dfc6330e7a236a37dc3ef14ea29cc49780630206055432181d703aa22645ca8229110e1bec31d4753888e1d9a37dc0310ea6033437d43ef80c605544978063091e25bc031845500c624bc53a8a73045228b448587cb091e040c46f8931088a26cc4de8cb90002251c29c87bf02ee05e424f8293198a092c279811907de190c5c681d7137e1aa24bec9c5119e25f24e2c46713aa163c52449bf8b322f624decbfb059a221c31d497595ea1cda4b8c58f0a9525be4d986691ab226a42f885ef0b45001e0038a889037287440d494383ba1ab249fc4f9177124be0208062844718d4114822292531b4c01a870a922b1acc05a43f994f20ad41fc44138da600d438743df87be104a472cba10b71236e39b8af512d91b065ef88508d7f1afc3608a8891a316fc2e385e28c2308a40a38d8888eb29e423a8610917b0b94310489d9b3622566d8860491230d241a58d7490af032c6e9406380c627a43348b2a909300f41d2875880c7040c02a89e914e6018c448884913d2215c4488643131e19ac580863a909327a4114821d049629d4321899910922a4c2de845912162272448c66f1655215e485891d1205018e031866913d22caa068c6350cb5018e0818a7300c627a402a8a79007a08a41d2875510920b3c59583a5045200f43378901043a075406680d116ae2f641a483a080c729cc4f4805500c629cc42b81d714f2040c628485794e6040c11489e9165619bc10d406386ba247448187cd04522cac53a8a79007a27d45cb8a2d00c5212659588950671210e53a8cb10dca26f2081c45102051bee0618755096e1bea40dc93f1765203e2288102901b24746364805812a038a3f3cded1c011f6e022859a8f2b026455042ef8bde12920cec9330965048e5258928822b03a407680eb0229042e485878515e61e52081c52f00aa247448187cd14e608a44858a79007a2e5c3aa812301de03b4075810305de14bc02a891d1206242c53a8a7313d20d7411487cd14f200f43ac84b7172e28b40318b2a8207)) (q (ReplayFast.packedGroup 6 0xcd4198834700aa018c2428495069229cc53c803d14ea1b4c5108bbd12b2256c07d83a5045204543aa4349868e0cd402a82ef14ea247451285f1181d0d1e24680408317062c171433194ea0cc42468040866b010419a89a314e50cd653a8041091a0cc6578886900a90c56502899c85eb28144ce428180360a020a8c2c702a10a0600c801d1539094e6d8862a848f29d43d58246849f1a4c6bd42478dca20e2115c17f17423182103cc210e9507a64ae874a83c30aec14441db83ae0862098cd8f0d26342a087c845108d042615a8cee818b16542bd87ff106102861d189a4810305c42bc4041808221a2033c24b0431016e65d8bde809f1f740874041809e04240208a7908f6019c539404180b60284084880f13d2013c0208a73018a0204239847d045227a452289a100d619bc48086f10846087453a824b0262059c3df897311ea2a544c7822a8013247c52587a7001105ae15d866a821301045788a748143018c60d405b8082016c6708cb715f1013e539804e8103016c062847d0cd22682035c9a7134219b4188404f8082013c062847b14f2242c268404f80822bc453a404180aa114402a848f00b6377c2458d8f009e0554222804114e608a40f08643021200f464183a510922e5c050806b0102076a084cce119f239a46798c1b0aea143c65b8a7519621a4c6bc8c65065e31dc63f8be9100618843018cbb17be21446c18d971a4e372c6e98de7198e0ca46608cd314fe002c4098d430822209c3648d9b1b6218ac3098deb109e395c44983fb11021b945398eb31216216c256899312b2280c6ab810917f2107458382fb178e05ac73887e91d021fb45a487ef0c2e39fc7368e5d082e2ac429241e18d26363c632832f18ee31fc40186210c06331c1948cc119a629fc005881319e6350c208882714e608a40aa8eb31c12317c60d8bf915c2338472b8575160e0bec1258cf90a1e32dc3f58e69155221445bb8d9b1b6218ac0b58d851b2e349c3098deb109e224c42c8c1f11022f1c7388e811692185c73f8e6d1cba2ffc0f487ed0fd235e401e817916422ec46e58bd6810302040f0416b998e210a084cdfd1862334438f87ec809f015402d87970dda19a422a8457088a01045398cb7141e216c08486ed12b2256c67e83a50452013c4788c7106a9042602a805b0cd21bb45398041088a32dc42d895912b6264c50784570f2e123c114890b178224143bb89190211013e11482cd0b5622dc188811d14ea013c2de87150e0d04265018c7b0dda1e5c53a87790efa150c32786f9007e05dc0bc811d16421b345358ac082070fcc1a340c5818a33d40ce8067121628ac02a40c58206018c0ce8a7500aa019c4f48575018a29e401e8109040e067402a806300ce031453c803d0452134426387cd17ba05ac3aa4207845229e401e821f026213443e68475022a1d520b5c0eb096504ee4c1858f1285042653c891d0cd21e5c44d8a2b06ba26243e685ef0be21d445f18717006a0b2c3ee85c70dd5031648e816e80cf018c2ba81030462081c11480c5040e08a4031819d00aa040c0b58493090604ec2418493045208c453a8ad705820bd415d898f071a18ec510821f045229d411c8067021202141f085ba827704ec335822906960e2c5f3864312de130c0188043172e12ca09dc13b0456087a0b5c19d1216081c1148a7500aa040c127816b06960d245f384090c8505ae031819d14ea040c02a82071216091c127873d045205ac53a819d00aa1efc36c40c594f234fc15b82b1007a0e940868b570c6a11d43a8821f047204c4042810906620cd4062807d059108ae11884a9074608e4042413b8cd6120c249823103ae18d45f388b704560c54042813b189d05ae53a8a210aea092c10c849f0db6075c5f382810eea1034201811d02d61134383424f9526093a123ca93121629d44f4838d072a288412782530c6629d439e82290aea092c10c849f0db619bc0338707023a091c20186ad085a0a3e2cc84490a8d094e0c2891d121608a44cc87bf0c86240436a86d7182a0a9c3e080670af9093e53a8a210a9508ae114821d12de02bc5374207833a29d44f480550cd21e5c44d824f033a0154031822b040d093e53c8d3f007a0e941558751131211645f181ef059600d407888d08457120c567849314ea226c3cb8669046227a418c83171216074408480e309e6023c510854b0006163c6a54207833a015453a889b0f2e1b4c33489e9123a271451289a105de16fc39f85c712e617c44db8305149628e437587790fba136c41b41d18bda0eba0d1c08f01c50676246805a82b318d43084151858a25ba05dc4691765018616286351891016e0208a7300c2016c11481550845018602d810300c229d40a880bb14e5054653a8a210916123c4a0406180b6040c031846d14ea2884244848100c2055439e8455117229cc1148115043618ec36d80310b56172c0d140c194ea1cf436a86190e0d02ee3ea8ae104962662030c06100b61154081806314e622e4114848b09e611b453a8a2109121204485848f02de1b6405d83d30062054408a85ca817708a4279815508da29d405d863b051a1eb42ae8571059502ee24584f3091e05c4001858f1082143441983d3052601d410d84c70965018602d815500c6040c03082c5058e25bc5394061891212040aa846d117229cc5ca823112de) (ReplayFast.packedGroup 6 0x2c0c037824b0f3a0862037ca73150a0a4c49285970a0202641b088c50962201c539806f14e6080c031406f84520b0a013cac9073e1bf44808a72802b0e7c03781e7073e01bc013801512b2256c581812d13c224945fb8a73187219bc4d087fb0ffe241443f8b0a83cf27844ce866f187229ca096c2bb0582294415d8a5317ce186a03dc9bb0cae2682013c06f072a026449a8027002a0e7c23f8807002e1b6c03d8501123a2dba03dc39f00de0e5404c89350b320e6c18789e1105e063c53a86df168a29ea037c669002a0e541cd87030a0201bc15d8bed0522294c0f382d1025a27a41858a8d1342267423e89bb12b22f0408c82330f3a01ec0e88a7a80f71ad403d86e114e908ce1c1824083cf294c15f86690e061fd2037c669186a23a44f0895912b626845e0806f10ea247448285070b32165c6888aa7126901be23e89e10a02314c1498b1d050e2a1412080990f6e14043ae80e101ba01bc2cc8a7b059220cc434837d0ae61fe4380407b8eee08cc5f38b6a802b0e6c16787630cd2140419887630736140404b8395052200543af8360802b0e6c1ca86690e060a4400a85ed124a217453d4015812e0db42808015060e090200acbed002a004c2ac841b0106027403d81e716c90cc647489e112b2256c1888331178215ec2ca87ff10662ab41498c528ec70e7c00a800d08fd1d7e3af81d114f51d7e24e8a728ebb026462247058aea1562285c2750a1510862128ab708411bb629888da820304046a780ff0b350f8629882bf07c1074642f81d08c4b11240fe8b8a8c0317b449282e08b3f167c4d044d7807a29e2135c28d04d512c60788600842b11bc69140a9929e02a207ac28518a902ee4d985ac815b324c38e82f2815302a420d403b815a12345e085f1099a17bc53d84b1007614e44da829314ea1094313843116a102b62f88bc10bde02b453d87c5099a14e414986f7178902b62f884cd0bde225c5aa403b8be213343a786ed024a04ac246814b0be213345e085ef112e29cc3ae8bbd017629ec29c87c50526109426b8bc10f8a052c00085f1099a17bc44b8a7302c611bc15284470fc234c407a8a75168602b410a803a89af29e44d987051216135c498846d0bee189201dc03b05911d7650f8a748e9f17bc2f8889716a9135e26b8bc08e9703bc1df80e08aab11241ee85548ab3156416444b3859209cc259460d8fe618323a3ca73007203ac3aa40b5816a214227bc311137613da39bc3d3123a0d9a2dcc4b70b711036164859b0819136648e84d88e5f37fc5ff470597821f0c3828965052610c42b5471f854a012c1714717825e09340fb46f98b3220ba37bc469054e13343dd40f9829603e2043c08713c5167650f88971429068e07481a2842b29cc07488690bde2f045af88970f8a020c3f040ad94e61b8408e80ad089216745af84b7042907265b982c8838b07240e246f18c96252a36bca75145a31a444b459f965a267a06bc46d01ad0cde2cf8853066d01be04e806f06cd1b2e65d8cd514fd0c36114830c8d0f24743f2882e8cff0a9c58188ec81f311b407c436d8a020db2335c355094105f623e89bb02f9198e1e0865d852201d203bc84900ee018a2fbc11d046600fc3438176816b200c4058c7f192632f42fb80b514e918ee4348a0c83eb12dc2dd41f183e207d42dd400791b2354c47080068c73187c4fb43eb86f60faa2dbc0e90b6d188e5fc8b0716f518663a38744826335e409845ff94f621ac46f45f5865a1d3a1d4c3a914e5172e04d85ff01b916a60bf8b8f130114f643a85a8898b1b6c3708642892314742948a8688ff0904528821887e711bc59b43e188da2cda13fc4c5055a29d415f8a791216124438688fb0a7a0f8423f83f30f8210ec13f83b70da6014c1e989ed013618fc3cb88c90e5a0a842cf451b944202ea248c4c510d6219c32e8a750ef60fa41f9c3cf0bda014c5e089ed05a2146a1f0c4c5057e0ab453c8a7514e62d2c43486e10bda11fc1e9805307c2131424883f3098a0ab453c82bf10d220321f9c3f30be90f865a2850307c22c9c2b6812b0b9517d627982911b420af22e5c2bd089220122cfc9eb10aa0cda28dc095057913162628a750a3621a4229451b898a29d42488a730b3e29d428d8bd08b3f014c12283cf10d2047c28183e1173a037c07584490ab3166c2aac2850849146e53984c514ea1b845a285ed0a060f842b683cf0892146a2a0ca1d112e2832286c85f1019104e311841281a3091406844f18aaa29e2262c9570a59130e2f68bd083c30cf40f044b190d2206a24dc537109509461288436891f052c45981a6890b1e34325447f855a2f6c48144759442152a22ec6231251116631e865888af1b8425544538dc20d2e510834a886704bc5e1416182c214c4230411f8dc2309a08bc117023e10ca222c92505c1059e2f78166887b39a42878ac2887727f453c441d88761d3a1dbc053049a0eda206c125178510263978b150e61041e083807087ff13c45c843f389e619fa1f7c0e915450f86092842f15190ede1e78d1087630f041d0437b996232ec48a8a7486ef25545ae434b941e2cbc506434981d230b21a3c6311b010cd60a182c88663256421e42f58d922272020c9e9066a0d1c020847d0cd2268208ac2450539018e01e83a50ea901064f4833506620d1c020887110de18c417a40418082))))) (q (q (q (ReplayFast.packedGroup 6 0x13f6539892110ea256c4ac8b0309fa0c445858c57120a00fc1d48229172d13f6373893b14f510de27e8436903709041f7481984ea1f2c1fc46198bda186226fc33f09bd1c4e36987790e25196632c882e8bc716fc39f88cf0bc51fa618884aa84d309a4693463d92b2267a30ec2a70c3a18f2173cd2705ce2d043f4480f874a12a2406c5bd0af91f661458c5488e30afc15a8a7908ce11c44f2858f0fb1201e19488031015201615a852b08c1146e434851a88af115c5978b448fff049c217841e8c37294430d82a48d731ae457f8c108ff7256c4ac8d0e81c30f1407047f9878a16da3abc1890ead1fd66f988d91be91fce431811e8fdb103c15247eb84e60b222beca7b0afa067223fc45908fd15f613a857c8fc329ec65b87728fbb28d450b47db94f200f423783a5056a035206dc0db00aa29ea3e2c1550aa11f0e63b871d0e991eee3658d428f6b32c436543198b320c6441747ad885a10bc22483c505c62e643ed448584061e6c24247ab93d613ec091479f847231aa0bcc92516e100a6014805102f11e2e66c878a8f3b206418d47918d6a10923c4c66912790bee5fc8a73160e0bea142c285085a10823a2c81d10462d046cd4621900618822b0c83b14f10a8e41f883d054615843a2477f80a60f2406e477587ca0fb40bd405b99e6016c42840b98172036c1b5474d98fe324a2afc55f08711d263cb874889f71e6c4f5437594f6155c487874c85fb1d5406a84fa837322d40ba81b919390bae17e82ea846b08d41218a8681430e9c050436d86ea0db23b4c3c5190916a63aa8b970b5116e63bf85b916bd1c8635587210d591d8e5e0835e8ebf29ec42f85568ebb27844d0474f93c22caa39accd319d1027e6c786931ac501ce039809f06cd1c7e4f08c1c8e271e343bb467184ea01021abc9b3135106b63bc8356834f01240d681a68cb306cc41b45df94ea1b842ef4651943228cc50744398cd2276c4ce427d84da09f221ac05508490d5e3c8835687bb0f7421a84391715191e16488b3006e2f3a31ec65119d9187e37288388b5714045b74567890210a421045458ada0b22223c2a5088e1506137828889bf13cc26f4405934a1012185c95106150ffe2e388cf118d04e631a84de826f04e409b86f307fd13ee5cb871311cd016e0e78a751962016a234c22d0a8911660a98c38841f2514107440d923a100e42f816e87a3092c3cb821c877f07543b6420593c208121c1c86f0a8100be163802e841f287c15b42058b4633320c5c2c7058a081444c403b807629ea05ec6590c3a1c5438540b38dba17e439a40b1891a2aec107403b90d229d4058818b0a2e11b41c18a730bda184412285f10bde123455d87690ed60c442b38c230ada07540eb84c700761124059871f14f2000405e8cfc870717b40588a73078a09142468abb0b6e29d42b3820f8ada10342248045808a0b8a102c12b0eb1062e53d88690a6229cc2f6820f040a02c42468abb031629ec434852d016215b4281811f14e9062e22482e3008a0b245cc83d318da29e401e8755121e240a0b0c2c7163103e615a8160816711bc227850680771da43b0876b0bde17c401d889714ea287c2ce8c130c3e02ca01dc5f1099a1d3c01d40b38e2a177a058c4690a5a02c40e788a914e502c623480b303ae07540588a4d0ed21d942968a750c6e25cc236818b0fca27641c1844f01f229e21c1c4690a5a145a0c5c2bd0c8d03e6233891d106d02ce234852d0c2229ca058ca7b0bde17c45398a750162058c53c855f14e6230422c8bc081630554234852d08da17b4539861103aa29d4114824514f61da43b58159088e00045e0863d09f6062c05880b312a604fc338838301f20a0408e84b902f6100c35a81af03560efc1e88b22831718f42308953027e19c402080f9023a09b40bd84490315116611487690ed6316c22c811d08da16aa3acc76d054911a653a85ef0be211a422b8a7a835306a408d81808d7b1af41ac420794f2242c103432585260c923a6c78f096e1d623a5c4f517d91cde5f386428e03253c4ec899c8dfb29046148b1314150c5e18c83168de31b6c11486f0862f0c5c06e46f18ed20882178c3d305e11b5628087888c33249442e45cb823606a40bd457b85221fd2283c14b15dd069614881a485d330dc13a82e8894b16642cb824101b90ece1d98c8906520cbc6328abd1915128623e89c8875f1bc453d43838daa1d32030c2c700c10bbe43282ee816b2de405a4381925229d21bfcadf11210dde42f83ae860321d418043458a5e344a151c2a30c310cc642f84a480c7018c5394117801e045a187c96314f50c2e4308d0885a3218c68642c1970229ea15bca1116522832119c34503ae022a101c9750e6907f612585ca83ef21bc1bb41e78046007c0e041a58a020d8a0d0c5010ad9042e14987dd094100561cf8015058e0b14528810b058608a4539410b802a055203ec10b14f501be16a8573059624cc0ff405794e603a403e8b5e804f0a1c0938448802b29cc03782410eba0e5404c8beb126a005453c8027129e2b2415582b7073e0e6c48083490e96166c02b8797002a29e4564839f0482086202bc057034a068426a405793c216642cd80990a021a9c4368641171a015c0fb8293050e0e04417898708921cdc0fe8a7b06fa0dfa037c01514f2009c4ad895915920aac1ca839f0736) (q (ReplayFast.packedGroup 6 0x22c19f8001078a242c0ff8557027229e4296890b078a1f044348a7509e60cfc50088ab14b2174414987d302161b7c04d8a790faa27843cb8a5b08ce0b2c3b780030b1e02da09cc139021612f209cca7514e614b4263893314f229ec485886903fe362c25b815b0faa1b843cb896d08ce13fc21d88fd14e608a406b865b0186226415280cd116d02de0e1859b171a1aa2012c025067e13cc000852d058e04e2017c5730591009619f84f3000214b409c84df02ca29d40ea81d70116096c53c88b1078a00bc43e83a9004a0ea44f080010412156c334815d0b3229cc5ec80b705c505763cb86a709b20574169859b171a0a4c1438535059211b42b9415d82ba1ec42178d6a82bb098c353402594f61f045398a13116e12dc0128ae104520334061408b84b605a453c814102ba13dc2968517058e13cc19f8001027214b428b846d091a2aec279856d067e131c0c58a730116111a0dec3c5037903ce32980f2880f00fc06b416583ae059212dc2b50a5a33bc53941f79b0a18520b4c16904b609d44f289550fbe290c31f897b080e07dc53d440794f229d436c8407148629d436c825b028205742ce4407880e24cc50a440788f6101a0b4c14102ba05a437b41b7836e10722b3c46f1009149e279865c87230e4456d425384a60c7431544fd8c061f0c63243db874a208a1e6cc770e910ef644a8605063b2d046cb431387921272176c09300a611242a742c3812e0b0c2968a7b10d2114c53a42c3812e29d416186db039e115c53d42c382aa0b0c1148a72850b0f6c555421594f20c74339409d94f20c7413982ec812f0a442458215013a166c04b831307c20a12189c3cf008e02643ce428585220274280848b050a1ffc1898a73192220d2189ca7b10d2317a04bc291091615ec10a809d0b360afc1568a79057a025c1de831318be29ea1dec3cf048200aa1b8c047063502fe5cc8a72813b0f8453d848b013a217c539881b14ea317c27e8a79055a11ac2fe885f18be29e41568c57124212b469280d91206230c3d1827518cd027604e881b14e502761de8083013a0dc4245850114f621a462f8a790522121c2b38a730d3a149c05f43bd94f602442458291090e159c0d283bd079a29cc5118a7310d2317c53c8b43007a2e5a293c22d144608d41e685268bfb08cc2fe81650e6714b4230469d921e0e9438644098e661a742044647862223a2022c0eb0089180e3238c930c062afc31041079166041c16448498ae612ca421cb9f11c908ae23d822a907709d43a848238072239a40ec1b11925204648d89091209203e0d88ca2842b122c21040ab842a02ac5d7480b938628ba401c0530d4d1f8e27982911b41043e08780348f8b1f2c48587708f77247443b88f88ecf24744e2448f891a123a3abc86902dd1d2641e8c7f0c061f0c63288bc85e7204417947458d660ca44098735109116e62dc8a7482af20f40ab46059b661812309cdb30c2518ae6d9862a8dd336c430946e396ee3672364c6c90e890ece1d98cc080170ecc005432986523302359c32900151a8e56a86b28cab2b5465e464790061a8a30ec803101502f637480bc8c371b8c30e4447828e191a0c5c14b031504de5f3861a826704cc09b42af855e111a0a8cad902a1183e4a887e28bc711b462c454190d2345229dc2ab101d0aa61548540870728a44e0414582ba0e0a089c14502250fae2e385e2863327a418c415b86821d9a08bc15b022d0dee0b98756821314ac08442fb878a35c2179c8130f750b9611487c4815b0b940568d7b0a660bca172c3eb05f60b9429880ad1af600ec5a58a7a85f702b46bd82f310860fac298880310160ca4679860f06a2350c40583290e3a32c465f86cb19260bec32a831110fe179c49288f885f72fa440e42e585e6200c4058c7707661d2463b83b305e614ec5fc82e510161f0c41182fb107624ac29d8bf905ca202c3e1837a8e9333cc30783511a861f0c6608cb10d950fae42182f307d62cf436c877b028e08a44ad8959180a1d221f5cc7707660bcc425853b17f20b9440587c3104633043da841105f60faa425c2f3100e1f0c401880a900f201c679882319820d446a18cb10d9521266a1835090870bcc6588849015a35ec421884b0ca627845d3484b902233cc4038cbf10260d446a1873504822b82424c6d9015a35ec17988430a5a12ac53d47bb8f760d42421c6571376267a179c84310060bca423c9450c91210e4218cf318ca0cbc194882319820d446a18cb10d95210e0568d7b10862fe45838c65065e0ca417282f310462fa456a837b107624aa421c61914f502b6421862d015a31941978329196232fc365880305e52116334874e908702b4632832f0652002c4098cb1197d02b605683291006202a056c00b196232fc40985090c5a1b2c6798a75015a33cc53a853b17f102b6172880b015a14ec5f4881c907b0b94405483b998232f434b4837825e169a39accc70dca1cd2339c2730ce5208e0058cc1102506a623d81a8903b2fe458381568c1f002c30788128c3b0c4430e460f996232fa09ec94f027906d630781b5036e35523acc08b0591044e0958112826304c453c451b8b961122203c431080d07b653d8a751442146c0f68b0c8a3729d42f8851a8a9323f43ac437d94f60b5400d82cb06fa1522306c60d16e9136e26d8569106d1b9e17e811b1169) (ReplayFast.packedGroup 6 0xcc2968516830f29e44dd8186856326ec55c8582853b052c09781d315a2152431b833a84d335e453c8d8f0d260bd2119c50309e62d12116c2c9050e1e420c3ca791216160a0b8cd7b1555038607086d30ef6160c0b881870b7e1cfc1c083050d1a142a04fcd83013d066e6ef819a820f0cac08341af87a60f04170419b912637ac0c9c6e9063a184a08ac5b30fea04520c8ca09072d057e5f885ca828719a428941158d7e1b12073c2b100b103863bd817303121172068c5e108f629cc1d287f905ee0b242e58abb0292066c14e40b39b1e221c1ab4059807a11ec1378d04806700cc3348700806700cc3918058806700cc4a78438806729ec43480b3098601640598a7b034229cc32f8099006626ec457863d12b6126467e8abb037900ce5398059016629ec0c88a7900660bec04c81a1037a2aec0cd804b0bc20342019ca7b006502ce0708a7b0c02186427d80b281c329ec02c81470a0204bc4bb81a110d202641268a730d3a29e407380e10f5a06f428d84d5028611e424a862481cf08a40a38b4b0eae1dac1e9854b1a0502f633483e880b301644a780c880b329ec02c84c300b2180427d86190167051c5398a210dc229e41d2803d01662e5c11440b394f211ec539803d074a0f1421985e304e60d0404a875101ce1eda02cca7b028e288402c8a7914e6064437080bd078a16dc12280450f5a045432f89bb115e12644ad8abb09aa1514320850315022d6c47685810eca02ca08aca73017a0f142db805914f208a451086e1121621a4540856d0b1222cc2e58abb02fe11f40208275197102f602c8a79169617c42f7864680b329cc05e83c5048a17843d6805902be04540cd819309a9016653980bd078a16dc37081af0ef603244ad89591782016208bcd851b2e09a2068ca210cbe09143d68045078a16dc3708869150215b42b582c90526049455d897713d2327c24a882f12b6256449185b905ba1f740688117045a0a9404a84a2835f29cc1d286e114f60434114803d08f6288431d817f0e36346c1198d6f035e13b4248861089f7251447442f794e603ac0f7423388660a1c216856a817b29ec019c14710d2241c3708a21150229cc1228045032215b434e877b0cbe1074019895b12b22f0447d82e10e261ddc48683d3124613ec2db82c915761264625870b0b7a1a2c49340338cbe1dec3708a2110d22a042b68a73048a01140c584ab0bd2327c28282f715761c4c02582c9046602f45598bc1023a000401982a4835308a401e81a88d3b29cc3f88229007a11ec08d85a91686340a2e0c0f10b811a1e1278c0c8ce729cc01e83a502360bf20c8c597032119865398a79074a00f400a86e68cbb29cc1d2803d08f616a20d6c6e1035918ee2f087ec8bc71784207847b02920a9421981190c9106460c8887d10fe18c4352899d0b2a0c422dcc65f1782126420e8713137233da2a5c5cb08fa126455d4391889a30da1bdccdd06f6336a011c02300420e420ccc17102e6300a0cbc1870312300a00cc01900360e420c8c19714e606640c883c514f60914022865f0b321b840d18a21150215b41648abb0d4a107424c8b091372256c4ac865d17821f7463d871319ed06462cc8a730332152c0c88a7a8a9729ec53981990b320f140d186e114422a0434c854b0b11065e4a7843883231b845108a810ada0a740a489f30f5a065c0c88a5c853b0f1404a829d037a065c55d454b8b962aec4f481c2886722cc53983a5007a11ec5d085cb0a3616e217bc56d05ed06660a38b7d0866152c2f181990bde191a2f1c65f083a1b8447c86611052248c4d089b90e26193a2a5c6990e0229ec53984330dc2288431d84ad150225642b68d61178229e4114803d08f631e42d4443394e610cc32f87010cb910ce53d86990dc229cc510854b08662d2c3ab895b03da0f4c0c585e30b6e140c2e585888a971a645398a790e0211ec2cc84f30ada146c2a5465d8dc2197c2cc84f30ada0bdc64f895b12b22f0435088d288671d5c6b08825097910c6405843108650e0e5078503019d0d5e44a824f0779083e370820e86071f1453c419f8366067a0fec4ef03fa0c0a17bcabb0892152a103c9110705063653d865d14f226cc103818d0f96242c3b88821103e0d5c4a4894717820bda1abca790d320d5a32ec65d0c2a19ca32ec65d0ce611bc28346738d321d3a32eca730cba058c15981588cbb23a44a4894717820b8441486991655194e2de870e8c7f0a745ab4637811222ca30ac48d0acd183e485875e8c0b1de43c6873b0f5117f62f787ba8ba32f0442e45b98b720b222cec5bd10ca16ea2bdcbc10661159e0a58566882705cc0c484128aaf123423588048a97091417142f785ee28920fdc1fb04c105f613a817f02fa32e2173c2e71ba514d663f881c89df293431b44df839e22a21edca7905560c8c1ed4475857e14ac4ab415b94f6218c0ad4301943e0c02128c4ef079609421decd830779111e430860e8877140441b43bd8dc60ef2142cca3050910764e889af13410b1e4ec8bf2857b095c42b4263889e118212dc1d703aa0af2093c42f024e13d420f40e5811a03a407241c388fa26820c5c869142905a642f854a82cb2d0c17e415d89de139c543415b88ea29ea09cc9d90d0d042e39a8cb30d9502de2cc88028117091463e402584b629e40128a7b0f8221a453984c71266))) (q (ReplayFast.packedGroup 6 0x25443de83ff111a223c10282ca80af00ec0198a4d14f61b4c1af801f10be11b423a8139123a1f942cc83ff0a56141c1ca812908e100ee00f805708da052c2e58a7b006600ec2468af10cea10b42248059095d00ee036803314f6007c1ae803a8097012c2c2406d94f600cc0b38af1003e123423a856714f201242f881ee80af007c0198a7b00ae0d7401d405986b61e5202bc01f08da29ec246803315e2049c2b388ef14f226ec07040538f36048a024c14b0662155c53c401f94f6007c3008053009229ec019801f03a229e423d82290cc1014e261801e809329ec019801f03a229e41d289210bda1b4c26187990b9e051c114847b007a018c2d484b1000a163401a8a4517dd007e02485b7079e007a025c0e910be10345158a79121e11ec01e8b5f00da2a8418482ea803f01240198a7b10be014c0198a7b009203a4169801f011a153c550859900960e541c3805716be12dc03c8a210a021c5c578808f00b203942338331000203045e0401f806629ec02480e9003e1b4c57880bf02720b1c1ea8599019e0b8c07a8a79049613bc2e940bf817e29ec0198af10462012407480d100920e0c2db40d194f2039c1d2847b00c6103c02b8b5f045e0a9403681190256044c55083bb0796101459184b912ed014e2068a2b14f2243c01e8b97045101260198a7b15e200cc53d804900a60edc09c859905f60d742fe85f10abd014e02480d100a6041c0a483d301fa0374122414994f60b845fa843881fb00cc024809b01f9041e02480d1020e29e41ed847b0556085416481a8820f00cc5268a7b02ce1b4c18586310b3e26dc4d68107122e247c47a89eb048a1c4c3bf85e50c962a2404d87a1146e259c4b5899c820f29ec0198167061618c42cf89ad136e293442f8a250be20d1c4eb824514f6242c1e480530da600cc3bf80df013603c45f7873b066e0b5c4f540d18066293453d885f123a1f9416383d507fe033c53c847b007a235406880f5806629ec0678a79007a039c20783a511ce0e7c0ac40d1945603ec487883b088d033e185857a80930124126812f09ea033c24b87d90e9603d42ac82ed0292069a067c03300922474083404981a229e43698a7b006614341188233092e070c067823d02ba006c00e8037094e0cb402482f90675057618c8232819f125c0e183c900a608c43bf80df013603ac07680ef019e140c273815d17de3134239874305b20cd2119c03314f6034453c8167066217c40f7c033123a1b4c44d879713c227142e3873f0dd60a5c10140d1806629ec0b3839703de29ec36982330ada03421cbc35d0be2303a111c47b109107be019891d14f6217c32f841d099229e40f784c914f20914073840f044507be4838a2b121e24343d5803d0da6197c20e877b0eba278411481ef0d0a1a3c00489f501e218142f2870e8447051c2978222870729ec019891d078a100a093c35d066214bc53c8611081e039c31a4107849a068402282c9024e2aec149835b13d21be46b8404985920124083435f8dc214f219dc15d155d0c6624b87b9079e16dc2cd41d387f60c62072c24d03a6012c072432b83621d320cccde7033226c207cc1b101f10c76442831c849f363c413824f0d910c664408c1f053a25840818e8106310c7614e8e8107be0c663fb820e860b182c6ff8524860737f420b4301978e220a17bcded1c050bd66f5884e85bb37ac70142c58d662052005c00b10290afe0058812853b3acc44442519d662022107ceb31001055e1f78156801b00342f94207801a1d4a0d4c147035108163bd84128403167453d41fd8db20c020e1c52104a104d623681c2826704d409941b788e606da0fdc1ed0d4505160a783be828305040a241ed8c0619520dec12f049a0bec3d688c3117e063618c84d482c30f9c2998c6482af0d2407283d30df103fe07f81fa825329340fe405994f204a402c82a481f3055c64940cf87ba125c2aa8125151902fe05f8844813f29e46bc809e817f02fc06780330a56083a067c033041e145c05f8033057e033c0c687e5123a276441740cf817e0b1407c8161091a04bc27a8675019e081453d81bd040226cc07c86d30ef6189c0f6858119021b72102c3e3053906f60de80be840302fc0de8a7883db189c51684f50dae10c20dec0330c2a083a07cc03314f603e40b1ca450fe503e605f8a7b1032185453c89b314f228b4369803310be242c0b382070662183c18189310be220fc2fc84850c5e058a05fc0bf01f226cc334875c81f302fc3c4803313e206f40f681bd049a03e4029812f091a00cc3708a1f10ea0e0c247808d079e03720dec1bd017d03e601980bf040217c42f780f904090a5e34f84d8840300cc1af41ed8a5a137a0dec9b30da6081c0198a7b0bfe28b43e5885f0806235c3c28d59122e247c44f88a1114617c429c84090b4618c431c89eb13520a5c4b2416390e6265c15340bf908a00cc10780be81f3199c34c869b09b102fe2968a7902c611bc28382b30a5a0562047c9e11491018623985f4806729ec370803310d2018422b8b450a06023c5398b7d048a02c42db83d30aca0b842f887e8811f00cc2468abb0ada21a405f8a79121629cc2ad81bd048a023c05840bf88d603e2030c06114e600cc296861080c329cc01988690402075410481d709960b74030844f0c0229e45a58c6d03da0f4c05f80b085bb) (q (ReplayFast.packedGroup 6 0x6f206ec961060203720c2cddf0e5e1fbc37281a8811b07540eb82ae810302040c2808c821f363c08740dd8386073406e40819b9629ec6008081011b363c046404f809e0ce2047c961151639fc442808f041d08565fe8a050191083e0e581bf0205081e01a82cb0c661ce2102c34304d507be53c83f50ce504fe2498243027d07b630e832b009107a61e6883d0a69074e7418552811f3a0c04741d19d06185a0e6ce81011d072e7448b8883873a2414e41bf9d121ff20dec62b05e906ce29b82f4836318ac42641af83da1a5a0d5cca50d2d06a637780b082fb16ec0be41338a4604ca0aec52d02b9019e3cb8066807700ec53a400f901e1e2a006c00f0019004e0098206834f072c69b404b9372012a073c0e714f10686208824e8337350c179824e82670924099400993be00220c9c2251a89063641586a683171f8c01682ae8067288436c803282fb0ba43c74163852234bc22183710591032e6e980b5019505864388d2482bf0a441e086d482bb0ab41f94159856229e20abc46d07fa05da0a5c0990b55010e5f3804280cb045434487930d5d017e032805e827b11b459b40bb928a02ea091c61d0c060ca40f686971a860ef444a81230169036609e8a430e06253c33284cd01b105260f68cce828f39a42878881018104be2e3873f17dd04ae161870280bf017c0bf40199bce00644d841299b960c12093c24b016d049633489ad13a62682072caa501c9008e01183728247008c0cb89aa822f363c6a187d106ae225412b837b16b1043e08b8dd281ff129435340f793c2195c35c40e599a20702060ce570a1e049a058cd8f0d0e0fc2048c95f03d10236600872f154a2c443f7408b8b1e03da024c61d09f9011643e832680672914058401f8182007c4a78a7b0db212aa00fc0490452030453d88690db2048c0a580330092007c1148147034208fc022850104420b242cd81a913e629e452882f10ead012606086d90092253c2558a7a809300cc21d8033003e08fc1148147044203940458033003e08fc1148147044207340e58c39009202440468355071200c45cb40e594f200f456483a5035211ec17e40b190c6283a048c1ab01fd0236280812f12ee0244294851d06f20d941b38293051a0f4c1dc8393026e26940c688ba809329ec51080330a02007c11f8229028e0884376804914f600cc280801f028e30e437686d91afa21c443789c7011901264ac81a113c222cc05880490f9102c6140817f0b3600c44f98a50811b27840af85888117007c019823f0452051c110808b0066030436c8a7b1442218c15b8a0f037a22ac46189e10bb20804188408b94f200f456483a5035211ec17e40498cf219dc6348644806700cc4a7814914f500ce01980c114f62bc436c80490b4e0494255895912b615b4045851516061fa40d780b1059a169c092856d01160a442b5812b06aa01d435a8589011a0f6a058c92505c101260608a7b0db2140c5a240338066150453d40339b1e030436c86e5198e007c6798e690066319419782c514f6288457880491cae143c0ab8a791af21a4c2848827095621a4485895912b605645408d5706522fe439a8b07048a350c3e880b114421b64540856d028e08a4140810f01ca16244598041023605f2058ce090eae0f4c5f485b703da02c4360812882af051c1148033018229ec51086d910d22a042b6865d02461a72024c0c1183629ea019c0c10db208a40198a7b1442048c4348b450a060914022814b0ada0b2416a81a90091052e2db80e907a62d0c3aa875709ad00ce019814b02ae14cc53c41578066052c11483a5007a11ec0d4853305f9052e29885168067030400f8033129e290c06c887f10fa2f9422d8b3c81f304345ab4033818229ec578814b08b63a247348d8f0db21b9466381b1003e33cc287815714f235e43498033073e052a019ce09024618746508bf9058a395c583850917d2209c07c81610652329439a86c11a86221c019415998ca180a0abc0c114f6288436c8229007a06a40ab839f0295055e0918869150209142b68045059216dc5a18b968297007c59e4123895621a4091408d92b2256c04683108293288436c8a43031504fe1e38529086d04e62f583108117112404541299d1200ca093ce5d1d0210f41288617041e040a091c95912b60962089ce890639043e1e285b6820f1c641eb40fd97f22c1c0fd40fb90ea036207ac875129e1bf2072ca2115760f142db86d915021512070cb0306ed027e5818b16806735e46ef809f1b0600cc129819b05ea074a06ec20f0205034627f817e819f043415740c1803e268a05fc4e308d1023e74487f6811b19142c9867e80f3261453c406d821e273a02ccc570621015e2f387ba80a70e945ab83a0809724343c1872a80932ae40c3403b8e7a345a019c6e903261a4c603401f94f600cc0b1801f007629ec2f68601009200ca01dc0530096093401d801f006629ec42f87e513b21034515815714f2243c23d8057003e29ec02980590075015e0a5803d0b9606fc1ea85b5094e1fac5b34053803e012c019803b06be11d409c859905f5012e00f8a7b0076015c02c846d0296172c019885f081a28ac53c890f007a012c02b803314f600ec42f8a2b121a293448e87e500a6276436983d50cb2043c30440598066293442f827f027e0f5409c80fb123a1f9451581b3088e) (ReplayFast.packedGroup 6 0x65a083cbc9018100ae53d8a2110d2216c4cd8907003e2784025802b02de242c49186d90fba03dc5a285110e42165418885bd04ce00d4623402b801602b4679801f18ee065453d8a2110d2216c5f4862317f20f340f4871d0356350c127804b0312372c73489451cae266c48389e11b1e2c1c6ef8e091af61f4437286d90fba03dc5a28a3f0a221c842ca83110b7a041c663875b04ae02cc55581b10032216460f8961028e020441c8cb1001d009e120809905ca3214015834908a2009a0cbc96101810376734850f01b9065653d8a2110d212b411f895910b506260198a7a80b327840bc8059133901b6036803483070904128417194f606240c18579032e372c4f387e71bbe26c40a48170831b1e043c1864e82e71cec3a08462817f0eb423b8519017d01fe03f801280b714b40eb863500b6098a02bc04107ee2d8a027c057009d04ee4f0898915fe04ea046c02d011905a62b9857504ea362a0a4c16914f501c60168294807300e4191804701d601c42a386bc821703dc32b85b30af2272c56e40199bbe372c53d89e705ba00645e540e983b60c32068c2b30409024635d86ab0d6e1a0433e870b0e7e1d042b4825e80b709bc020404d85260132005c00b14f629e402d8b4b0be217bc32340278b362b94013842080b729e40058a7b003e288443486e1121623ec3b585ef0ec217c46368923120e1e5c02d8a7b10d229e448588fb0bde17c427b405b8452055423689e10ff61f3c5da8c5d0a0a27ac04885c90f82016a048c8cb0bbe119c08e8b6302f613fc36387c106b2082c6b0407982aa007c4f0846d045213cc53d80410afa09d42df805b08ce13fc5b18b8f089a05fc1f68021050e158c5c6835880b708dc590881f01a10116416818c801729ec0228869001608546798a79003e01e453d8869001629e4485870d12060f4c1208099190a2f541a4805b0a02166c172845115ca009c21240799ab205bc62f83d3190a2c1c120809901d603a4113809100f21c0c122866f0de101e6280859b00f102466bc8c7714f621a453c8c5f17f20f34119850903d202ec72b8ddf1b9638246c78693099207dc4138be918ca39a40d78d4304d206cc42c80dd183e279c6688bcb038205cc05a819880f30a4418b842480bb278403d405b808a29ec0058241048a1b6c19040458016085453d8a79008a21a43ab8c5f07a6026412080bb09f22784114818f093e133c260866f089615cc5cd4045801614b4172400b842a377c6798dcb14f635e453c8e09003e31dc66386e50016142402d88690db20914734850f008a02ec62f8e5717d22fe402481ed0c462c1c08581491a86095c36483bd0366216406e8c1f13ce0b745528cd11bce07040e1824709923192022ca7b00b61b641228b450a0621a4510885b14f2242c00f88fb049a240c1e9804515521a0c03c8291038e2c9c245882d18c610b432086a70892017203cce571c12372c10a8ddf1af233cc00f8c770dca331c005850914f2016c0f687351a861b2453d824d17f22c1c36c8be904b6095c1de81b310b221a451086831552242c48183d3120e1a4c1228e69168a28d451f8d8f155626c46f382f7183e25840a38c010e5e37cc5528cd10fde15c40e08131048e319416f80790a22061c1be8721051e2b7202ec24b0a8e2e640238558808b29e453d890b0b1601144a681950121016e10a801f00b633cc6ef850f14f235e453d88691a2a39a405d8e571c12372c63b86e5198e002c2848c5f17f207a41e6810b1a861b245838be904b6095c1de81b310b222042648c651962068c41c81c31bce0bdc60f8961039a06fc08181cb1cfe017454541999b960ef45558dcb14f6279c16e81990af1074660f89e705ba2a946688de70382091c0e1405d98021cbc5528cd1047a1fba02dc13d14f621a468a850f1cd229e43498dcb1af2007c372852d198e317c5fc805b1b1e2aac4d88cf318ee07a41e6810b1a860ef410a8ddf1bce0bdc00585090d9206cc7048c1f0c0e2204583875707a62d2c510890b045205543ea846d08460f440ea81d7098e05640d1883902621fbc3978c0903a226cc02e41d19cae15cc5458bb103a1068e6588be90f15056636c863304b20f0c04d81e316da1b7c16684bd0b9100ee01d815880bb01740d1403b84d619e401d421594f2085453d428597da15620e8c41903a1096e0248c7716f6052209ec52d027a096c3ea4215923a242c42f89028273032409c821483a723fc1428aec83a339fc0e8860d03a6040a142c5ef0be20c42140cbf9079a31dc311814982922cc43ad40e3960e1e2a014c02901c50966319825884ff1e942e2878680b70f3402d41c7891619ea0b4c90b02d1068e53c8a7b0582242c3e581c680b7016c3ea41278346049c5cc426b95ba092c57042598e7a08a45d242538c3e070a128c2b905662944190424d90d2332a122c869069508fe58184448353279c16e8aa519a2379c0e081a8830b31dc6328184847b07041f84023821e26c401188388103372c0878de70101039665880e514e906a64d8843f153d0616600872f1be637d455287ef11c61ecc0d440e5980203940c2423387660afa0f6c1ed076507a60f483b2845f1e4c1d740819b960202112c9e705ba37cc6fa8aa51bce238c3d982851361083e5108b5b132907de4a780c8838707dc17341bd86860aa20d8c1b10da2)))) (q (q (ReplayFast.packedGroup 6 0x25fc5f74011948a04bc3b3400b8016150453d400b803e0044334800b007a08a437089e108f629ec5108869005a29ec43480110dc20554510801f0cd22784005847b007a08a43cb80191906169408e802700160044334847b0032320c08e810d14f621a43708155120e288401e8229128a32840ab8afd0a3e2e140ce86f504c61de40eb807e804f009c29f8a8100421f3463c87fb0be21d842f78bb519da1c2c153871519e2022c1c04027971e21a43708a21141a12b408f87fb12b2358428187cd172e1d1c2d482fd0b360a1c013402d91d21d74595895912b61d8c5e08c79150227d45cb87550e8e310c2cd810d0f2e00ac22485a9023615d40a9856f04de0a9435582cf14d900ae1398287086900860aa803d04522e5c3a385a90b36088c1438020804f11542124019803229ea010c05708490066008877b003e02f42f785f10622186c43e8a210dc203dc0798cf115720b2a008c01114f621a468a40118042002c00c8027075a0eac0158133005a00ac0088d3a805b062c23d808d029e04645a9819309821012015c0270f9a1342013c0190042002c00f802700561f8c016818b037a033c0a2830d0cae1a14320824b06b100ae005803d0452006401081fd017e1d1c3aa8b9701da03bc11184c10976138426382190de609242ac8b23063e06da013c0190022008400585ad128a00ac3f181bd045200f40388747172e009a015c00b004200442d68945017e29ec503895b12b221a400c809f00560024114803d08f61d1c5cb89f50eaa088c2cd80ed01de130425d84e1098e2a343798901043e156432089a1049605a44e98173040500ae00885ad128a0064010800b103608a40c78747004f13041114019803e31dc0108011004e2fe40f483cd160e363c7348cf3001638242878a7b10d22fa40158ddf1a76395c0258021003e004401580c91a76395c6ef8c77004e29ec5f4862310d2241c2878bf903d20f3458389e11b1e39a4679800b015a382438e865700f606ac3ae8d7b1a8611f41278dcb0dca03dc085849b10b2220400c803d045213cc0e7818f0482026411084cf098205b42b988471736112401c4019998e1d6c12b8aab0166006460f8961039a06fc08181cb1cfe2a2c040883919621e2a025cc6508f606bc6588d43033603f46e586e504ae02cc0d98859009e00f411484f3031e090404c84cf098215cc025404f998e038c41c810f1bce0bdc0728c1f011d012e5cd8b430e8e2e5c259403996861d52015c01f002229ec4348a2100422784005891d09a21f34114803d0e8e2e5c4fa875501e207f411184c1098e063c4808219133a092c36c813b148a0fac4b48c1513de1734188402782f204e4027805880230084005815d14f621a451080210a5a002c2358229007a055417287d515c2108c0eb84cb03aa131c131848109120044010852d0faa075c00581d5089e2b841258155098a00f400f89e10cae012c048859901a22f62008cc830b4a02ac020805b015e09d413983ed00220dd42d480510f9a2d0c5e682c909a201cc25f402180560364015800b08f600f41148027032a062453d8a2110d200e402e86d9150214cc06980208073002c0ca80270452007c679818917f200ac01c8dcb128a395c23d803d18ee07a46ef80ad1c1235ec04e8cc70e6a1b946a186c9019629ec36c8b45147e21a4510804b0cae1f74483841d0eba14444f5818d0c9e272c347870f0b821ea2065cc6517d2032a083c66f0441034e08d842f1aa205d2010c291079e034c0108b971a5e0e42069c0d3003a09cc020855881a7110c22684490592222c3aa804704ea0b6c020831a80bb0f3c24e8099103606942808bed050a0b2402e80da81972c1c5fc8c770502095c1de81b310b2074406e409d879e12741208099190a206c2808bed050a1124183809c80730624064802b801611ec01e8229004e06540c4801f02aa00ac4a78a7b144221a442d402b855a0f3c148848b14f61b645108869150200ac63181c7085a16a42268163186d00ae32b83cf05221b645408683164a071c6318641085a049c01c82c8804f007c63b819517f207a458381891bbe33cc00580ad1c12363c0658a7b144221a442d894f14f60654510886910b62fa44a28e571b1e007c63b8bf903d20f3458381891bbe33cc7048e690a1e372c0158c65035e32c46a1819b03f6034c349816f07a6009c66386e50f16095c41c80b3021e06cc0d48de710b2307c0c2814681a70654583802b18ca2fe453d8a2110d2216c5f4800b196207ec00f8c7703d206bc67983cd033608a40aa80ab0312372c2878e69128a395c6ef8e091af6045c37281b304ae216444080d308f600f4114818302ca009a069ccc70f16094c41c8de701020bdc08340cb9a7607dc0648e5712b2256c53d8a2110d2241c5f48dcb019635ec349816f1ab214cc41383d318ca06bc6a186e50db22d1406986d9003e278400580990e321c9439484a51afe1a9c2de866f032e08ea069ccc70502095c05981b310b2037460f89e705ba05c466881988197372c69d8e5703ee363c63b81e91bbe032c4348a210192278432b89a10d1e1a4434286d90fba272c5a286ab06b2165438a86530621032e63281af1a86093c3e881230366216406e8c1f13ce0b746f98df5154a33446f388e30382034c06541999bce26ac123810e832f04743f841479102) (q (ReplayFast.packedGroup 6 0x310c04682cf012a110418883670526165463786ab106623ac1328a5f0bb9012e01d801f13c2002c006899d00ae29dc01086d912e6004448e8c1514f2039c188804b059e1cda02bc00b001a08a4011803b0042092c03380e903b6075426584c700020f140298a7913c226844db89ad1366002c1e287930f4e1e94125847d14ee0c5436c899d13f615cc02b86d913c22a4c0368bef0b9a23141998d4880af2e6c04d8bef0e820a8c4f5856909b6260c484825d006900ee005800d0452008c01086d9003e27840aa8a3107a205440ea81d70996131c01483c511e229e41d48057002229ec5108869026a1ccc01d857300f215f40ce8a250b7e09d405c815908ce13fc226402389a60dfa010c18f001b0034334802314f60084474814312b2256c4d689b700931b645a2890b10d22f0451a8713199100860068021004500b604c872901fd008653d85af194e19a44f081350f2e1b64114800b03a612ac5a2890b10d225644ad89930a0628fc51a8bc1017a1c4c512877d0ad200b41d2803d190627d4010811d0e3208ea016c77d02aa29ec510801f0cd2278409a87970db213c401f85f7173e29ac59086cd114a17ea014c3a5056a22c2011c00d003e19a43cb86d913c208a40058a79074a00f40118a7b0b5e28844fa80e700b2050c6218b970b42166c53d847b168a21a4281802b0b52054c02d402395e229ea006c6d9003e008c332866d14f62d6c5108a0f0a0633cc63b800d00920ecc33787b51a861a4c6c78807104e2aa45788ddf041e195c6e5800b045215441e2821d0492331c58386e5183612ac48587e91cae14542de8a1304ea0154037833d073600a41678229007a04345ec80cd00c500a66bc82690366027412b8aab1362379c17b83fb005a24bc6f98cd1069e0d34054897119ae112423c802880df007c01186650cda29ec5ad800d12161b643f485bd1442099c2dd82cf1836395c507850319e631dc02483b30cde1ed46a186931b1e201c413820f15522bc46ef865718ca01bc6e5800b04520f442a883c5198e1b940468d7904d206cc04788e30dfe1d6c12b8aab1362379c17b83fb005a1bec3f78131107232c4651409d97d20a02048cc191aa5023e36c83c517761edc58d809b006a0d4c27288f50d2a2bea046c10d00a5004636c87bf002101960328aff011901be63b8620804729ec5788ddf14422c1c006869319e61b6400f89e11b1e002c63b8049183612ac43484ad0766201c72b89591502209c011807b18ca01bc66387351a86003a046c065022a18cc355858f0af1003e53d8d5717f21b6443482451b961b94658898b04ae02cc0d98be918ee22f453d8a211b961a4c6c7800f035220e41fd810f01ba379c37d892f0fde37cc55280b10ae21eca040ca7b121621a451089e119be2414039831103be078c133836f14b60c9403fc019059501ce53d890b10d231bc60a8293003101be1e2822908b22d3c04c84148047007c4f08a7b183604d451086d915e221a454084ab001a242c00583c504520554376899300460e941c5838d1406118401d804104ea295405c888b197201bc226402380161bb40aa8073003e278453d81350db212ac5a28049001a008c1cd846100fe23d400f89e114f604d40aa86d90956002c0248023073611843768073001a242c4348a2119be24140408a7b182a07e433881fe81030c440ef81e31426099c52d827505962ae4020407f94f6242c4348a210db2002c00f807f06220d4c2a685bd0e4e284c133835904ea2b34020407f859a165431485c3080e0d52011ccf3003e31dc1d987b51a86002c3768cc70db229ec255899310d212b400689591aae2fe460d82450a1e1a4c6c78807104e28845788e571cd2242c6ef8dcb160e1b9445882b51af209a450181b3196200ec4c58c6504ae22f4555822500460fec6f3888117d235e472b8e691b1e31dc071883902621fbc37d896101820c0c6b9812880e729ec36c8b45147e2884578886915021f742558959001a242c00583c513c208a4125879307a21c94570814f02a626841aa89ad136e193c26d85430ad20a4c5dd825d130620c400c88d9059616542dd85bd0b9101c647988f7018a133202bc9451999003636c801f13c208a40058a79074a00f453d8a2113ea11ec00686570cde19b4332822b0fe20f445ad811d141e08ec38a808b006a001450d400d94f208a4005805702a6003410e80cd00c5015e0058a79074a00f402b8a7b01ce007c4f0805900e208a403383d11ade2f9a038c9a1045227d451086d900b6086c621810d1ade0a9202dca7b168a140c43483c5144227840a78be706aa0b3c04a87e906ce1b7c2ca8c6f106623ac13287e111c6176a02cca7908f608a400583a5007a29ec4fa8a210db2007c0aa83f90fb60ad443483d104ea05f45a28aa90fba284c50d8283147e24341eb85110e2a1aba02bcaf114f5013e36c86330e7a2d3c101404b83ae075419f83a516ae22c201cc01f0cae278435c804f003e195c4f0800b148a1b6435c891d14f62884434804b056a00e409782cb13de1f5c2e6882f0b2a0c444ce404f94f229ec485815a8097002c025853319de29e2025ca7b10d2002c08486d914f2242c0fc8186805b39a472b850f005900e6005853314f20054677402d92c2044a008c6d90021009e5498a7b1216056a00cca7b14421b6439f857114c2) (ReplayFast.packedGroup 6 0x5e006853b0015001e1d18231039e13d40508ae30de60a142128089051604da000c01f00020034003879714f630bc6118959095a19a401286331782011442e4001804a001c53d800115e2007c36c800b001a0f041148869168a0914281829107c200ec00b814f16a60464051821d07a200a44f0841b151a296c03d809b021a009a01dc00d14f61b641488b450a0621a40058d4d004a001c5788a2105aa08a41aa866308820a94529828904fa09c416480370899009e1b182d500aa036c1f2877504ee2dac36180af038a09e2012c00705aa0034114800b14f20e9401e82ab08f60bf2000c00b001a0f0414881a700023534335400194f6009400086e1144221d43f982b7095a22fc4ac85d08003002c006800705aa29ec012803b004e11641148551029e21a4256815f0002355a01dc459045215440a7835510360c4c23f82c9057609b4144402790ea004c012c00b001a001c16a822914f20e9401e82ab11ce2e5c221402194f20e9401e82ab1725004e53d8021095a0382008c98d13ba1dba003c00710d229ea003c6d90022003400580070cd21e5c1f0812514f628844858b45095612b44ac8bc10eee1c4c512877d0a0a09ec03e87730f8e16fc2de82cb08560c42003c0270db200440068229001629ec5108245168a140c1f08291000e053c5a9821d149e028c12489e1083e106c03d842f085a028402a844904ea2efc5af4007801600340088025004e1b6453d8b45048a35341488a3f0a060f041aa801312fe198c01c84410006294c152859b0762078421283a704ea2954249848300fa26b44db8006807329ec4858a21003225fc2ae82ca8053120c21484d4804f2bc453d402594f621a40148025002200340d38a7b184625642298097095a047c37086691442002c092802700ba2f0416681ad144a2d84408811105421df42de8a89053616ea014ca7b10d2002c0128c39029e116433782e500220034013c355078229ec51080150e060a44280815f00ea0dac2ae85710ffe09f45d4402590ea004453d8a21029212b40108025178219a408f8a25085622841008110804b004453d8a210292000c07a800d001621d4256802101c2206c2cd824107920f844858229003e30e43378b4f08fe1b6c1458651168a1404546842112f228f40f589e9126a325c4d08599016e26b44db86ad04aa07742328a8e804329ec4858a21097a25643e080fb114e1d7a009c00b074a003415583b080230034114800b14f20e9401e82ab0db200446178a7b1442283c4ca850305220cf41a08be708f60f6c69f8b9705fa07bc2cd8d3d0301004653c82ab07610036005800d067e002c00f80110cd200344f083c50042004c16a8c7500761b4c3cb802512d9004e00f80110cd2002c4f08229001a00e41ec8797004e004c09289a100421b4c4748028804b140c012403b813213e41208b9a805326dc1e289e1062a29dc4fd84f30102246449189eb17de026c0f880630f6d004e0058011003e19a44f080290452003401c83d9004e1e5c369802103a604d453d890b0c322884434801303aa035c3b68119007e19040bd856106b2299c66240138452329c53d886909e60f641e2801303ae131c10488990ae62e6423080410afa02e425b81c8802713cc1e282290cb61e7c27482490076004c04a81f508821edc46e88e300b5009e00583c5001a29e41a282b5004d00e60088155029e054c10986d3007200440aa88e9001627840108669078a003404c801509f2314c49f84a5068a0a4c18a89fb106629e42b884668073009c00f80110cd2278400589a1136e04943cb88e900420f14006831514ee25644fd895b178202043898a7b1232248c2b489eb17de026c5b687b7002623840fa402780221b4c00887970cd227844d088e90042003418a805880430044005800d00420b5444d853f0095008648e8011003e19a400589e1001a08a401083d90da604ec013801f002219a4005891d13c208a4006802107b204ec36983c5074a00f41a282b5134211f4522812f0596001401c8a1a804f29e43b3812f13f20522010c91d0016004400f866913c20f14006814f041a1b4c010800b078a003400a8345004e29e2010c797148a04ec09789d50042097c53c85990c7e0d12025c66913c208a44d0847d009629ec19882ef0be2191a025ca79074a00f400a82fc807722642368c4f09021cca012c2d5046e29f42cc809b14d100862cb8c8680230034005803b12020754114802303ae0f140298a790cde127c12484c70996293c01083d10cca19b436c89e1099a0044025800d001600ec11480230cde195c0a888f1075229ec23680250e662884406833880971ebc0648a0113f62644188823104b229ec48585bd140624c42dd808f04ea024201dc00b078a008436c801f00ae003427989e10452008c01d8a7712da268423e83150e9e26744fd804b00b226b44db827f00da07540eb84c70ae6020448c892313d62fbc04d81f116da0d845348467009901b600f89e10016003411480230076268401086d9062a015c4ce804b00b226dc4d689fb078a13cc53b896d0c8601b448c892313d62fbc04d81f100c60d9a036ca7b121621a451089e119be24140398311059e077c0f18be704ce296c146807e80c70d842ae805b85262c6c1654059801600344fd83c509e6007c4f0822914f20e9401e8a7b13ea))) (q (q (ReplayFast.packedGroup 6 0x3e000800b0a62001c53d80050522121c0068501034e108420d800f0016000428e8529000e29ec0808429000a00dc510822910c61d5406183890746028425b81bb046a16ec13081e505fd003e00883130a0208a41e0829106c207ac0f989e1001e25644ad8d5680230e6419e834100860d52007c8e9020e2672006c001001629ec5108229000a0f0414885290a3a00340088389185e003c36c8a81167610941b1810101062d7a008c00b000214bc0068a7b000a1b6400786630a062d12007c00b000214bc36c8a7b000a0a442cd84250a062d12006c001001614bc5788a7a8013001c00580010a6214ca002c005001219b433284cc8013001c00580010a622784002899d1342256c0384005800e002c00085310a5e007c4f087af1cae1a4c63b86e50db200346ef800917f207a4002803d007e00dc0188a7b1afa25646e580110cd2264419c8cf30dba0b3c4208bcb002e331c39a800e8023007c63b800b000214bc29880070dca1b64006800917f2001401e8a7b144235f44ac8dcb141e28fc25681e9078a377c4f089a1002a26b44db8cc70e6a0194008804919e5005e1e281a7029500463498d8f1af231dc5fc83cd046618b4413849b160e1ebc72b8d4304d2279c1fd80dd125e379c4d88aab04ae2fa41404005803e31dc0048bf9079a08cc006800b078a2c1c00086d90a62001c29989e10f5e395c53d8a211afa2a044ac80050cde19a419c8cf30b7a0e3c294851d045205fc0da8dcb14f607a46ef8c650d26363c298852f17d21d545cb81af0202017c6a18011034209a46bc849b13ce0fec06e892f1bce0e7444589b104ea2aac02a80b503ce08b2007cd431af231dc5fc83cd04662c1c6c78351049e126c13489e707f603744978de7013a0af2002c00b00020e3c000801f13c2002c29880070a6604d436c8a7b14422a0411485290a3a27d40078cf3042e1e5c42181770eaa16a408e8101000a0a1c11d8b8d011600d2007c01f13c2003453d800b000214bc36c8a21141e001c2988c7700122fe40f483c5002a1cd466385330f5e35f44ac84ad079a2c1c6ef8c65065e395c3498d8f0e8a350c413800e801300340058001000e14c400f89e1029a002453d4011845211ec01585a8801b002c000852f006629ea004cd5712b20322003ca7b001230bc53c801f0002002c2978531000e11ec07386d904520e9401e89f51442216c5078959001a165c3d289e10cae137464e87150d0219f4387400d801a19bc19c8b8f059e03e417e400990d2002c000852f15e21b641148a79074a00f44fa8a210a62007c42d84ad1502205c507895901ce0024005801f13c208a41d2803d13ea288432b80108013005c167833914f204344ac89e106220b342ca89a1054a1c8414c809500320f14125871117321b3c16a8008803308dc61987150011005e53c847b0016039c11483a5007a03e45f380d50b510056392802c8023311c38887150d5e1a0433e85d4801b043423d87a5007a08a464e871f0e2a1c1c08e8b830fe219240dc84b506aa0a94108875880131c24383829f070a109c25040078db2205c4a2814110e20ce432640018016000419f8011000e19a4000800d0016002400a812b07820f8414884f3032224b200aca7b000e0b44004c007001200443348001001a002c1f08017002a002c0068001000e002400b889b14f6059c4858669181e056c2f8842a802f048453c400994f621a453d8001000e0034114800b0e96005c00485ed124a2892004c1cf0482002200bca7900ee0082008c797000d00261188d4d04520f640a7845f07920c4c40d874b09ea04fc2ac82c909d6120c2518093018e04b413e4007800e0004279800b067e00341e0829100120d8404d801103b22c14293813d131e0ec41d481d703aa073c0908d4d0c6a34a413e827514f61b6c53c84c710d202ec51080171262000c23e802e802f29ec4348a21003200e42ae82068023002c000833f001a00241e08527027a001c4c783b10752075c0908a790452092c1e8830d0cde09f4574827514f6131c43480bb142612dc5b982c913c22da42b94009800e00040088999001600341e0898f14f6217c148833f07620ea40e7812114f200640044011801a00040058007039e263c53d885f067e075c36d812114f2092c57f830d15d209d403e88cf115622b4398873d0011001e0038011001608a410f824b0faa2404000800d024229e400aca7b067e0f0414884f30a4e2884582836110d215c42ae809b14b60b2c001859b13c22e3453b8b46800f002c114821f0c86054c3ea89010002003449b8243067e00541d88703000d004600580010452087c1258a7b10be00340908a7914420c3c0278008800f0e8c1188007181602842708b230de606ec0304009801600041148023002e29e4510800d10ea007c00489391a9a0524013800b000208a4011800d002e29e451081fd0a8224e40a480031216007c4c782bb1202019c39b82cf010e303c2cd857f0b0e00943208a8d0976100413a801114a9009e25483a3005218d40b5827514aa01f44c889ad136e233411780268053002c00082290046003400b8a79144221d40fe854112720524001801f001208c4480821f00ce092411c8a57004e05ac20080850e6e12ec2418473010e1c12013ca79121609d452a807d033e26b44db898d0aed0096353898d0d61) (ReplayFast.packedGroup 4 0x21c44ff8b5b06721cb42c8806b171a1aac23e83ed0b6100661ba85711755004602380eb089a037c11c8d530bad003e0098001001600140d38011001600140098a7b07820a4400c800b000a004c18980010a5e001c0078a7a80330da44348009006e001400684830016000453d8229000e14a428e853100aa09d403e8d53020a1d5406183a91931004e000800b073a004c00580010a5e1b6453d85031689004e53d8001001614bc0098033000e003400283c1081600240208275090608a414885290a3a02e403a8b05151a0b2405380a50032354c434807c803308e45d140178a5e14c40b08d4710de35f2009c00b000a069c0098d4d06a9004e000800b0a6229ec280800505221ffc00481a7001a27a41e080170016000428e8529000a0a441e0800d090614bc0038a7b0a021ffc0078012802f01d41b482c901b602e4438886f076a0b346a440138ed20264224836d1715003e4318012801b002c000800505220024114800d006e003c1e08399067a0d045f3817f00a201a418d400f802a29ec000800b0a5e003c019800d006e000c0038229000a0f0414885290a3a10945828101002e0064023854680330d8404d841b0c821b6451089130e5a00d44ff87c711ba0dd200bc00b14f6000429786d90955005600580010a5e1b6453d85031689)) (q (ReplayFast.packedGroup 2 0xc4a785310dfa21e443d8be48007000400580090452004c01b801500060e2419e834117ce017c3aa4003803e002c000800714f600344f4852f001e1b6400b8009008209d40198013006e007400d8005090614c4510822907820a44294851d160a0d8404d801112b6256413a86d9000628843d28a5b0032) (ReplayFast.packedGroup 0 0x53a8a7300160004001894f0a62032400580010a5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080800080084000080800010000000000000a4009000000810200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080800080084000080800010000000000000a4009000000810200084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080800080084000080800010000000000000a4009000000810200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 52, 59, 84, 87, 98, 101, 103, 156, 175, 183, 202, 207, 219, 235, 243, 250] 0x4080800080084000080800010000000000000a4009000000810200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
    exact (j10.mp hpred)
