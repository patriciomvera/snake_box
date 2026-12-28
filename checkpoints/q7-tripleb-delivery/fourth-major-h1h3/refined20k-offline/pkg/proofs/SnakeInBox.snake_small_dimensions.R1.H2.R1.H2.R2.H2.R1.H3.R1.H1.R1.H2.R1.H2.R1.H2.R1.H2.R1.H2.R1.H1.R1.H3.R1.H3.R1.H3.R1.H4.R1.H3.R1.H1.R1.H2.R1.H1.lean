import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c63867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc758723e)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x102a03) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb6d66234)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c678cb)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45688d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21e434867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x10e615266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1be17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbbd702de)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10813f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10e195) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd259d338)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f2fc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120810)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce39471863)) (.fork (leaf 0x1021f43d83d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb0d5a2b2)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3384f) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd0d9a244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de33c6384f)) (.fork (leaf 0x102169) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11e80c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc31853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10e1dd)) (.fork (leaf 0xf21dc39837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x107147) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e478881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x126645274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb024a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1a433827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0xd45a1246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f80e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x12781e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2ec568ab)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc7d8830e)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce394718c3)) (.fork (leaf 0x10817b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c428831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45288d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12589a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0x123816)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7506a)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc4581300)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2781f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c6784f)) (.fork (leaf 0x107169) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x10d197) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0x1021842e859) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a233c668cb)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcdd94242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc658523e)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x102145) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622b454831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x146685286))) (.fork (.fork (leaf 0x109159) (leaf 0xe25bd24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc568ab)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x104a07) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11b806)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842c821) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a433849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ba354668c5)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12581a)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644b889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de344678cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2644a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb155b2b4)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x109151) (leaf 0xd159b244)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x104169) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5602c)) (.fork (leaf 0x16e2bc53827) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2c45688d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1a433847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb5563234)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239454869)) (.fork (leaf 0x16625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109153) (leaf 0xd4da2246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11f88e)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104159) (leaf 0x12789e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17e2ec578ab)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc8589310)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa25449815) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x124898)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738e3)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x104147) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394718c5)) (.fork (leaf 0x2022043f871) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdb5af24a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4561234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23a472869)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc4d82302)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe0dba24c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6584f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0x133836))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x138840))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb255d2b8)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x15a29416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0x10a169) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc357f23c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xce595242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1bc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x202384688a1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd5da4246)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc6d8623e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x103145) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86c467442194da28d43ab441f8286112220eca6d026e091a20dca67052e01cc06544198df61bfc1f144178cca1b4a20ac8091195104e4688b1b119d10460ff8a6c87ff21d458c887887fb299c03f829701950fe64a7895105750fde442887f05990fbe21383eb8a4213e21f4c91b12462a0a1f3c523148229b21f1c8d907c50f96488890b15050f8e46e82cc87570ea41d583cd866e0ad21e4c08b04790f1e36e8aff0dad0f062138a73086e29c450e83b8877f03f407f82c487772b1c39c43b98fe626a44b543b794da091c55a82428763022c51a8a6c8757299c1d48403056a0bd41b143a994ce100c03a80c6872f0ebc1d682b4871710444814387871a0e4c162438385a20f541e2806c87033bbc77f4315862a35221bfc3151a8d0dc618a8d4486df0c546a1435f862a3502173c2e718b90d761738c5a86b70b9c62c435585ce315a1a9c2e718a90bce1798c4e86a30bcc626434f85e6312a1a6c2f318910d261798c46860b0c146184347860a30ba1a2c30518590d0e1828c2a86830c14614431386262f3a197c31317990cb61898bca86570c4c5e4415582aa2eb2186c30d17390ca61868b9a861f0c3c5c742ed861e2e32174cb7f05d20bb45b8432785d22db217dca5f05f50c963fc8a70864723fc5908902864329cc518880d132d0c7e49088fc863b1b7457786da8637197c36d43198c6218cc541431785a217142df40f581ea29a218acd3d000234fa188c07500d90c1e1b1802706d50c1661282d3184d0bce6218c45028b19ac3368a6d028a29ca175cc33155e30d2173cc5105b2314a172cbf901aa2fea005cbd500160c041898c0b05ca2efc5e78be1001630345f48bf285cb2fec5fc8bb5154a2eda005c315062e0c4c5e8830117860c445d9830d17460c1c17382eb05e60c14172800b1dfa3bec599400b80162d02172c2e5169d0c161828b5885e70bcc5b342eb85d62dda173c2e7170d0c1e1838b94862f2f945ea431597d22fda174c2e916b60b3c5ae42e985d22d7a189cbc505ae2f1a180c15506222ec20aac313062a0c0417682e917022e0c5bd8b6f16e22dac5af815516b90c561878b9086270c345cf431186220c3c1838b9286230c345d0430f9712000c5c5430d972e0b445cc430785ce0c045c242e785d60b9c5ba42eb85e60bac5b242f3860a0bcc5ab4305860a0c1c77d8ef916610c1e0058b3e860b0b945a6430185ce0bb45b942e785d60b9c5b142eb85e60bac5aa42f385e60c0477c8ef7165d0c060058b3c85e70b945a542ed85ce0ba45b042e785d60b9c5a942eb85d60bb477b8ef516590bb60058b3a85d70b945a442e985ce2d4417482eb1de63bc459442eb80162cda174c2e516890b9e17382e91dea3bcc59542e980162ce2173cb4705cb298c5a1400b94be2cd2004c00915ce002a171c00915ca002a170c00915c6002a16ec00915c2002a16dc00915b2002a003c0091596002a002c0051526001a16cc0051522001a16bc005151e001a001c005151a001a000c0011516000a169c0011512000a168c001150e000a167c001150a000a166ca6514c229fa162ca6314be29f215dca6114ca29ea15aca5f14c629e2158c00b14b20022157c00b14ae002214dca5300150a4e528800a85232934005428b9496002a143c9e300150a164f0800a8507277c005427d93ba002a139c9db001509a649f800a84c724f400542599276002a11dc939001508e649b800a846f20840034235903e001a119c81d000d087640c80068437205c0034217902a001a108c7db000508263eb800a840b1f5400541f98fa6002a0fbc67b000d077633c800683b319dc00341d38cea001a0e8c673000d073e3388006837b18fc00141b98c7a000a0dbc63b000506c62ff8006835b17f400341ab8bf6001a0d4c5f9000d065e2fb8006832b17d4003418b8be6001a0c4c5f1000d061e2f78006830b16ec00141838b6e000a0c0c5b3000d05ee2d8800682eb16bc00341718b56001a0aec5a7000d056e2d2800682b3168c00341578afa000a0aac5770005054e00385750009054600385730009053e003857100090536003856f0009052e003856d00090526003856b0009051e0018569000104e60018567000104c60018565000104be0018563000104b6001856100010476001855f0001046e004855b0015046600485590015045e298800881f714b400440f989860022077c4bf0011039e210800881cb0cb400240df8656001206ec3290009035e193800481a70c9400240c386460012060c321000902fe18f8004817b0c7400240af86360012052c2eb0001028e173800081430b94000409f85c6000204ec2e10001026e0ae80048133056c002409782b2001204ac1550009024e0a9800481230544002408f829e0012038c14d000901ae0a5800480d30474000406782320002032c1170001018e052800480c30284002405f813e001202dc09d0009016604d800480af02640024055812e0012029c0950009013e0498004809301a4000404580ca0002016c05f000100ae02d800480530164002402780ae0012012c0550009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x29ca339c9a114e519c64cd8a728cdf0014411466d932e29ca2a6c99f14e50b8e171854c8197032c533460185ae1802335c8bd14dd196645c8a6e85df00041774657917629ba212c2d3023d0f661ec8a6e87bb0f7453743df87be29ba1f0c3e114dd0b6e16d84248cab0b6433e464d85a201b2062c0c514cd033e0678a66818f031c53340c98192299a066c0cd14cd00be167802e8c8f112c539445388a629ca228c45114e5113e2278a7280bb000c02e448d891a29d2243c48714e9122e2458a748913122453a464185a61902120c24114d9090e1218a6c847f08fc53642df800e0b7a122c24514d9123e2478a748c8725b4538463f92de29c231ec97114e118ee1718a4e8c7327e453b463780122952319c9f514ed18c64b38a708c5727fc53b462993f629da313c9f714ed03ce0798a6881e303c453444fb89f629da312c62714d1188e16885be8c43188453445558c5229a222ec62514d1115e0048554868b115c22e8a80865b198c536430f868a0cb460c8c1b1822303c5f48a67020a2fe45ff8bed061e2f52196c32d17d22fb41878bd48c3f078c30ec2bf051d14a670085291c05186e3ce8b070f41186619e833f0569185e47e8b1f120517de53a85f70915185664986e9192910e621c8a7081ef03dc534431b8dc20c6a309c3c7039e1b9416645eb8bd62df22e7c5cf1d8518462e78ec0865b0cb460245cd8b9a2ea22dac5b51771183e01e802b06c918366d883951b65182e672876d19cd182670088df1c05030e1b180c306c9181e37b81df059a001416246059a461f2c690460399e633d46728ce719b22b2466845ff9b62221c6d945fd8eae29b22fdca67018e2a9c06245f98f8e1e6a2fbc83311f912c64ea84b114e517d61b58a9706cd17ce25784848813102419145f182821f045364485891a2b4424245ef87ca240a2f6c8db11ae2a0a1f5c3eb14ed160653380cf152e032a25cca6d04960912100c20304020ad2226c5e50c410fb625c8a76860b19a4369430182561512179c12b05420672175c3ed11be29ba173c44d14e50556167858080170bac2f682e705e60c34620830500162f540aa8bdd17d22fc2005cbe906022fcc604800b184517b60b78c6a85d731fc63e85ed05d631ba2f6c30d187a0d441ae834782de31a2186c3470bda0cb4604830d06022fd22f6cc1f065a300c5fc8bfb183a30445558c0e865b0c345f48bf0861f0ba45ec430d85d205545ef42e9865a17b42f7830d061e17ac17445ef8b9a2eaa2f6c5b5177517ae5bc859f16f517a669780071a61179e6b680051add17566bd88331af9174671989271c61128674984a11d29173e5388ebf0a223af2197cedf05c63b82189cee700123ba2180c15517c60c4c2da8301177d055619785cf0b9a05522e7c5b5177917365d28a6701022e9a0b7cc5f18c205bc53a45bd9abe203c6b045bb80f2299a11ec23d14d916e615d882f11f916de53686690f821d7a2dacbb5011a2eda2d9cdab1b7e37046d88db31b4a2b546ce45b1859a0b5c16245af8afa29da2d6c65f0db116ae444888f059916a60a2808d0ea608f222dce7908b639ea0c0c6d7039e060416645a794e225b458a896e8b4b078454041cf8da6073c36b45a3874e0e7416245a18f9e198c369458f89420c1a2c6ca6d0276155a2c5c9f514ed091e1238a6c8b13144453844ff89fe29da2c3ca690b0b1f1c310458382d6126c0cf45119422144453b45698496093412882c5073215a4540457f83ca079c15a457d941a250c4ff457b941a29c22bcc493092e2a022bbc7b114ce00fc064457595020ae412582428ae72034469457194ea126c0b384868adf2a841174231849a04a4118456d8a260944116456b828208f22b4c49307360daa131c1e700d90826131820905222a0a2b3c0b101660ad22b2c43508660ad224ac49509322a022b1ca6f11762c5445e456194d218940c486208abf29cc047809b089d15761c383648ab722dc537455992d229c221dc8d30876232a2abc24d0489154e11e8243011e154612782c48a9f01fc063454b852e0aa43ce45499cf226b473d454791e223d4166454584562a74117453f94ea123456984868a7324744948a828a67375c4528dd88a631c6438b852f90560aea296c82b11fd14ae53984ad091514a647588e70599147664c8cae8a3733941298ce689fb19fc20b44f791a62bc446644f58d021e92274ca75084e12b426844e7917e29ba271c5e10825137625784d089b3234c57988d089af266c58c899e89ab192432044d1890a29d2266cea705ba3aa20cbc187032e18b221dc1950875132e4068a311195131e4928412811b02342f38a68898b374c6f444c39c7a0b6c71f44bd9d9212f2260cad70a0112fe3b08a6c85c30b8476944bd85c23b4225dc9a7134a2a0a25cc503158613e2254c99d14e512963138aeb0c51127e3fb8a70890329cc4cc8b27133911ee386864088d328f423444778d021eec37186da88e71b8c3738a8288df276424242e19d9a0b84767446d895a29ca235c7250e460aea234c6690ead119e413843688ab248446844478da62c0c36a4443835a0b32220ca23145a2a0a21fc80510e110ee11b82cc88731fd45068968886f2484483442f8f8e1e7a211c2e10a65023604685e914d90cd627e8a7686630cd419882b48107020c2e68a6e879b0ce41e6421b9196) (ReplayFast.packedGroup 6 0x4540898a808f731a3c0b5879a835b1e6c58287a0832f17640cb862d035a158a3dbc68d0d160aea3d2c68f090d1e660b382b48c8729c454184bb137e190a3cbc9cd0dce1b5a3c9c7bd0f9a12ea3c8c56108ba05ec3c044d789ae29ca343c2bd051d085e4388875042e0602342c6870d0a0aea3c7c7cb011a188209fc125027e10923c6c12502be109231fca6f0b8a287431f44d58d0a135231fca6f0fea1d0a119c63f046615623c4c945128e0aea3c3c7e90cf11e162ec8769097e2c0433e45c3928a170a3c1c2b50afe047a3c0c9a913560b323bfc5d30b7d1df6216842714e21dee50786268eeb1f2c15e87a08393072401e86968a23143c28886268b871fac2e1476f890e2ae4247454f94ce0a842a742c9856e0b24540476b83fe07f415a476594ce0a8403980c68ec31ef43d487a0855b0a6415687a0838b07140e482c48ebf210c42285588ebb0af414c8161051d14462888a708eb70a84092819c8eb3250c5384757806a05e4017475380fe29ba3a6c94b129a0aea3a5c94b100a19e2202c913080a29ba3a4c913121e299c24d803f06c91d0e537890f0ab51d0634087ad0f451cfe346879a819f299c0678a9f01911aee72c8e6a86e3393471483708d73381470b435f86be37da35bcddd1bed1ad66ee8df08d6736dc6e546b19b1a36822f4cd8d1b4d17562f485d48d5f33ac67f46ad99d63412303c54119a9181665f8cd48bcf32fc66d435386a632ba0b7c16f1915173e6398c8a8b7b05bc64245b198e632121afc35f0d76377a1afc34f0d7237321a7c32b0c0a36e2195c32b0bce368a195c5b106560d3c1af8d528b6316f46c7432b8b620cac35b8d168b6315d435a8d008aeb150c3598cec8a8715043588cd68a8315043578cc08a830d4c3568cb0899b2b0c2868a6d0a1215d21a9c34906a6326a1a4c16f0692321a188c2d100260e5c188416f868205bc63a447b874e223444a839d0b610fee37781d70c0d0e0634687c70f350b56345894705a61994325847a81770b5405d43278a860fea17ec54105f90ba61748bff064e133460b434185d20d041c08c00894312842e745eb8bd6173a35fc4a10d7d1cf62f586be8e7739dc74347359cea3a1a399ce771d091cc673a8e848e5b394c732472b9ca6398a394ce210b691c9e6ff8e128e4337f4709471f9bfe384238acdfd1c211c4e6e98dea8e0336b46e146ff9b5e370a37dcdad1b891bc66d78dc48dd30dbc6cc43159a160c52368cd0d06291b3e6718cf68d97338467b46c999c633e2363ccb71995002e0058ca68d87002c65242e98d860ba45ed46c397ae2fba189ced706250d7676a831286a33b5c76d43479daa3b6a186c30d191d0ca61868c8c80170c340058c90861f0ca463b430d8d860d1c1ae8351061e0c3461f46c3865231ea360c32918f10c4e76c831285c33b2c17045cf9d76173a35fceb90b9d184675b86108d7b3ad430844a19d2212822f5ce8f0941174674685ea8b9b3a2c2e645b59c5e16d21bfce2d06fd130e71584c30ba238da261c4c31c851aee6e486b99b6a18166cf85e78b7a362a1b7cd5b06dd0d6e6ac835a86ab35541aa45d59aa20d3a2dec35f0baa179c6a785bd1ac5179e2f38d708bab17546bf43159a3e0c521a6cd1d06990d0e68c83428bd33454195435f8d6e0d7c2f48d130c0a34922f4c5e91a651ade67e86b599d21ace66986b1997a1abe65686ad992e0d4e641834982de31c21a0cc15064d05be266816f06a60d2461b8c13068105be0b78c62899b2ff41c0cbd717d50bb65b582ec865f2da4176431387020c4c1978ee486270c4c7764381870213341978ee2899b0c4c77544a1899a3a942508e9a899b133475745eb8bd63a8c2508e988bd7133475645cd8b9a3a842508e968b9b133475545b58b6a174471d45b58986391a1bfc37f0ba238e21bfc4c31c890dc61b885d11c690dc62618e4086df0dbc1b885bd1ad50dc62f38d7886df17546c3435b86b60dbc2de8d6886df179c6bb435b8baa36121aac35506b616f46b3435b8bce35d21aac5d51b050d3e1a783550b7a35921aac5e71ae50d3e2ea8d80862b0c541a786051a590d3e2f48d3a869b0dfc1a686051a550d362f48d3886870dc41a186051a510d0e2f48d3686570dbc19586051a4d0cae2f48d3486530ca41ad830f18760d3a194c16f18cd0c9e1938355069a0d0c61c432782de3192176c32b0b6a173419482ed064e17aa355c04114cd10b62168a73129229c2354ce9d09623a7a353ce271c4a1a9c71284051c4d1a9e4898a6e8ad3093c2b445238a42148c2b98a728aa7154c536426385a2022c131411f85a605cc09e811e8b87000441788070fc116fe16885c30b7d171e16885c70b7d16b637085ac80db0b44039806c8d4b1f1c3cd457d85a202a4045806c8adf0934094856f046115ee17a8a6f064a15ec45c44d585a613522abc57d14ed13e653681370aad107e5188a73146a28dc20f8a6c8013002452a433b86760c7a208ca3114ee28fc51e841109f11a8653b8a0f129627da1f7c3ef14ed1a7e37781d71822303c31786070216299a242c48514e90c5e38783168d2f067c55681a0814f0b5c05345018a0229da349c4f914ed140e2818a768893112453946838ebe29b233fc75b14d919f63ae8a6c8cf71d6453643db87b629ba33cc0010fc10b7616e89e48cef25ac53846759332))) (q (ReplayFast.packedGroup 6 0x275c3e4800913e206b24cdc47106461014533830712b60b121faca6f11be139a193c32707e9266653684d309e225ac53349858cee2be431e497d8e3628cc500490d884a24f42f8890c92e300fc0ce455d866615724b5c123049a15124b1c03b11c1256e06980dd0be905064be847d08fe126c4b1853d09a613ac26f84f1028225f423e847f0936258c29e84d309e2256c01d8a6692b7299c201897f1332248430b41419336299c201898512b625ac5388141024610924b5c2c512e202fc0728a7112d60b9a4c2c985058a03744ab89210c2d265640486788417082c152899493370b4c392899693331c4430789650c35265e18f8921130320c42dc410d94ce043414e80c492fb126c4b1853d09a613ac278897d090626023c3c94b0f0d265636087a30e3626365368245154609024c2c123084a023c115498193020494212814114e12606533897f824a0a84114482b88061f5a3c3c82b0f0d25f60b3848a92f71c443d6861a92f30aa411449778f6a031401d8a6681f3039c07c8a80921b24340d64573924215ca4bac681085d25ce01d82c492e305045384421826625a4536414180ca0514507871112ce28044a18a730be205042108a6d0bc61cfc3a6496f8f821cfa4b3ca351462259a4b6c943146228024b5c94312c125a63e0874092cf29cc49e8a6c834304ac0d049658f5a1ec40cf496380fe299a09ac13502ce10924b0ca311401257e6ce8dbb1b7a17fc6c486b092bb29dc41a862883bf031c02c80c883af324c64a81d703be0b124adca0f14e125660ce8093033d025611480950459255e17b836a92ab167422e48bd8202040c54048698f8e1f42394c9c7066612221a0c2e9068222a45fc46c18f961f04122436186c22b441b446a98a1e0f6a2f5c92b11f916f616c82cc86a71aa46408a6710d22fa42de851d11660d4a197c32f0bd51a9e353872886e322f435383708b9b0cbc2e644c38d4e130a2eac6a90d8115d640c85d486ab20641aa42ed8d520bb42ba8d0486b720641ad46e990321ba2194c6a906510c3e354830e82df0bb4354816e861b1aa4186432b8d522064176832a8c0f1aa417686068a871aa41768542869f0bb43548819069e372a4a8c2ed0d5216f24a7c2ed0d5215d467f49498d520bb41a943498d520bb41a443418d520bb41a042e98d520bb417445418d520bb42a08cda8d8f002c363435f8d522064176835e8e7b0cbc39e44a1865e128235fc32f0d7d174619785d08e5b22f4396472b917a1caa1bfc6a706fd16d63538e230b69250645e8e4e927f22f4728493d8282109249dca731273050c122493782d629d20bec17d02fe0ad2499c51b19e51dde3bc8777059924be14c816b033924b60668a95019524a632c8b130cad11ee6d8847b1b65249e53a84b702f2134248fc035018d24762ce89d310e1246e3e587c114da07a41db491999ca09c46734917872600ec1b4491594ee1c6c51a8632921b1c6c53649018bba233236ec7c70db9062646e8189119d23ee7408e830a9239a473648f9893605ac47bc48715b61222475c405120923a61c783911501239e490890891cb01fc040855a91c720b448788fe91c3299c0648a9d0199231653a849b02c6122a2a7ca67007e100c2a748c185c21af425e88ba917f19ec58485fc89af29cc26b880d0976273c33646c3935a1194539400b8d521b0c0058c810399002e194800a917b29d4724842d1c951aa6619812b18690cbe3548a7485db0bb4355832e91773b7418948b98bbe188a45bc16b116b12b4248403394ce02cc14c8033018d22ce30a8c6e916312b422448ad937626e416648a998220414607421d843a153244ec04d006600ba44dc62502b2188244cc80d13450bbe18582ee912f00dc017488f8dc2197c36a421d843a19b2443c6e10cba0c72442c5e50ec5220e37082cc9103232c40a88d3032a0b3243fc5e5119521ae672877119cd0ba65f482e890d30cbc02082ec90cf36446d246fd99261bf464a485f9cf226ec73d40258196009406341cd9926073464a485b8bc20aea0eec65f0a9a077436d485791ba176c46748499cb639b20adc3050cd2056a423cc930dee3252420ccbb19850766536865d0db6076425f483f94da197434181d90db520f6672877319cd151e70085471c0520ee0d881a90cad07be08682c483a319f40e885fc8357139c0d5855a83db07b40f782b490730224053483799261bbc64a48359462149c539482991a606544654825877e03220adc15b0db5208e2ce8a688107020c06348219822303c088c10b02220b1240fc641057520766fc8e0c80df01bc326481b829a05240ae81809033352c17c8d4c902f12b424748158ffe234c11a887a902720441f188ce90232bcc2ee87f885d70bac162480b8ed20b323fec14508911fee6618cd88edf1dbc53a44438b8a188a10dca690bca233c10d84430c491fde53489310fed1fe61f182cd0ffe234a3fbca690bca167431041f794da19743b3868283a707dc0e986828fe329dc0f887ed8a1e13ea3f3c5e10c451f9653a817709a11f8e53686690bca28f42fe47e19126224454147858f0a29b23efc7ad09e91f76258848885f30c9417c8a6e8fb712c425b88708fb3018402d80cc8faf126c01f83628fab090455882428fa70aec3db81548fa31eb43d3c6810f4d1f1606181c5033d1efe3f986308227) (q (ReplayFast.packedGroup 6 0x1a9c395492d87420e9454047538692252428e81cd1901133e24d88e906cd0fce27684cf0ea62ab402c8323080a16ec2b4411787e618245374055822e0d8a027c04f00aa08b2486ca6700f2160247dc82f1062211247ace0911cb250470c84c2917721143cd4883936639ea3eac7d514d9017e02f80630459016602c8061045921d63728882908b1c6438b82ba9087008400f80190aa215e21f9ce0107e6380a41cc021003e208453347b58bc2115239dca711caa396c739873b0e7a0b8445d84bd0d7a23ec2e847b19242185a31dca190c750e966d883a51b650e866d983a11b611ae66d88ad51b650dc635c83708eef1a043e087a28ea7133c276875300b608a41508a668ea71514533468994ea126c34447438f3e1e743e58b0f048514be416852e8d131a3c245467d9256167443a41a594d224ac31041a3834a2a640d1467194da17743b986038cfa2bf433f416982ca05a415a45f1925a299a2f7ca6d199e182c2e5ccd919dd0d065338be90681163e5388a0f0c7915e61df88388aa309342a842db91d20b6a2b4ca67007e0a8406240c18892030422845578cbe274c36a8b070db111a62348a6c8a73178c311434594ce02b407180ce82ff05fc0068339006a1202080c10102060d141df452d99ea180c6678cd889d71e042a644b9924a185a252c4a514d1127e518855689070bd41b64481856a159c017447190d620f4166442188c22a02206c125034d0fd61548297085d0f86672877719cd0f7614c819e86d7260447e436786ce2b341b2432791be108a013c02700520312152c0a901560ad2003c00714e108e62008a80800f001c09241278186183c1624117880a240a034c93f1cbd001e53380070a7a134c27584df09e20c9c30d832512f20a9403f808114de0c840d687ab0f661f2408b832512f201fc3e087cb14de0b4c034823d011a049c4cb4117822e29cc4d289a7097617bc1f282390ac50c9e39282d3132d0c963d687b10643059c1054307921e1d4c03342db892615e445e8401081a0b6a181ca73095e1122173ca73095e11420d0c463135a29ca003c00714cd048e03f80810e85023e0788aa701e5019e202890f07bd00ae0958630800f023c4f989ef13d2001c29e85350a6e134c27584df09e213bc0d080670c3629c44a1812b0246048424d803f054a067c173847d06461014183802b0c1e0db424f8302860f0b1406188430607211431842e78676122a091ca730c36019403382d30d0206b409186a50f961f043608a69097229b411e820f04a2023419d82e709462a0419189971242100431188cf11460f7a173c4510892122c0608579058a0efc20089768343059c047853d09d613c44f9811714e6250c53841359242232a093c3170b8e25e208bc4250be224343d082a50415039e51a8a00811f299c0478921026902ee41785ea811f0c0c05d80070a7a14d429b84d309d6137c27884ef011e13bc269800703420c0c0938a710cee1fd4191840506761f5a047c11712f61514173808f01ce1094486814514e6259c4b08671101211aa073c0690906039c202832285cf068408b897b121e14b42358a0112ce1a24538879d0fea23944bc41a194de0f8454f83dc81cf109423c847f06d60c1c2b482c514da02f44be8448811f14f426984eb09be13c417380e71402023c3d681230f3a1a242124135860613ac27881a1026a25f45368133024210940b341a18c2e0be4481840511fa20cc18181a106060be417f41a182ce00fc24d80c3058a183c0d08676826b29cc0918134811f25ac0918a6d0a8a28cc047809b08a211fc21242e78e221c6c173430389a613bc0038303141a29c2181ca6f081229bc03f83de81770b4c05d40b9825e047405c42ff930a29c20a0ca730ce62bfc33840bb823a265a003c2d3000e1c944cb400794ce14f427884eb024a001c17f853d09e2137c2698141024a02ec0d687cb14de0b4c03486890f3a1f044bd8979047a02342e3899685ff02ec212890d028a29cc4e9880d09010b9e4b58a6c8177059c01f849b0eb5001e29e8141000e27cc27884eb09a627a40928a6f01760b9c344879d12f61ed4114808111be19644a98a7085cf02ec4868a73164629c205dc16701760a9430d40bb8416299a003c117067614f427584f1000e0194034890d028a02ea040c08114cd082e24d8970822f059c533803f09361d6a07dc8ad00060b12073c065011e10842a240bb94e6274c1904007864614f427584f1024a10944bd8007146211e40a08a6f0a6a14dc2698405121e299c2a2895b022e02ec38d8a6d1332092c162803b06ca039c1d18a80817728045068a7081731eb4342879c800f29c4539814114de14f426984eb09be13c405c83250fea001c212847908fe112422880bf08ca0b141838405064502e65378a0d0a720fd40918a6f11be29bc4878a67080a283400b800f0026196404080b90256039407d82c50ab200ec24d858f06ca0bec073832705fd02e622882e708e202fc162868100760c1c1b282fb00520c0c47080c50176082c05c453994de2834539842508fe1a24224845112f602fc23289b3136e0b1400188ad11ea139c32c8a670b9625e43cf85390f921e7a29cc7bb07c9001e0a08a6f0a7a14d429b84eb09be048c4cd844908a202fc07d89b3136e0b14191840512220c1c533803b06c203e400383e50a72) (ReplayFast.packedGroup 6 0x1ace6e386b285db2f5454882ec8e27371c38944c59b8e13120b7cbd502dd181e5ea8a910c0d150e5ea8a910a85253e5ea895092932f54548894e90332f54548894885d32f54174451d952214722a0ca9117aa1502363ca910d8d002e548800b196e33321afcdc715222f5440c835e85c31db417044bd8eda12f255dcdc71b9d2ae65488cb495672a446594ab19b8e3742557c931155716644384503901a19ca021c043005d13ee53b8503158a13ea405ca730cbe26ac529434f8ece202a195ca911b8e2f5419586b315260d3a460c76d0d7e2302554c51b199d068e09481a3154b025c11748ad83420b5c456478f94da04ec536824d0b1a1e3c12049db8eda395435b8e0f133601a44ed873a9547298c3ef4aa199e232ec3024a9f941a01fc53746ad8d5a0d0a54ec1450da52a6e4958a20934329dc50789a0953329a449589548137039404d82c4952f177c5444a958ac2085a090c12108492a4e35c8d9c8edb1db45398ec5147e3b1a3b6cec50a4e3b1a138ccdf0a5909863b6826114d909b6138826d05892a4665481eb195524ce53a849b0edd1c765368cd119ba24ca0f5c71d03d629b2547c03d06c929267368e0914912a3601e855c951701a47384a89905e20c415d414182a229cc0a681410f0229c20a0ca7310060502543c151029a1e045384a8587ca139a31eca71135218f23ccc16d0f3129fe3588a7d8d5e15d253dca7113520bfa12ecce504ba339a53cc2bf02d60a64056853d051d0d265ea8a6917f622a41a446798cf20aea1a0c34117a929ae6628cd9145529964a08da88397072c15a4a638e1a1c3c15d4a61870e099c4744a5f94ea14f452d4a5d94de243c2734a5b82d6296624d848894af05dc3434a55810201fc32c4a5389522c6c2a647e394da1f3c3f14a518e22186a527cdb10b4636ca526c34319de340a225cdb1089636ca525c405064529264728e5a948f0184162434390320d0a2bac8190ae90d3640c834c8da32064368431590320c52195c81906550d3e40c834e904b299c4ac8824948b29bc509855a8a17100c53742179256085a171c50b05c5033e5338039019d290e34586a4905b29d4213848a8a6320b42984a41807e24ba420ccf30a5a182c42041a183421b0c162442d885a29d24b5c59512d50f9e1f385210ce928de51e85e3119520fe53a849b02d6121a0ecca6d03b22bcc41f4979906225e2381cc930e063252519c59d0f8e073a517cdb1112a36ca515c51b19dd1e9653a849b0f49289624e863081f71b0c07d47f78fee1f3c53449dd8a1a0b8a196c7cb13ba0cb418e48ab9062166c43848a79156229c2ac466d94e619b459186749443243c413890692d31c144b44a1f8b2a22544394857941a25b240bca75102e2adc27447b390ae1fe23d5c7ab0f662a0a02ac0a50142015250bc5950dca1b5a02ac92114ea126c533803f00a92846202890f0fad01563d88054941704b408e8996940f00141664a058e2221a207dc1a101f5280e02c890c916301e4068409194e622c4256809108a527f61f188d30bba104a4fdc5e10c4127e6235896c93ef1c6c4f2484380f2210a29fca75093605ac29f48b1916229ca4fac0fd00f20312181ca7302860c0a4f9c25104962a024f8ca6d049a04ec4c649ed94ce03f44864239881608e240ccd110552343a186c819061a27ac644430d861a32824f5cc93192a2afc64049e98e9a207a4f3c6310c6b2c8c2ac462f8c5e18d4166422983ca10ac49e422780fe0a841148ac1044d27963e0868f0f35019e487840500ce034c1ed47ed94ee0e5c3f64817884e205a44ec16d1139278e5338403007e17ea0e5c2a50621071e0e581c71501017e162855100fa013e02c805f009e029a4f0cdf91ce238344cd806893bf31bc2e78c9d193e073464085b093bb1f2c15f88230dad195e53789130cad24fe2ce893e8d0f078c34349db91ca182470449d980fe08a2469c3e3059a200c469493f8f9e0c12484c92511f91b3e672826d19cd1b2636786c919ca339c66e8cd11592333a457c90f12111efe14b879383e20a3a27ec9d309f91b8e5fc8bd505d11b860bd815d0aa91a5653886e70dc61a5437083e5059a26d43df472d94d21e4c3c8472b85f222bc415883311fd1a9e353872c8b6b16d439643558b6a1caa1a1c34306a90ca61948ca090330c34651472d927e1cb2261c93f1cc10dbe2618e051c350d6e1ad881906de366a4aec35b1b2d25061ad8d948987130c4a0437f9c3e0dfa293ca410a4e29b2154c2a914cd19460a586508af300842bc41dd83ba29ca49dc52112b924a651a8a6d146220d449d489d8156227247cc8f914e9057e38785c50c4504fe0af813e8eaf29dc506894313ed16f619c875687730ee45384311801a0c42177c33d05dd112e44685a3112a16f2210ce791cf6116c21040df925229ba05eca73017a037c22549d58e1e174c2e0862285f70be417d45cf8baa173a07bca69011203da4b0c70912c122fe45f8a6c939705143348247057e29b24e0ca130c5126f651a8628937710a44d6c42b056926863888626933f29dc2b284fa933b283453b42ef88520bba4cdce1d06fd26662ce86d28ca3194453849858bc2104a066ca67006a03324c0c7c1042d25e62cd821692ef28d446746518f02194433b4971843a0b324b5c6e50db1259e0f88297045925862e2853892a7)))) (q (q (ReplayFast.packedGroup 6 0x1f0c2264b278a7a02b45934b6f8e361d34073402d94ce0a9415a806d005a02541df858096db05cc15a4b2782ee0b0c3df488d8c522c9c31340f794d203f407b46fb851a1e72238cd9d0e021bec6d88db3145e36a4446894108e209b6677834c84471dc4503826c840f088c1038334969f06bc4b244b1896229d21a4ca6717d20d2258bcdbf0e252bae4a4860715d517fe2ff8d8895d7182c53e4a978542082a0e9c5fd0d06062c0e948cf907a246436845a18f8229a42ce85a1152e2a522ecc8410bb2211c588482394ea0f3441f46f58bc623522ecccf315d617622a6c3e30dea17b210ec83311f1074e2a6821d03a60b3234fc82303491766679884112322d3a25fc5d9097d0c4e5348bf90d3d0b861708312919b233c58b88cc96d71bdc36a41f794da1f0438281f696d32034498891c96cf16742b04b658f8e1edc4fd4b638f32121a1bfce0906fd05860568160952b29a43e3892b15292cae3e38b2a96c325746d44b5f85720b7a171c1ff0af90aae15582e283ef29b432e876703ed2d7616a82ba860b1f0434685970609207e3db881e95ab143456a4b1d941a2c72561c16715852d6e1008299051d27e650589f896ab1edc5aa82ba96b3248447e4b5783fa0fba5aac59b0f820c12579c95905891916579831e8a071914320435d94e628c42814347868e0d725a9ca730cd201725a8c8030cd92d3e0eb8b10952f29a454b81a495e729d44198a6714220c8a073ca0d01cd010e02182cc83ef12fc57981f68ddb17bc4ee46eb8dd61bb45414b1f962e24020b0c29902c22c7a5a6c2e90b612d2e6df8ab8845b143c03f822c95ab142445e41139822044c60745178a2e2b5258ec94312f92c564908a2080bb29cc51e880d0cd9011e023805c961b32ec66185e716292b16150822304152ac66fd8e0c83b7324c0ed8c94929332ec2a18a7d155225220eac1d505bd0e664f9839f07312986530826511d124f601080890aa51b465868c9282cb059449e469b9cf203ec73d469599262b1464a41718d3605c434a417f8022003c0bf435b8da20d6a18ac31506b51ba636886e886a30c5437442e185c20d421a3c2e1068d1c4e558871295c72ac46f34ab995623792194c32915710c361868ab8869b34241a64ab3993e2aca16dc49705b524f60f2893c8fdf1fbc5374ad795c629ba550cad714ed29e60fd8a7894b7296c53a4651829e19422bcc01f0af1294e5298a7289ab1c5c4a3866709a929ae58e8aa08137018c04d46af94d62a822bac6af0ae9239e48788e6969329b438c85e30f8211a25a3c59108b92d16039857c8c5f3044607862f10412d0e53989ab0cb6294a5a0ce0d1bda37e259fc2a905321e7259ec3e30a452cee5398a530ce628fc2d44949929215d245fca6d147a1f0445f4637947218da55fcabf16512ce63e087050f352cde67786ac963b2c7453543998732154259acded1be92ca61f1878116520b321a1c46b10ad0bb6176834296671e04339405f8ade143c02f4b318a3a179a597c60515d21472596c9211155158e48984030ac52b3e0a78ace8d5f181c28d86ae9657165c36944a58bc21292594c8030fe619ba591ca6d147a17943e788bf8cd222fa4efc9df15652aee6de8aba8aef299c01f857701920a643d14b1d963a33ba52ecbfb05d123c61cf82c487ef0fdc33e469f8a3a1a7c64a47ef8fde23c452e4b1f85860a3a58ec60b19a11a7e637869e96332c642ba462f800a18ba515ca2b14d92c6e2618e7096331844357495f9b6236cc5178abe8d732aec35c895e962b2a8428d8cee8d3f14743a9869f19252c4e683834c834339e40d08e7a8f1f27c43c74b11993a2aca4abc38d12ad24f6092893c961b0fec64a47098b8a1c22584cdbb15752c0e01f83dc9603243c1914aff934e269453487c70b3a11742b0831986321e02560c02705890e661cc89f2955b07cc0fa82b4856f0adc16f48b9921e23fa384c709117108fe560823e845708ac556822c95f714746624a7f8f8e2662308c51d0c0912f630884bc8d6729fc3594af99b26369254eca9d04812bde6fa8af59b762aec6f04aef8b221b520eec15b03b912a63c084a895db05d4575c00508e12ba66498c9503ae0b5c5624aa1998a2a82573c343198a340c550cccf0bde33645504ae59bea23d24eecd03068525c628e8cc519b10a8e15189dc83bb07744b848878f82221a571c7f5141a06aa570ce79115a39ea2dec3711cb907be11b84e68097012c05585bc820f041c0f74add81120e1a153c2a70816277230fc0ad052e187a56dc2bb02bf17840af4ad98f8e17e4585879e95af146456ac5090a012b4e35886b28e0f1c1c38482ba959f05241f185db098d023e0478a6884c333941308ce68c6f1f2431b44fd8b3a13f2566cdb10fc31f846d947b392621eca309c31b059a16443094acb9002223443944f7900613da480c8dd12012b265138a828ddf32043774ac787c62342377c94f0ddd24d62cd81548ddf14744598752826724d431b41218266048231eca710fe618f22abc6ef0aad2b1637786f705992b0e09282288e971fac3a54425906a1484315417599ca09b46734159824a1092021c15902ea1b5a018c031008503ce1bc80f2957f22341664a91924224124a8c80d1262179451e88ca8d7b1af425e476d896623a23a9ca9117aa1d4a39dc76d0e750d4e5ea8a9106a5) (q (ReplayFast.packedGroup 6 0x37e426287271c1a254c4cd873100d239c474085d109420b8425e85cd1cfa39b472d88e51c1237d43f08de080131fc432c88db0bda0fa43e48009101e1e6a015c73914e214f417c82f514ce00fc3888a0d0936027c04e8001140228b45118a5105521ebc3d487e5050a244c3a4802b0f5a0aa4538885709be2b7c38880e714da0c0c5068a011186231c46483170f6e23f40d18777136209f42ad41a38cee163c095864b04e60a1c0ce82bb08fe055c397844880571fc42bd4029864629c424d82f91226243c488874914ce0d2c150855f114e299c150802700f20b14014849b07460e7c0938a71141a29540d1861b041e207c117830100561a3c3dc87cb0d82090c0a2808d0b8e282c4f4402b833e06b435187cb00560b7c4d983271501068e5338027010219643dd82a1093606b43cd87b90d2e1edc0d1860f0c46178c0278a6c914f1c9439189968abf0c24094847f045e09342af8b1d14d9207e3e089f7035a067a107c20f13e6069c4f28a6c804f299c1508095045615a40138a468f771eec3e485ec901f12c434447e18fc22c223f8c0810b8a17ec3db86a514d11cbe0a286d88ab7287c1f142858ab6139c39788a7050a19da3f2c5ed15091e1e388861b12f60aa44ac4777934a26cc53984ad08a51ce65338017002a0f3450883228d5b12bc462464d8cca207a31dc2a10aa2013c09485448b7f1c6c4b78b6e8b4f209c45741bd837a29da2acc2a913c5150e53a853d107d1506533840303bd1496661871d19be2102248ca7313a62d4a23ac3410baa32245888cc50a8229ac16d44579d021744460442b8e1e188a214ca6917f622a44a74425801a0e5c03b864c883f29dc5188632876329dc29e87f08717299c03f82a113c50e0e5f48a6714d22fec4548948861304a455281a685db244431d42e783d229b40f581f10eed0b6e1a085d519122c442d8851d161a32ec2a182ed15521ab2153c49b116d09460f581f1035908460be861e83871e6424d849080a30ccc02841bd8a420cd2051ca77141a028a07ac82711cd028e3a68626805f02ac017409b924a03d2043ca710fe629ea028ca67010e29a40258a71038629dc506849f06b229cc5368143058e0144216842b085218ac212857f04220ad2028ca71038629dc506835914da127c539814314ce021c534804b014612dc15380511242026c49086168137245c489890280a3026c53b8a71138a0e0c4718050813706f4125824f04a209342a8838701820c242fa852516f6026c16d41bd94e229dc506835914da0b1c494862b0c5206f4392899684230ec411e408794ce29c40e18a77141a028c24f835914e629b40a182e704d624944848903080a245c1c5842d08ea10ac2148627084a0d8c2fa81eb006a0e3415a85510faa2634122808d010e1f2c1c3889b0c420b640ab83e3042211aa1c5c4b71189084610888d085cf29c40e18a77141a2494173842d0c4e1c8c392836a85cf09ac53881c314ee28341ac8a6d0146299c4928903080a245c24f8a73096e1f944938485054e05cc17383090616154415a85a705a21c8c1b542e7896e282c2ac42a794ee07ac2bf86290616107a114c4c50e29086e29a82a6838712dc0e18adf1189070e25b8a5882f30e341c9845681f728e409940f59136086a04cc53d0f3d01465388a77141a0d645368a69058e0144487849f14e6050c3fa84b70ab2203c18583090f0e11ac15d838b12760b4404782e702f2023404481c30b7e03ec04c802b077e08a407a45a794ee18a40d687cb125115661ac8a6d14e629dc181841f084a18a4392874c8a97227415a451f94e2193c4d585a685ff29c42ac8a1505fd13de2e4873888af092453040f5854a03d2207c51f081e115a21cc8750dbd0f2651e890087670f8c27b82cc81470ccc051404f8aa2013c162438394e22714324894d0871028e34080a286b329dc38d89bc8147028c53342fd81ae2dfa17dc2c70791028e5bb80a3093e29c2051ca2516ee29dc5398143170a29a4163804b05f610b405189ad122a29c40458a0d0afe109411e42fb924212dc5bb8a25170a2df453b8a69009629c45068b8111fa2e0c17d8a771206101453884b714d2012c5068b8106b20bf4391872506d50bf61638a770c52152c49485fb00e62e1a17dc48b02e605e4152808b168a0e0c1d982fd05f52e1e1078782970b2ddc53b8a71141a2e1421686270e461c945b64b85896e23125c1ca7714e2283404e841f0c521c8c3928a88935b028c4d64b8194ee07ac2bf8629013a107a5bfc0af0c8d270653b871113812bde4728af71c11127e24f8a7696fb035c0578b7b94e6050c2274a2596ee29dc5368a350e3618a45068a70934f0e3c1b242ff94e20bfc4d385588c6b18d4512425584aa23a25b6c92b151223f242bc71110ad09be544831e84d7249430b417982f22db2124c26f04d60b1209bc1370491145e2138516961f29b41638b74827f07cc09f48839d12174233fc67b0cfe2c3c5364643910639e2027c079009d15665388643138629c43218a190ab12de62f088ca96ef0ccc5bb8adf096e296218cc9a5134e0c6252cc16314b12dde1998b76876b1e840c281a485fb0bf41da4b77896e23125baca6d0a42050c11e463194e222841f1864f0c6124e653685211271172e3d68a630f39125e66185cb13b90a9e24b82a696e7173c30a8b1096e3) (ReplayFast.packedGroup 6 0x1a0c0c585fc8dcb29a449585608c6b0d2c31a43e18c160f84536800304ba0b122c8c5910dca0f1a3c9c5dd11ba235233aca73147a203433a478783d21512016c5e5147a00b2312ca690bca24943e186248eef020431146798576201433c45298a52000c08b477382c62a5a142c3e30ffe0a123a0c74d13411ce624d873888d306c451a84c083b329b423485dd147a19a40ec815b059a1e0440189a28e730ccc45a409580fe0252397c4a7096a2a02393c833104e1bee24d803f01850f6e32c8081018d0e2604685e504810e16096811d132d014e02987d4847f08fc11e415590e221f40aa839507b503c61c4838501e11abe2ee88dd146a2c7c4bb46ad852a1e4a33dca75095e109c24644178b3a274c20b45a79256169a26fc52109bd02be53383bf015e0b122e9c147026204ac4f48a708a4f17042e9862283ff07f40ff86188363149c51f8a72832b06c40ca867a8caf195c17c83628d5700dc4ac46a38a3620f4536464d854a299a194c32919260c341878c6f157a325231cc7e514dd137e26f8a768c6f04b43264631913e18c2143c819050d18865b28a688c071ab453a403d804200f2212c1f508490ac64a282b08a2f145c53b45d196e229a2203ca5914e90aae20382aa8b8f2d5c53b45bf93a218da260ca7709821a4a2d9c60314d9163e4ff8a7685c70ebc171406f815201ba117c22f14e9088e3b982228b1b079c5a24585867e227208bc1171c0115ee5b989de803b007400c81d68af3008c00f81d68abf00fc3ad44d194ea134455b848e89bb29dc53a888d0c4e29cc21684dc8327064c537455b947a21fa2a5c2d90a5114b650a8a19150513c643a831c89bf20d449d8b250c65134e44d82cc894305f4268447f911a29da193c833064d11d6419893288a71a142e5444f85ea1e62175ca7308a62ad422741179c06045c175446794d2165c2c243db8d560d920c9c2f507b506460c98191018d0bbe17a82ee887f126c1b3425b877e096c45e4437925623f220ac79f16161e6a1fbc1eb0e361c441188a6c87471884082862c873f126c581439b94ee0d661ac8b2512290e663888a0f0c710dae506862682e729d40b9843509090b8e03a82e280fb01f4115434b938e29c2193ca75093a121a192c589141e13ea184cb110c2a277a183c82707ed0c0e25184ab11790c0614b850f03e2276204ac1f10a1e0252158c7e913290abe53989d30cd90a1e23a89dc850b248426c4137924210fa073ca890bd5033e17b836c80cb093409b4063880a0c8a02bc651059900f600c80570aa500b64928414800f001c53840278bea299a004c24d049e0e641cd83a30589001e013800909de13c429e8a67071629bc016806509a613c4003807912fd00b6152802d14ce00fc41983cd01ce1d92016c02d0f320b445a285bf14d900b6533802700120a94533803f093613c403284d305420c24032806314ce00fc24d802d054213c42698a03058a030c2028322805b019453382a1004e002427784d309e2006400e8007005a0a940b683390061009e03180650012134c278853d14d2033c23f847d050a0064003832314ce00f400e801b0032126c2028365024e009c34b807312560ad447e82cf105e11ac3e381ac850b0c8c53480cf08fa11fc031849b00ca134c2788405050a030c1b28a67004e0a8403c830905890a1601f8a66819f242429e8adf019d09f624d801900362a32139c0850d49033e419882f106211ac34486a480cf01fc4bf825e80c7209c13984f109a6019453382a100fe025411684ef11fe0c1c0338063019e12e4534427394de243c23341a385422762057c07b0be10196490853d0e2209f429e832303461c440578741050a248429e827306461014533803f0e2202bc3a0800909be13c455382a5055a0dac06280070642020402d80650a722632142c40514ce00fc24d8711055a0cec3dc80c3104909f653486a5017616745b24273815e14f4388868b0f35068e4908616815f248430b8a67007e00243e38a690f962c1c3e08273054a0c8c20288e10f8e29a43e087cb064610145338711015e29cc04f8a70815f00fc24d81a30e22137c27885350a6e2b7c538858d013e0efc08080af018611f4229427394da299c38884df09e2001c19180fd01121014121823d00b601942f883250df5033e1df8009000e0b1415280ce84bf18642a5422f896e0ccc46240858d1e122a037c08500dd068e0d1883316b1083e5058b6e8347299c10781a31055083e5378a6714220c8a0d1ca6709de134c58a840300fe0f6a073c405086d027e507896c805715e412b825f150100260048a6f005601fc533402b801229bc27784d300560bd4537402b87b6100c53340298f6e1a92004c00109a6137c278853d0a6a14dc56f8739013a027c17a82f100521ce45388a0d05e20bd404f82f9000214f470a8adf0e22299c01f8ded10ae29cc015894d13de3a24356861b05521ebc3d48323122600245f48341000225ec4ef8c6f0e22186c3d487af0552320453888571cd21824533803f141a39546eb849b1226243c3a48d890fe2196446f88d915d2039c34687b70d1e2b6c4b0878712ca29a45368843024d039e67d83410baa0c3466485b10a3a331466f852d1626250400586c906a2190c15882af0e221a9459c8a6917f629b466888a90d5e15d44ee8d930bd216cc6d58ab90de2))) (q (ReplayFast.packedGroup 6 0x1b8a4ecc2e90ba921a61a085d5061221a45f4899890d31c4443449d182ee0a5c29e80b30d0d1b8e3c68a790dc617524e3ccc9198a09c2273ccbb0e0a1eb427349c599f60d444d28969197526f65368cd10a3622324d9ca6d199e182c44649ad81fa01ec06845d9964e320464485d914f2333c66e49a599a229b4005851b0d9526860058cc90d9126665348bfb115205ba1d9cacf076526560e3819e849336c46d983a1073a092220bc68b082d17e634585f8882f1f1c20b496b9b3a369435c47a789361e9a212c9d312d5004e009842491030574440497f93a6285c18d82cc92ef200c15a41a380fe143c0f9897e8073068c1508129058a0efc01c44a593a62d5215ec7cb057a06b2085c10b01fa1292484c2f709362bca300c90914ed033653382a5077e01ec066415d82ba21c22e4c5c90ed22374300496f94da1c143e1878492db324c64a801d0dee2b8235cc6b9161113ae2758a72894329d429e84a08a0b143c19a8007084e1412108c53d04211ac65848abb15261ac2480c90114dd142e53789011559064e285819292af29a42ef869e92ab0a542c1457b94ba15ea1ccca31073119ee53a81630cf5247e533807f08060a5c48f4159886a05624a6c2a1046112962528a688adb01fc2b64949942e2bf44b5493f85c61592493c1b1146213023b8c0b30f35094e3b8825314d9245e53a8333102d242621385028f9b02843cc40fb939e1f3407d445780d2115a099c7c714722744099456b94da14842b5478782521e1a480c4031005239e0f48b0e91a303fc01cc03901a122ee0f6806c826f167409b48b181fa22c2420c46b0051206615280d08f4f1e64244478d99021854461473f8a4a2c4a37fc71d1082337430f8cce89ff126c139433589fe2b7c19a422f94ea206456f822e88ab023422a46f1894612ac54046ef941a29c2302c6ef0c09152e54489d3101a24843c68678822f152c08b444f88060b8c22787d6886320344e988aa826b203409a413f886204fa28ec6f10dfe2a4c6d4435392aa29a2000c8e70fee00045fd82e913be31bc3d38353039a0d2428e435380022fec17489df0f4e299c4548352869f29cc51e8b51069d00060008a7303d607a43f1462d8b3a274c34587b7067f24ac4038a8910e10cf64e9893e800300040f48a6c8003000453a816b0d1e1f040f5879a85130d042d840018682000209bc9310c5900064ef87a7122e00045fd8a6711520d4a000c9df0f4e31bc48b8c810b621474423801d11a2239c49389091202000419e8948800329d419f8a7500020a2447c40018f8207ac39f8a4314ce04dc152800115b609ac525885714dd04de3d082a9148616742bc8c93026e209c5448709093615045374137826e22ec014433f866e0ce4556433d94ea0cf419f8aac929329d42568914924f003c00b8aac922f240453a84af122a29d419c8a75066e2ab2484c909120229d455684b1066e245653a849b09152426258890112120ce453a490994ea126c245490194e229d4213849111cf07a453648e394562772468ccbb03e207a46618cfb14da333c66c89dd15da33ba461cc8916211e9e0f881e919f62b9a2a0ca67007e100c2a08126883f250c20f44e78f821e9a1edca6f09ce244c1ed48c18faa2a7245dc7e70102060c49282a914ce0e8c2c048b794ce0e8c06548b594622802457c4b1095e1a0436b48a785660b04540489f93ce29c244ec4b114b5226e258899889eb1f1c27a489792422014465488d99ba33ca442ca7703f6140a226ca690f9e113243fcc93192a1bcc37c8a8288731a0421c487b8162159c1e6885785ea1f5a41fc8330666247241ec911121611ca41ac4051205207e40f8a74904b1e044d14819903229d240fc33314bd206625b8333080d10f621684b1087a19ca18cca690f020c645a3480f8982288453747ff94d205342c9845d10e50a3653489250f8e2da434f859d106220bc2f08621082e0aea059c28d016629d419d883e8adf15bc24d827d12ae0b123c6c59b02a91d8e3fb80ad14cd05760ae887a813729a43e185e501350d3e166834f0bba1d8a0e8ca6d0f8617940e8465b928e24844068b790f122a24557452f8f862212281ca770a421302158c13d0f1902de32d8502816729d40598433086a159c53340b5857614bc15840b394ee02d45348a75085a299c05980b11376282c05d8a7308d6107a05aca75085a02dc05a8565137629dc53987ff083e1c944cb480394de01fc28781928fff29dc391841e8b7710b453b841f0b751076126841c8fe3167454a47e9896212323bcc10b00f6031239cc4b109a11cbe19987a488bf1f2c15e879a88b3109c39c41018202116422f88bc808728cc021426794d21f1c34f4265951224844384261992a324c6728ce704c21de41fd42498492099c12482650e5d099e3978267058911762b0845d02f60b32355c3e114f916ee3be8a7287c309841f0457f906617aa295c7a50d49115e738873308ad0a0e438828310f100de2028322805f07ac0f281e70a561a94340868f0c360aa424d83cd005e24943e3800100521f9c2f0808114ce15a42ce83a2805f15fc01b86a50c361a3c3e38a670b7600bc2b4810b153114ae20289251205038621689430a5500de01b86ab024e067a017c2a9006e299c152802f01c216023f2c53d03591f863e088ba8f7705b419c88968317) (q (ReplayFast.packedGroup 6 0x1b0c10c43a1924222021cecb31149a1c5c148c51b1281086647285291c11081e58881cc83f318440e64093873e024c1054157864610145808a6709362a5c01f819f025217ec03c812680b729d44a18a7700b61b640fc8157133202344c4898b130e260c103894314ee055c4cc808d0432248441888fc843322ac3c44207965a18643c48a6d030a15cc01b852103d227c410389210c2e126c29e861b05520c8c29b853511be1d245338009108600fc48d8127138e1ee40cf4207871629ba02dc1f91312260c02d8b2d0f11016e0ab8999128629dc103805b03d22d2202dc21919f6016c65d86c703f236740ab8e151332023474489431d6629dc2168c8106521b2449085e31692178466889bd0a42140c28d8bfb162614044078a6f1bae395441c835b1b1218246618a650e7e33642628a4d1b2236943f8871f12a637b46fc8e0d133601a439d88e51c1237d46f08b091b6236cc1d083a5074e0e7426682cb0aa508660fc8a75128629dc4c4898303e22cb44c3878910d629dc09a853d05a2109c04685e10bc629a415f856b1045016e02d89990dd6055c4a18207811a29dc2f18a6d03d22c3a02dc6eb128629dc21688e714da148402d82070c7e07a4260420791ce10b402d86d9128629dc53685210dd60b440ab8a751136126c2438a6714ee113c537864501420fb202dc94314ee239c536852104322664375818505a21b640ab8a75085a0c8c30d8a67080a0aa43d6820709da1ec43eb849b007e02842fd8799122a25944ac8445024e016c4c64207843233ec47389990dd6250c53b8be90baa320464481850c361eb46378289156626cc589831502ae299c45487a903f20c8c148840519a229b436c8d9d1c2a3a2453a8eb31312261c4c18ded0cb615cc49085d70b7e25745fd85330c2e1c9c6c4849b007e1cfc5328365098a287c103844f14de182455f88df11b6395438a883712d622a43a98cc513ba0a1c2f7884303ad25ae56689530aea36445a58ad312d637e44ed420793321bac10c81850c360aa43d68a6714ea250c53b88e714da148421682070415276e6f189da938b29bc50e865891cf26642f186ea843308644cc85e30dd508664a18a7714ea14f44cc8157011a10b45368521057e07ec12182190a011bae0fc898913062cb43c446d99066248447e46198bc62cb43c441ff94ea12bc0b941f983f229d4256842d09a20ccc53a41f983f2251c13741f993321bac4a18a7703d2250c53b8a75133202340ab82d10a7a0614473879b0e9e07fc3ce81f91316261c4c1842d161e1f2430c87b114ce15cc191895d10ca08ec14886d90a9a29bc22746eb8bc629b22a6c8db0dd6153230cca7514ee0234168853d030a1e6c0ff84ad0916126a0ffc7cb0c321f0453681ff0ad5239e4738833124223f2473ca75095a10b434448ab8bc6239c53641579312261c53481570b621e220abca691312251c4c189c51306262c5348a751286279c4c488ab133210b40ab49c59256277a23cc68d1655055e53b8af114ea0ccc4f4847911fa055c4e249e994ea0ccc48a49e794d226645788983131229d453488ab128e10b44ef833309a1277e08e8a89155522ae256892b11552746059828e938f1a043cf86990db5271653a882d02c61f1c04286d293671b8c38e49a58572095c0448242910b29dc29e888493431a3456c45058a4207a42824999930e04d24aec92111f9195612986549283333c308489b913629d22feca6d0f8217f244dc49b16c521ae53685e3026921a666c826c85d30ba45888ab313d62d3241cc9d919122acc3c68c6f16991ffe2e78afb0c2a31ba189c6c706250c5633c86e30d921c7418a416f93b205ba3f8cdc115711e9e6e08ae28e273704389451d92ba14723b1c95d1b551cfe4a0851c8e3325046d5434d99e20d3238bccf113b90ca61948cc68dff0ca4664400b8652002a186c30d198d1b8e1868cc88cf30c3400545e78ea6179a2e7c75319890d061a085ce8bab0d042ea42e985d2173a0eec1dd14e518d631a8a708c6f1e9c53a433f828e0cfa317c14b0ffd177e38c871716a9176654486788ba7051c31b415982ce05622e4c4af1135107e20f8a7686d70dac53b441d883a29b2142c15305090cd62ee85c885630cd453b40b7928e02da0f2c1e5056116c64928b7889cf023409a40438ac2010a1acc7f114d10c4e364831286a30c246c48827063d0c56589831486271cfc18a4309861231bc187830d0ba60c24637830f061a139c37485d90612139c1a886e914ea0c4c1a089de862733ec0b5829906b231bc187830d1992271c4d986ff06822fa418985b119021d8c52b45d99976331c292834113bd174e4d286e90e3a31bc187830d19920d044ef435994ea33ec538853d06b229da273c30918de0c3c18689a10682277a184c309061a0d042ea430980160c2465d89c509ce29b44d286e9137a33244348a770dc629d2184ccc70d920d44374852519f626f418489bd19f629d43178bf90bb20d042ea430994ea29dc38d8297061229dc38d8bfb17f21f0c49580ad106a153c01f8a6f11c210dc2ce83a31062177c0518a7086130ba42ea83090f1a1f043408177007e126c5f4899902de24ac41c88a9106a255c21b8b6d10621c9c33185d3038a069a317ca750dc6333c66e8cf30d9e26f443582e90baa0c242ec8a690c5e2fa40b746e393a2) (ReplayFast.packedGroup 6 0x10f42f58a69093600fc0b1880d124220cc54480b9105610fc3ee85cd13aa178450d82f9159621cc3708056817329a424d8163101a24844198a89087e1f742e685e110e6069444988910ce500f624d81631242246c53b803d095e109c2fb403d8936058c490891b14ee00f44b0826f0cce0174258883b106623f201ece670c12009c637830f039a246c7598a770a9236241848e1514da0d04371871d007a375c05c8a7919f62c4c16a826f1d12057c1a4877b1caa115a05cca1d0936058c490891b14ee29a407d815f0afe2db44818a110e1a251c325890b12220be405c853d0ec212ec33b40b9901a248421e87dd0cee1cb4439403d943a248448d8a77007a29a407d815f0afe2db4481872b14221c344a3864b121624444528677078a0f4c29184bb056207ec3b0403d809624f40b98642804f009c386870f04dd009e4ae803d1066246c53b80270a7a194c50e80b90d2200dc12c87d681731eb43ce403d807a28f426a8a890bc604d201ec833105e29bc48d8a77007a29b417187ad004e1dd40258adf03d202e409e811f0426263412381b109cd02e65378403072e25da01ec91b14ee009c29e80b915be14d429b8a690ef21f943b084530fce0c8c04082d10f9629b453784030ca620344908a7703d21cdc28784e30b6208ec0d882b109f2091401a826914de18d417c83d906d203741f8803d01f20434162426986c60be41d2889f137e0a6a122c3ad14da07a41cb8783027a084c122425985f2227a0b9c1fd127d009e013891b14ee17cc0b14027901a24842b580270e1a1c3c54489d310e1009e2b589210afa15ac406892106ce00fc0b1856b0f5a2034490891b14ee170c0b9849b02c615ac329880d1242246c53b8833106211d43ee85cd078221cc013804b058e1552013c5c3143a126c32987ad124229a407d8adb1686117413487bd05fe0be441580271422225427b8abe82e71f6c43c88710506241c0b98407090a273c202825912220cdc19c83cd0ed60b443ae86850f46135c152876489af1f2c2168921123629dc53487bd09ae17b44a2436794de0d9c4e988708afb29b42be8a6f071617422bec4d512c209ba1b3c49b007e058c2b5880d1242246c53b883308ea1f742e68367105624f443988911596224c17c8a69074a19cc0d2845d0bc22d0c5444555905e10b42b282d115121a143208667028a10cc2b2876b011601cc11e84e10af9135e14d84d684d329a413485ab0bb61552339ca690f7a1cb414d867288af37b422b486190e62c8443b4857850e364242ac08d04cd1fa65f484288ef31c143e187e48e0702042ac42ab89320aaa37ecb4f0c35190e1718403079a215c15a43878cbe10e212ac255070d170637e87030b8114a632185291505115e28e86cd098a115a366cd9d16c2137235ccd931b4a1ae2336cce704a63392011c0230042293a0a4c1490296257a0a8c15102a6257a2ebc0190036293a2b5c43d14ea058a1ccca7712860e6226ecb4b0bfe111221ec43d14ee283c38884dd10660c7a16ec2dd136215aa2e0ca0703ad10f621e81e90b81142e53781f3072e142a2e0ca7502c629b42f984908857175c2e0842a897f1da425f459b8ef2299a21ec595087a29d436685c30b3619b4216842711562b3c32583c1059a2d0c430831e8cdb166c2bf89328b371b3421e8a6714d229d402585c30cda1594168859a8cdb19b44908a6d14ea24cc23a8907080a24fc19b8a67007e29a41e682a50ec919b63368490896f29d419984b68d9b29d453985f302c519b653a85f302c510f621e8a6f0b260e2c534443d94de299c53a849b02c617cc42a843d0b3a29a4171804b0aca1fa440689270d9a19b221eca6f131229d40b1849b10aa25bc3c0843c93130e2c534443d94da203451e857f087a1dba42aca7514e617cc0b1475d81661d72429ca3d0bc604d216fcdb3145e214c42a8ac684af095c16f498796621d4a4c1c6b11bc1081e644820692d70b8c12f477b99a21dec53649458826148c2d4493f824a047a21ec43d0911166e2cd8b5c896f12dc53a493d809624fa494c0b3051d246e388809e85370a6c56448e796121e9a472c0b30f390f8623d83e0888b364422248ab8b322b6a3bdcafb0ef5221e57d8b3090d329cc4148b328ec7330c43444b7896e101a222c7630889220653a89bb0c0517ce53a84270be520b6257882c8b9b10b449944bd897a3a242e6483b8fba2b7c24544f794de20ec27b486b94da1544494483994da006449e43538f8e0d4a359ca67007e126c37d8ac106c912a621384a914e10f861f086b2901f29b4668851b1631201e38e852512d232ea24bc51b092d1bb630a8afb0c2a33ec3a089690dda33443bdccd90ea7146c52644579bf21c7c70689531336115a3a0ccbb07391cee1bb808e82bb201c0ae46a980fe1aa217dc2fb14d91c663e587c104851bae3a08a7680a7018402946d99b221c622e9c131025a1e242e9467f94e2251433b465b86aa1cc231fc681110d156e498855a8bd3364c2f446198272051c4cb45ef8ef629da2b5c9af0599010e534859d00860d4a0e4c16309360722294ce79136e39ea266c3410f1a31ba03ec24f00f9113e6408838888b2d2c3f88a931b490fb60b58295051d0e9e3e386810c250e9653886531436270c44f41a98ca629c20c3c187035219fa1a0c34116222acc4f582888433))))) (q (q (q (ReplayFast.packedGroup 6 0x1a04043861284d3126c01f8299004e24bc2c1812b078209a23e1c49114d91e9e03a831101b20342399c9211025192e57a81510c95011e07f804681bb0374399404780760e4c023460794d22fec45486068f270bfc390872b0a9239a4424467d929227f22a3c3cd024d130e534859d125620cc41f867d100211721f0cdd7088a219c6eb8a6f103a0f8426185468f0712e453447799242209c48789068ed329dc21388848ecf2fec2278c8108521d862d888b312e11d76534892b16cd1aa616a86a8869f056c1a7475b90a2111a1f4c3e913f9135e57a84d70e7910ee2ce85bc87f319a451a8921070a274c4068853084a0fe421d475190a61d423a9c60915611d461c283f88e9f20cc47e430b8616097a339c29502d627422adc4630ab5178e6ce8b610bfd0d8e231872106c6178a12ecb1304b9192e3258af50ce629f23a5c72b1caa2122254ce55095110f66fa843d133616d447a846316360cfa37fc86f10ca24121a6ca8b0e410976366825d06990cf6384862d067916863e089d30b41002e194800a89cf139c37f4741840e1bfa265c5b5151601a4265447b88f62bda38bc8870ea6250438b41758046175c0ba45bf924616fa21dc43b13451c7e20b8ada81e302340784431924210c22ffcd9d0e3e1c542ff88668d63367457c86b0889b1134534473d8bd2260a39bc60904e105760ae82cc83130624469470790fe23cc34a464b9b3a192a10cca8b0e6a0d2c17082ff0e421cac73d885f04322122355c3331229135e01181510d550cfe390833f09ad132e390833f09951ac647385ff0d611b2636485ff0e0d1cce35b8a488e5b15440048a8e8ab71c8419f855a8cdf212439543f19bda0fc20b7c7f3136a19ba066ccbb02dd003e00f800f0199139e2ea84e70999081e22789d9040d1cae741888286c73a041b1433f9d020cfa390ce8111051c4e72e8e6c86973a241a543679d120d9a197ce89065d0fc638983f0898b13141f84715962e1c5238fc7130e291c7658b871e84e31c4c38f411f823e09c2385cafb04e11ac635887a68e0f1ac46f146c99612378a130c70704c1125624a8a7482df1c1c0b7461d83c61872361c7070d85195e21386c881bf037c32b42a78a7a0a9a297ca3d0a5d1a46256869083f307e43024707821a1ffa1adc35b09750c4e589831309751bf63cc89148def248454488fc8743248440a8a6d07420b3440287070b650a9e21382a68b4b324c64a81db0b491b8e38c88c08a3329d424d879902e50cae28c832a889b165c22645f394ee284c38585f28caf195c32c46cb905e1d2a33ccae915d5037673c8e7b10be0372086c10d099909a6134867905990a9e19982a68cdb19b42ba46c98efa29da12ec25d14991b0e3a081cc8c6729dc36186328d8b1b14310458f94ee28c44a18a0d0b1d1b1e04683bb076d1b0e59286288a33146456946bf96961114011815115d21dea35ec5d506821b8c08f8271162611145a5866d050d16c608f8cd88a5f1c143b386610a5d09864c3861504c231bc2d845b394da17743b485b28a33008c57445078a0e146415846bb966a10f235cc0b314ad074e5368a730f8219a44e981d28d53170c252461d852a02cc30e46918962202a2e0c9190b81106620c85ec8b831a8c2e046798dee2bba1ceccbb099a330c6408c6f05120e72339c023165d168653485a112ae18b20ecc4910f82016c2e185df03b119b6011815115d1137620b8b6c869b36745898a6509ba2d2c526866d08f50a4613682910699192e35c8de08b7b274c44744578b7a115a24ac4950de21232320c43302f905be1ce8641130e22cc0b7464380d21cd42a48e688c831d4c1ce463595120e82311c66913a616743e784468bef16545b5439d999e33645368a4d119e0e72266c5d5099917ce53b8a350c51133e01f84ce8bcf1bfc38e45e386a60b822e7ca6917f622a40b745bb90ae36922b5ca3d0ad516c60b78a4c8b57238448689728afb0e3c200836c82ef05dc2f9456b901a24843c9455b85fe0b822aac74f0ea2232a2a6ca7714462702013c02714e113de406855a89cf073446144d785fe0b82265c2ff068d130e6fa814915e904360e6810c897f24c442d84ca88a7396c22944bb9b3a1c042ff873e86df38241b744a98d7639fa231c4c30e65115e2618e7280d301a4399445380d239ca21ecdfb1c1d0fc66fc872087c337e470743a58d8e1b2a1b4c6790d91002e00586c886cf3ac439e43639d621afa1a9ceb10d790d2e759873c867f3acc35f42ff9d661af2155c0810c45033600880cc850b10b4254428391ae1532124c5d7049109a625f8a6c84b320b453a424786a629a2122c6a914dd08fe09c833e847714d41554213847e29b20d2c9a514d905ce47b8a7482df047c2f3415983e605620a6c14d0509047e1a085ce821b05bc58840f9898a1c7a06ec46313721b0c1f040cf871a033a013c0dd14d209ac01340dd804e0e2c58a8a6e81731f0c0d6403d94d224944fd402794ea009c539803d14ee1c442dd833b0c0500f60138a73084e00f449088fc80af0d2c2454027804e246c53b822e804f246c0138a77084e00f449088fc807b20cc3014027892200f45378027093600fc0b1891b14ee29b402b804b0eb6190a02bc1630936246c53b8a6900ae2b7c29e85eb007e20cc418882f0916298c37e405794d20b5401e8a6f02c6) (q (ReplayFast.packedGroup 6 0x29bc0858a770a0a29ca085c09f14e612b453782ef06660104388877d0216001c24d868914e209cc2f78a6901c2126c01f871102ce05b432683ab167d042e04f83330e2229cc3be84ad09a1027e53a810b14e20b540ef870f14de027c53b840303f60be412242038c5a2b62100c02b053e24220efca6f0216027c0138a7712420a3417181df00821a043d6879c83bf077c415883311f9077e24d803f0082009c146840305ea1e644ae861b10660aa40ef41fb88621e242ec409f8e22042c04f8a708217042c53a41df8ab2060e4b289590305042e5398a6f0216141453b41b995b21a2c49587c70b3a1bdc09c870f0fce188438187a0832708645458e790c860cfa0c1c07b024d042e5388a7314de042c0208ad914d21c44537879d00fe1562085c403008229d44908a0b0e221a3c5838681007e126c0858a750e22195c49080070f4a20cc47e410b8dd61e84156896512b205f403d810b018905fe0bf882a8303189c4a5862082ff0bd428c410592b2049a026c50714ed010e53a84930946123a020c04300821c4404f8a70808729d424d804d14d2010c52080ad007e0a6419184050442031a021c0410e22010c3e087d0809b29d4020810502d6126c01f8299140a013449580b30afe160c4ac883502e3077c093410580820a6401f8a75093605ac0218a6f020a02b438887c10fa2160c4ac8403135a05f2082c7f7008729d45398043053200fc0b5849b02e225642c18105015a0c8c20281df02f9041653a849b007e29a4133804d125602cc21b857f011a20d410e8105024d010e5378299007e29d40b5849b02e225642c1804314ea100c01f8299015a26b40bec49b12420cec30b8126808700fc0b5849b14d202cc25c833b008505c653a8a6d008228145348a7902fa29c4536804114e6281453482bf141605c20bec04114de2814534829900fe278a0b8ca6d14261eb4388865301460c5c2e281e30d8d0576492859d13a62034544887c820b077c3ec827904ea0eda041c92b0b3a2474400808281e339e473d845b0842118411c89a6816b17d417c81aa81070ffc2de845c80eb20cc193846f046621d4196404d904e22e2021c29912b215041ee404194ea010c026876914da29dc29e804101660a6401f88f902d60ce419b8b5b068a1fda026ca7714e6010c020807514e20b5402680b314ea14f414c803f0a7e207c05a803f124a0ccc167817f0b3e0de42c38083087d02d61d485648107178405a404d8106010c53a8075009a0572041c041164629ca03aca7314ea009c02087c7008629dc2ce892b0166274c03a80830d0229cc01389d30082167411f841712561f1c5b48431101a2a2453188730a4e138c11a818081070a6401f8a79093605ac04985830ac2155c18384c30a8101d601389d3008202cc2ce87c70086100c536896f0b42188c33489370daa0e7c14c803f135a0fea020c083008229dc53a82a68083020c53480ad0086100c53b802714ea14f43b4842714da1c143e080f105a201d41018311098202340d889210bfa225c2d986630f6e2a2415d8979126a12c4020848504f6031a078c08314ea29dc29e88f90106010c53a876914da009c53b84270a7a20cc5688339066e0f340be8201090a11a4258855f14da1c142d9892103ee1f043408a1712f20e82041ca7714ea14f4539810503f6010c53482e3010601342b2892706660afc0568171075a04d407884a082e30ec453a415d94ee0b8c2b281fb0a7a084400b87ec809b01340bf410594da1244538408394e6020c16a8a708107009c534804314ee29d4041810505c601fc2878211075a064a082c92114e6274c53681f7169222fc3348675151212942ee8a8702b9020e191892114ee29d429e80ad00862294538849114da07ec15f82e30a460a5c14786410981010e53b808314ea14f453c8a69008615fc47c404394e6274c539802714ea020c53b804314f229a43e3849b007e05ac14c819d0256160c5378a71143a04142168433086a159c49281330c8a0be444f867707b6237418c828b1205041653487c714ea14f429f8543098616742ab404394ee010c08284b1103d04160218a7514ee0a9c5398a710086009c16a8a6f0d0228740418a770b8624840828a690f8e16740af8acf02660f1c54487d302e2241a082c2d51242194c3d68681143a07ec15f81050f1623f4137884f10ca0c5c21581830b5a02341dd8b2913961092082c9210d020c6c50b83e3128a15cc23b84470db6289c51c86ff0dce0f92043ca730cd20d3a021ca7514ee021c213853d008612c4242816a808724840418a77010e14845388653004e1a045378a1d14ea14f40fd8043010629dc53a8a78808729a408283590f8e057c53f849d00862a240dc8232810f29c432987ad14de287453b808303f6009c53982d5010e170c218880d051a0aec53182bf062e060c04683bb1396090c0d882ae820b29a41ac826714fe20cc2d4827f02e5021e3e087050fa1020e53a8a7102d6126c53b853d14de021c538816b093629dc29e803f053229b45378027015a07dc4b087c3084e0a9c0b9848d106612c44908907080a03240418105066a09a434586f684d326042ca83e3059a1fcc4e2408794d2021c5398173106610da043ca6d14d21c2450e8a770a7a009c3e087050b4219a416a8785066614fc44e842d060a0aec3f5865104d2) (ReplayFast.packedGroup 6 0x1f1c4928acf0452254c398834b068e0bfc3908a8b1336207404381c283f70ccc538849b14d2077e0af85c30f6e057c492802705aa274c40685c31512167438f88eb02a9070e2f38b13088a00043bd8693106e211c0d887f8837b1cfc58984910bcd06a62738c6f0c12047c0d48c6f09ce047c589844500020a1c3498837108e248459e41a99626207439f899b0452132a0c9c08f00f6010453886811242170c47e88310b9503c603d808f006203be53885c305aa10c449081030576171418b80ef10662572077c80d093600fc5388a1d13a61f5c1b280df05f2287c46483e30cbe194402d82ae811f29d453980ef095a0ccc02081a914ee109c0de8ded011e01040138c8101de0ccc53981a914ee109c256849b0d122b645fd8741089e134429a8537122a00fc03d8a711caa385445486091cd200c46eb83511b1233ec0c6818f100e2c4c39f8047020203e44a9873106960b8417f87211516266c6f6881c811f31bc0208027190203bc1998a73035229dc21384ad09361a2456c8bfb0e82134429a8537007e395470a88a90a4201ec3048e690062375c1a88d8919f62fa40c9811f16261cfc2228229103a254c4cd8a8b0e6a0d2c17082ff0e4203c415c808e837b29a43448ad8820333ec3a08807162611143768be9129d011e0238e7901e2068408082b904ad06a653980ef095a0ccc02087110efa06a4534807b01de04120d4c71109fd04160208a730e221df4509893b095a0ccc01f849b0d1209cc20a87cb011f0ccc081836506ee0df41b9808f01222b72077ca7500f60104077819d14d103be0828c6f00f622a40778a730062375c0208027190233ec5f484e7033a2fec08f8193035201040138c8100f62fa42738e1514e239540828c6f0c1222a453980ef1b3a39a40188dd706a2362467d811f16261cfc07c89530326219c6f6812a83532c4c366419d95b2268405d868b15b5064e6378041004e32045f488a914ee148467d8001050e0ac41f78c93192a076c11285090a6e078411c8ad50ad1041603d860901de36740188dd700820d446c48027190233ec4b4810517f6113c3a0880716261cfc5328e1517d210a437686bf10ce03e403d86091cd229c472a89531bda04aa099c7ad0d02248447e88e5106220bc531412b903a266c54581930e6a37d41a58af505c2175c0a482ff15c21c82082c7ad0d021f1c3cf40ef94e2010438880ef0d42041403d80ef006203ca082ca6904ce0e042f088408207244c19140f380821c4452887af0f520aa45098629093600fc490854d145a0cec41a87d70bf60be4040863901be273446388c9165a110c05140ef81e600c403d871114e61df407789211cd2013441988fc809b39540208c6f0e22001c0858bfb14d21e9432282f90f3601043d787a90552375c6c4835119f622a40138be91902139c08f8b130e7e18246ce8a650d7a03e4490803f14261f043e48cd1106a16c42fd88e30102219c52286591216236c46c87070a522b342ba8af515a62ac435b865b009903ce0208a5081df01044bd40af85ce27c2026c37f15161c8419782e1097a39f4424836f1bda1ad2018ca7500620ccc057803f087e29c41ca82d5009a29a4077870f02b903be026840300f600c4199882b015e09f40208a690f8e1f7c53882d5143a0be424d803f13421e8415687b90f5e0674484812b05ae04cc4928adb063219fa026c031066600fc21f8391071e01ec41583d5079e0f4c17a8403008216142ac8a5114ee0b8c11d876b133e013429b84cf117a00ac15c829f03f502be0578a770a0a29ca057c03114e612b419980410e221df424d827314d206a2018ca750936010401889d3007e100c057807b008203bc1ea882b10660c7a077c5590c361c34387826e815f29a43e38ad90b3a080c4d0823f15322a8c347870f076a2594156857f0b360412018ca75093600fc2018041006229a43e38ad912562a64347868b0d0223f45b688330e1e20ac34b82ad0c1e166c484403181e600c4386870f15120c7a018c07b14e629dc213804100620cdc19c876b037a0f5c2ac861a806329dc03d8a7305c6070c29b84270a4208ec01f840310561bec21f82f507a60f3c1ea8799056207f43b582a50062031c2f880af053e040c080813b08a203bc378825b0845070e53b842709f6171c1e983cd105503ce03d80410e22126c01f840301e6294415481a914d21f1c2bf8a990f7220ac2cd895907aa1aca0d4c04114a201ec2ac83d5067620aa085c57f0a5503ce020897a80f701ec53a409f887a1524538407b94de010403d81b914d1021e382852f010d01ee537809f066603cc41582f5007e10fc201810b03be29dc11d827d05c616143cc876b009a06a429b84cf053e242403d89e283530bd453b85850ed6013417185650f320e441c7823b007e0ccc0e1899f09661db41e583d1040103ce0208a6f0806027c199810b03be29dc3d681a90a6e14d456f897514d20b8c01f849b1056161421f82f507221dac3cc804d099e22f415c829f03f60224245837501e507ee24d855d04aa07520d4c04114de100c04f83330216077c53b81a90f5a1a0453882d5093620ac17c82f503f610b421a896b14d213d4387854a83f701040138a710d0229dc39c8325113e205c44d869d05a20b8c2088a690f8e24942c886d70b2e1e24551880910d1077e48d8a708217))) (q (ReplayFast.packedGroup 6 0x23d4229864306961e4c17040a195a60544195409187e21aec0de408786aa064a042c60d0e29013629b84b3081d00c601487b0805729d444d80a10fad00a60158a7500620ccc0148a7700821c44538839914e612b42f9877d14da1a2456c810514d100ae5378a7114ea00c4199802914ee01041cc8a73095a1c443be868915b200ac5344031805229dc0208a710e2200c42ce8931009a01043e3802914ee283c388879b00560602026ca6f02be0e04051403194d229d40148a7714e200ac0798a6e805700a453b803100821c4453a833b0c3620ac1e185588053013453a849b008200ac382833301de2b7c0438a6f12c202141398029095a0242042ca71010e29bc0158961004e1aa401880ef0056013453a8a6909b62b7c0424091805a29ca042c7c10e0a0ccc24d8a73095a02143b8803f006e1bec1b28577077e0dcc0484087806203bc53a8adf009a00ac19983af075a1bf42568a73010e0e2a077ca71009a00ac48b8490810f28f4534852f013500ae0158a75093600fc02683330082021c56f892515b2240c042840506f60d92043ca71005629d424d804d0666245c53981df0062013453a8333007e29bc1d783ad087e0dec31b4047878a20aa015c03114ea01345368a6901de14d429b8adf09da00ac538804714de021c53a40478082009c6408bfb008e31bc72a8a71006229d40268a6d14d203bc29a853715be13b40158dd714de38542778d8906a233ec22785e716261cfc4548cd11cd237b4304822917d2254c3b388e3088a2074095899b0bd22a2c0998574808f00c453a804d14da29a407785350a6e2b7c276802b1bae29bc70a84ef1b1201041a88cfb004e32045fd844f0bce2c4c39f88a90202011c538808714e9011e72a8a7114d229d424d803f066629cc73484ad1bda245430484c5031a063c40e8953008e06a2015c585093600fc19983af08060eb44158397087e1e641e183bd071e0e4401581210ab903be5388e5514ea0134534858500620ccc100891714e6010448d8549072e29bc3048d8906a233ec0138c8117f6113c2f38b130e7e375c6f682291c2a399c4548cd112a61cc41a582e105fe1c84545899b103a11144718be90ecd03762228867103a2bd44cd8df5038501ee6ce8d8910ce1b3440e899b1cd2082c5458e7901dd0136538804d037237b46ce8d89008233ec013896918de03745f4819d14d222a464084e717f6047c5898a6506a21cfc30489610062385427786a91cd20e2c6eb82290d7a20744cd85b51caa20744cd8a8b0256190c433834b00f60a1a06ec0dd0082009c02681b914ea0cf453984270e0a042a0b3cd9d09761c04589802315d21c2a06ec1b9009a258401380dd0d5229c206ecded14e200c40dc8041004e01344b481fd12c2083c67d8c6f17f629a44548c810e822fa408f8b131c2a18243058e5501ba06e4026896114e2083c72a860917d200c40208027009a25a470a8e6919022fec3a08a69115231bc6ce8a7506a2362467d811f16261cfc53281f702da059c1cb8dd704521af44a9818283ef0104026896914e614840188a75084e126c24380a506721dac562850081bb333c0fb8dd71b1201041a8873f004e32045fd8b4d089e29a44548d9d19f61d8452685e312a60f844cd80dc83fb0f143224183903a266c545864306960b8417f87211cf225b42dd820a826725b4077c643030501360268203037203bc53a404d94e201040dc819d009902be57a866d130501361018dd71b1201041a88cfb004e32045fd844f0bce2c4c39f81b90c12367453280af18de2d3435f80f914d201344548cd117d21d9c4718e55026503766c48d9d10ce39a40208027190233ec545864306960b8417f872112da181c26b80dc838723d40e141339b1236744338e151cd2375c4a98ded025502be534813300821eb40268d9d1b1233ec0138c8117f6113c2f38b1314ca0d4439f88a9037218245368a730a4239a41018dd719a238545f484290ece238c35f886701f237b40fe8af51b6236cc15080af13da168a026c92114da29cc53a84271cd2080c0dc804112f62944026883311f9064e398837f0325084645787fc81bb39a45398d9d1b122a2c39a834b05c20bfc39080dd0e55082e7348a73103a266c545873506960b8417f87210e5639ec42f884908ca11ea101c03103720f1432241b994de01040dc8a6f071629a2100ca75086a15c20fecab1133616d472a812a80f725b403d41fb999e29b457a89830046054433c41c38b6a2c6c2318182837b254c0d4c99b0e62064e5458183869601ea078c921120d00c60188833063d023e197808e8063060c0188a6d032603c43fb4193806229bc536870900821c142fc8b6c830700c45368a6901e229bc53a804112d200fc3e08705055a27941058103044217ea078ca750936100c0208969007e1f0438282ad0f4227940c189e2811f12f41704031806229d203dc72105fe0b82018c08f00f629c424d80f10666077c047807b14e2163c0188adf01e2021e1998323010e1d241bd8688810f010416a86f70646105418b87490f9602341be873a8063023c03d80f103f603c4047807b14e2163c2c280310b1a1592018c0f1011e01ec0208a710b1e38540c988a90666205c72a80311bae0d446c4802719f61ce43978be9190213340de8c6f0512399c2c7891b0a9218246f681a917f6) (q (ReplayFast.packedGroup 6 0x1d343db84f30c9201d2093c09314da29c40ac82d1041d024e199827704fe0a043e58007030613a425b8a7114e628340938a6d057e29a4492826b14ce22d451888350f2a05040498a3114d229c42c881ed07c60b342ed846702f9024e1cf8093093600fc0b8417d91aa20241a14127941a28d438d81831401015602a88028247048c0f481eb083e29cc53381e7063e20cc02588808247078c53489250c2e00ba08fc9c90f5504065368a6903a2026a02ec05d147a080a07fc6cb08d503f63a287471195038607f896281af0a8409483f70a22089a027c55105421e1c02740d180fa15ba067c499054502d62e18385068502c600c801f0042013a053c11f007e27d204eca6917f622a4086406194de0e5c480403394ce29d40e6861500660184538805902b101864238837046a325464986f30df229dc01f8323124215e46498913121624440be844105ae1fe202cc16b05a229c424d803f05e60c7c29e8833043a20bc5448a5f14e612c420b85d30bbe29a453c8a6c806700cc1108a70806700cc11a88470af2324c02c853d14e219cc3e58061013a016429e816b066613a4539823500b218540b5833300c220dc423803f0476077c56782cc813b29a453c8a6d054e29cc334809d14f229b45398669008229c411a8295106e211c00e890f0fea048c47f85310b6e062c2fe82230da20b34046822d01fa1fbc053409d893600fc199823b113a13ac16b8195030e158c093406180b229c429e803302d608d464a8c930de61be441b884708b229cc03083b314d1018650a8a1914f20fa4536405994e208d40198a7702d62834315842d0b5e29cc25686aa806718540b58041046a0a544238579003a126c01f818f06660bcc53880330c2a05ac14a8333007e010411a8579003a027402c8615093605ac0c7833314e2018411a81db192a324c0f08021071a0fec05885890dde29dc05a83570c8902d62fa895b01ae02d42598a5e816b102c20081b10472108c4f98a3d14d902c61c6891314e2126c19980b10fea06aa058c5f505f206aa04ecae901a229dc0f8823b03be16240278a3d14d900ce53982a7095a29dc0708a0d146a089453681ef016a1d7c3eb86fb0aba0be4574804f00f219dc1e988ad046e0f6c01980b10ace26ec04e40b5846a0ccc30a816b052a29c4506849b01c200fc17980410af2007408081ef14e208d45068333007e126c64a8c9300420e3406780b507f50406574804f02020f4c28a85130afa08ca04ec09d05d507be11a83330c2a05ac5388a0d0936038401f82f3106e211c489840302020b34574838d0169040653887f303de19da05acad70169016630a849b02d6063c1998a7100c200fc1798235192a324c02c80210df60fec11f861502d6063c1998059093600fc1c6836d05e2159c11a8a710df61fd464a8c9300420fec00280610a7a1ab43e58749035618540b5818f0ace08d453887f506662a5c01f8a1904a60204039866b04be1204080859f05261582129c191192508fe53b8943141a1d7c56b410182021c1a02cc61502d60a5401f8041046a075c574807901a229dc11d81df03e2162402c80c481a329c44a18a0d03bd018601f8235052a20dc4238403019e075c16b8abf080601fc020836d09060f4c2b380d100c2259c24f423b885a150a110c1f1044229da11aca6f14ce100c5378a6700fe18546498a7502d608ec5378a67052a01fc11a80c714ce00fa11dc18f152e21ec0c84235815a1e0a119c295192a324c0f085a5114e14ec494422183d6078c110863281a7034c122422594ee07ac0f1858b044328d4536421996921eda0acc15914cd080e42986610cce18d20bbc4b10909056653a8177044229d40bb8159199e29e20acca7502ee2c9c0ab820314de14f43e0814d0922109c31f822514ea05dc0208b270922109c0ab820314de1a0429e87c1029a086458a8d89061218246f68dd71976320419488a91c2a1a8c35784cd111a1fec5f4826d08e23954114895300f62cdc302816b0936208c5fd848d02b205142e44225859a21d42ca88af090a05aa110ca6d14f1084634082cd10ea1654108831c843315ac4bf42038082055c180819900fe05dc05682970806031a0abc041052e07c40bb80ad14ea055c287807f0346080c413831e840700fc24d8403079a030c458803882af29d40bb816b052e29bc0c783cd02ad07f614b86b882ef299c0fe8a750a7a29a40598177052e295c4a88a6c82ef07f453a8a730a7a05da0feca750a7a07f410184271586208a105c9d314d216743e386e5074d080e1468a7283fb29b4534859d125617420fbc4f714d907b6538851f0d221ca20efc63d0772127417941c38f0221d4166865f0ca906f6536865d04a61a0a090c887024106e6536852113e1057e536851b19a232ec4ec830d137a057a0d4c041197629b430f8bf913b20c344de851b19a20a5c13687fb01661a1c227419d8a4a0c4a0c9c5e10d3d020e5448082831f126c2af4183885a1d642368484804f009c5334097812e15120c0c2a9052e1e820b6c9e51229057e1748762804b247c01281ed14060b12099c9cd137e0b72090ccbb04da1704148411f82c603ca082c49b007e066a080c8ed11de1a52079c2a1007e126c2af89590a8e1a5a047c7130e5612a4047409196962bd404840ef9caa29c46ce86cd103a266c4338af51bea) (ReplayFast.packedGroup 6 0xe60d982a103d214d429b807f071615b4201803901ae0a3202fc1e90fe2239c6eb80230bae017a0edcc6f0681070e4338af51bea23d43538b1b0e6a3954337819880db01b453441b38052209c49088fc834f37646f684c48347209c18f418794da334424b400d94de068c1cb800d0569053e33481dc8297293459b8cfb006618420a3cacf074d04f649088fc8267236c51488cc825f29a45fd88a905b5049615081250641047608880c4823700c408c82ab020615a208cc03f054229bc008807f0806068c40c4115825e04e40a385b88173211405c405780ae29c2084c14b13a6042202bc139023a203402b8a6d108a043c29c88a31205015e02b8a690bc2099a087ca3d0de9015e4d5814b101a274c32f83e7021207a416382d114ea299c02585650c9e26ac0a9814f101a01dc0e18a3d131a090c0d9813d037611541e680570c62240a084c2d902a6053c406865f00622d242df8a7514e226ac03b858f07ce07a4068864f10ea11dc340897f0b5a070c38c845511ae04244df81330c6221340784109944e0a6c3d589c305d903465338b150212040c01f82a105a217ec1508079043e0342084c2a103d20b440c380b1006e23f448180f310661f3450840778cbe20344d582af00b62262037c06f0802299a037c92100de299c150807300fe01e4537877900ee1c9c47e40778936058c0e2840d034e0f3409488f106c901be01380398232046c49085350a6e299c2b48109022a22f4087862514da07a44a682c50e4e23f2006c1f500de02a403b850f001a00e20e9c24b056d02466ec809083571cc41a6819881af0a840b1803f09362652030c7210331005e03f80d714ed001e1b180070ab50046008801700c106660d5819906cd07463a7848a815f02bc0fd409f800e027a0e5c2610395009601f8024839f16ac533418f833e063a070c0e114cd073611d8156810b02142ff41cb8d860332007c021001d00be0f1802e819f14d4067404d859601320aec427000e22120aac1e9000e2a82096ca75025a05744e985990f8e1a3423c899309360554199821682ab05544898a9082ab16644988154825b04b408e8a8882bb16644e9868d0f8e073c08e812d02ba206c3d941bd939217b2090ccbb02410336640894f019906ae0d582e0805300a453341ab86a6001c17f41a594ee1c943bf4093812629da07fc0ff14ed067e51a8a768257001c0954087800e021a077c00701dd037600380dc80f7001c03d4091800e02420ccc0070695065625f8a76831f21ac53b418b800e18020c3c0070561060e003850282ff001c28b417d953e29da0b9c00707d505c6003850082d31c9453b4157928629da0a0c72314ed04d621a81e4824f36cc0a483e31026204426c875505be1d6a085c92d034a293a082c9d3147a19f2080c30f061a26f429284f70af5036657a804081a717544d989bd099a0c340138cba813729dc392847e8127001c2c78a7080eb053c0a98386800f001c53a40559bea182447a40419bda18245724025866205a42404007804a001c536871b146a0402006c0d307bd001e006804114e6109c003892111fa12bc41984d08083299c0128a6d146a18643a8838510a625f409a857305760234169800d06461014450805514de012c55681ca801b29c4006804109360094536800713ee0cec0b94041801a00945368a7313ee1f0438d8a35128619a453382a1008200fc24d819f03a6274c2fb400d94ce05ac0064041804a29b403a802514da1f040208a6f0062299c180850f00fe259c0128a6d146a1c6c0de809b0806024a03ac68100e9024e14b807f0bf60662020c02514da024c53980410e361f040d64093804a2c74536404f806207a40e48727009d0096012861914e2024a068c49b007e04141908546816b06b43dc80f2812b29a43e38a98812729cc4e98943016a24844fc85bf06ba29bc5048aff0715023e20182a101a1020e0f48393071a013a006c007016600343df40758e361f043cd4025804a001c48b40318062299a036c9fb0575019e0a284f0808f01cc131885500d90096213800714160c7c419882f08d61e9403a831f000e20cc4138a6701060c7c4138a67106600942828046804b0c7c4138d891b3a282c417846b084e019c0038a71004a042c5fd8be914ce22a40188cfb1902253c0668867068639a43048cbb0652113c2928b1314ca0c4c28d81e91c2a14846eb86cd04e2024c3e587c119a220e40dc81f9149e29f457a8ad315621adc4cd88f50b6a2c6c39a808f06e237b435a4093863e282c417846b004a109c00388330f4a1e6a041ca6f0a0a0ebc0bf407594d21a940204067863e001c21384748083001c18f821c804b001c10e401594d213f4041401394d22b3c49285e109a500360f8828104ee0034537801500ce299c2018093002a0afc1618a6d0e3628d43e5827703e2299c020800d14de08b40de840300aa01fc04a850f05021a0448f83fd004a036400282f700260f6412283f90aca02fc272867100e9024e0ab803f0f4d01d61088a7280cf00540068a6f0a1e09dc14081f114ce01042018055080600fc3d38066802b29a4533800d04d615fc537840300820a5c04a850f00fe07c41408a030d65003613b827f05021f2c003809314ce049c52b82bf14d2099c2ce85eb01760234372883114e228340ac800d002a0b4402c88bb16da)))) (q (q (ReplayFast.packedGroup 6 0x334404d88670a3632ec2ea830d021a14943fd826d14ca0da41ad8e150c0a00ac53e809f0d62293c39b89530185002e733803901a63204302842914fa01240058dd70a661594701800f022d034e025856500b9030e6ce8ad30d921d4c4cd806903321c840208452814b0564538409b836632ec08687fb0a36293459b8cfb02921812049c85314d901d604d899d14e1015e0498437106629d409c8a6705a2004c02b8a6d00ea0294061804b0aca24ca061c2d100ea1a0421780d70d31029653a81a70d0210bc34c80d680eb0564538405781862c9c311401380ea0c8c48880a514d224ac4c2880d01f6015c2f088d907c6004c2c986e10f7a06f443040b794d21a0413381850d4902965348437106201d4098882f032901d65348437105e2db4342832314d203ec406892b13a61f1c2ce80950cca18bc36f80750312289c41e4059814a29b40ac82d10b8602dc26a80d30a7a07c4533816100b1034e0fb8a68816f299c2528b6d164e29a2052ca6702920a3453c400b83662fec2278cbb19020ca429286150242002c1ad8e1514d200ac3bc8d890092375c1c540498d9a39546ce8b611cce219c304873712a637b4095402b94ce29c405b802a8087203c08b402b962a07a40b9804914d22b0c02182a50152292c052802a808700fc56181e90a4205c42868155008620cc1e68765080a03c2021c03f09360a842688043090e12ac181818d0b02238410a8b5f047102de0f4817314ce01240d98cbb19020ca463781e914ea2fa41a08525051238540c18dd71caa146c0058a6714d22fec2e788a914f209b467d835b03961b346f680d30c12248458a84c5101a170c02f8d8912a628dc07e83c9094a03bc3db80b680932a6c21b8063106600fc01580490ec902de05b895e81a706cc65d8c6f061e0c340f481831bae395453886091bda299c53a8e15162a3624184849b0cf632040698a75093619ec6408c6f03d23954538818314ce0d04080805902b104060d98cbb18de0c3c18685250f8e167458a8e151242375c3048ded19f60674589822912a601ec0c3814d0bca04cc14487171926325442388370d2a1be437987b3032e28ec1f240d394d22fec06988a914f20ba45a6814d19f614940b38b130452254c03d8be90199034e53a8e15036632ec637830f061a29a45fd8a7905d2057c67d819d030e0316114895300f5017e0d98cbb18de0c3c18689bd12420da40f4852102e214340c18dd71caa29c43048ded02aa299c2e18a751c2a2c546c4849b0cf60a342188a7913e233ec0688b1305760d6c20b822917f6254c174818701de042c52782cb107101763048ded0366299c4908a211b1238540a48cfb19763674539880d00be29cc4068a671242052453885c3018a155426c885301fa017446b88db0d0a1e8c4e7811e818b299c30481351bda2484510821b1b12055470a80d30542126c01f816308ea24cc24680f1079a12d425381ab12262fa40398113018a1d94172810c80bf31bc1508a7102c60c3c0808e5502ee0c34589805d06d20d6c5328341030e219c2f1805f12a620744cd8150835712d46ce814919f62c4c53281b31976146c66883a506b6395410d81e9030e1fec43385e312a605444cd881d11ce097449682491bae0a74116405d80ba29ca0a4c53d03f9027e538805b0a42109c12782d703d214dc29a853d034e021c04f8089131a16fc4e986810e32051450b831b12fe1b6c23b8b290fe629ec44486e70a59045e6ce88671caa29c435881170e6e266c4a98a8b0e6a0664390872b034221242eb8ad30291069e56f803902df12bc0b18146813f135404f4087962a2fa45338a69017610dc2bf806314d22fe46c48609124206cc65d85d5061a3954538852103d2146c67d8d9d05421c9c24d803f0c061cb464084cd051a08b43fb8267012a1f1c2ce819d0a4a39a46eb8cd1030e1e3c04685db0712188458988670d9a208408e81450e860c745328737129e01e434c864b03ae1a6c2258c6f0ea60d7c04341498d92010208bcded1039043e4188a691242099c3e3859d0d02176c0d6806d0f2e06dc53f86dd09e2275c42c884b08e610640b741078176030e21b8831017100e601c8a70813f2484191880d013d00e62488038813f23f437b88fb0a72228c087406f8aaa03f43cd403994ce00e403787b0812336745328dd90d9a219c0d3809112a6175c0a48117025501be0d98a6f00fe248428781e90a6a14dc01f822b001210fc41988fc807307a401c8dd70a1e01f201cc0390a7a2c546c48d9d19f606cc0698b1314ca32ec28d8cd1074a0d6c5338a730c12399c56f803f013e29c40b1806f0a92051c0d984a708fa126c72a803f03d2385403180c303560a840f485350a6e13242848a81038e0b240e984f9020d06ae31d85d716961c744a9873103321c846f689e080fb299c20181b300fe2c54150807d04620c7c41986b282a3399c5398a711caa15240d54147893624840e8409f8a7a2c546c48d9d19f606cc5f480d31626299465d851b19a20e941ad85d514ce18247338a731c2a32043c689d3030e219c36687371bda20744cd809f0386192c0a881470851035e2ce87c7078d00e629e8cfb036632ec5338a7303b6061c01c8dd7036632ec28d8cd1074a034c589835b1b3a2c546c4886714ca299c150805f0e6e18247338e1514e239544a98ded0255) (q (ReplayFast.packedGroup 6 0x29c42e1821900c101e603c800f1205027e0cc86b508ae1c8204ec9d314e202263e08a3d02b601dc399402b819600046c4844506121cfc0154045808a00c4065838b1bae00046c48cbb19020ca45fd844f0a4a2c4c22283090e7e29bc30480f91c2a1cf435d899b0b6a1a0400580611cd20104058406194da29c44e981d8801700c4065838b1bae00046c48cbb19020ca45fd844f0a4a2c4c22283090e7e29bc30480f91c2a1cf435d899b0b6a020c70a80410162002c734404580621a0430a80cb0716375c0008d89197632041948bfb089e1494589844506121cfc537860901f2248405c8a7d101e18443e0863f199e020c6ce81051cd200040658d89088a18244908e151bda01940938088804b01840e1400d806229bc0088403001900060188cbb004a011463780010a36027467d8a4d14ce2fa42e74001804a2fec0228c6f05d200c45368ccf013e00940228c6f006233ec00080331902299c5f4812e813f0d2404f409d94ea0094534853d014900060228001004a29a453a8cfb01d214f416183ec808b011467d802514ea29c40188cbb014e058c5338be9013a061c2488427095e051a05cc7e914cd029e0128bfb008a29a453388a90199011653a853d0c2a00945348a71006232ec0228a6717d20a5c59387c1013a1a046408429110e29e401f8ccf02961a8c05381590922087403a40a794ea14f45388333054e29cc51e81cd113a053a022ca6d14ea00945348a6714f100960538a67008a0a5c01f80b914ea14f40f883ed007e249401280e311c210144814025818e29d429e81f107da0b04159816b007e086c012842702ca05fc24a882308021d92012ca750a7a07f401f8a73051a0ccc29f881f040210cc06484050e921d941bc80248193249448140c78fee29b205cca6f00fe100c063404794ea126c0f4822f0ede101c06981bb008e138417d40458172299c05387c719f624940188cbb0b3a00fc2a78a6f019229d424d81e9124a29c41178163008a29d4213816e808b29cc248803916d2203441f8475091206fc0dd81c10f761594023804509c208f2064c4cd030e17941d1810311c102e6533803f054229b42f287c7014e24942a78a6f0b3a0e8c08180c8814f299c06a8a6d0fee03a405680a914ea29b43fb8925019600c447e80bb00c620c405c82a1014e0e7206ac92501c217943fb80d514ce02b447e80bb106223ec06c811a81c300c465d80e9030e249453a80ef14ce1f1c0188cbb01d2061c2ce892514ea274c406883f03d229d453884cd01c2058c09a849b10e6096401c84870b9a101c21981bf054a161c3c88b3a81df29cc21380ef03d203ac58784cc81df2fe42278163095e126c0e840e9816633ea070c4cd045d033e53a80cb066600c4287808e81972c54537838b019500ae0158e151caa254c0a880651335033667d803117d20332041ca7514d20c8c026c04d066600c4489890f0e92033c13e8a67071a0e440418179007e0a842848ad5001e23a403c82b903aa0b1206dc42702a103663db87e0819709ac53440619cd2114c2a4864300c102c658d87350e960662052c16b0c39027e65d87fb02961c5c6728ce7003a211c111409b8062146c65d8b1304da33ec3fd844f17f229e2049c0930da6025e431886d11f9024e432886f11f900b60168844811726444c788ca8113266c0e1407594ce01cc00780f080e3142c01a8a6f00fe100c06382a080df0a840948097033501ae0f480b080cb18245a04059888a03e202bc06b00e2066a024c0790239008e01185d70c7500ae30480f88027375c06c400f880a17ea005ca7114ea002c137802b082e003c213816e801f002c2e1826f09aa29d400987790056105c16380630afe1a140f48a670072034c054808b001e038420e82c50df500ae3bc8d891b3a29d4538805919f606cc65d8bfb13b20c340098a6711522fa408685251626067440689210c12002c2e186850a9238546f6800f00de061c2f1802b036214844148e67089603746eb838a805718240d98cbb17f627641868a7514e2016467d801314ce22a45f4810d033a14945898ded0b86002c3428921101a01bc0c385e31b3a1de46c48867001e29942a48e150056093452788e7103a266c35380ef1bae0e2a015c609036632ec4ec830d14ce22a4086819d0a4a2c4c6f681870bc636744338cd114ca07a428d8e150056181453e86b1103a266c353815113e2293c72a80c2805707a44c68a670faa050c045803901a5003e406892103d2299c00c802105ae093c044884311be15cc29184d9144e28e42a987d504821f2c0a2897f13a61b8c212831d02a620f4594884d01e1002e53a8075036632ec5f485d5061a004c53388a900ae2fec086852506d22c046c4832300c60b4470a8d9d0126146c4298cd10ff609b41ad8a650136029467d8a710016214c03a809303d2015c03182d10026109c290800f058e069c4908b0f127205c40ff802b042a083406d80e9019500ae0158a67029233ec2138433086a0a9402482c714ce03dc72a8a711c2a06cc65d8bfb13b20c340f48d9d05c616340228dd709c237b40328a210c12293c6c483090e0208a44a98151133620745a58a65162612444de404980961592015c3cd1265003e42981b3002601d404981e90a4227c42138a710a9239541688b01014a33ec6ce8d8914ce2fa4454805717f6) (ReplayFast.packedGroup 6 0x1a40cc872108a6010457a843b12bd0076734807b0c1a070a00aca690326005200cca6f0a1e000c534892514ea29c45338403004600743e385bf0056000c5348023003a0064533803114de143c4928a750196023c53687e3089a00b2015cb69051a10c42ce87f713a62034123875d105e1b1401e806d14da21cc31787810f121994027889914a610e4513818b1116240c10480988047006453a8a73084e008c256802b03d607c40f4816d14d900ae001802b0fee29b2015c02314ce29bc0674023800629a45338a6f006229d453987c71cd2032c6c483091bda32ec5fc89d9061a24940008a711c2a36742ce87f70eba29b44de81e90a4214140ae818b0f1e0fcc67d8a4f1caa1a6c5898701012100660018a69124a20cc47e4013800629a43e380cb14e216743ae85c3082e04b401e82ba8023000c534892514e223f448180bb12162444087400d94ea126c213821b000629a449281d10956021a001c00314ea299c0098a75000629c4008800d0922109c3014013824a126c150803f02c600ac34b81af080e2b7c462400d802229d4001800d084e180a006c00314da004453a8a67001a014401c80d30152011a008c38b14ea000c5338b27001a01443048cfb019636241848ded000200c465d8e150baa0c340098a6d137a2c4c39f800f0bc6266c2da80db0032299c008401980720172009ca6714e21244008c003054200fc09f802a801b29d40018a6700960032001c00314cd003e5378dd7088a0192005c01314dd001e065860d0c1238540008d8910ce2bd422286bb133616d46f68041000d000e065800b14de100c018807f0a1e29d400780110032008c00580030b3a00c43e389250bca0e8c08c402394da0b8c1e682a10df6234431d4019801629bc008800314ea049434082d30b3a100c03f87c7124a04f41fa8a890bc222da008c00b01560032007c01103e60a94038400b9bda00dc00187c70016003c2ce8023003218244928031197632041948a71099a149402185e50746041c05681590206106a021c0cb1b120c240008a7514e238545368cd103d2062c04d8dd71caa1cfc06240378006002c34080190f8e249453a821b0a7a14dc48182510afe0fd4081810714da06e401b80cb14ea1bea01bc3bf039e03b407583b700121d22007c00b0d0229d400187c7124a003c3f288fd0126025c42e81b7142e28cc07383e30f69003e00c8a75095a0ccc21384d08017008c53a8019084e000c0058333095a134453a80cb054e12b4199803f00620a8424d8125084e2494481807904e61014007855d03d601cc02b806f06161324224400b819600fc01882a114ea049463780231cd20064213860900061f1c4928cbb19020ca40008d891c2a002c0158543120623f41a080790206003c292819d0df60a240398b1303ae02d436c88fb008500ae53a883300ea0f32011c0030046178426e4023800624944818911080a032c53a85bf0046000c00c8925159e022c26388d9074d008e150803f001e01e403980f30d1e05ac21780d7040a0a0c209401d83d607a43f14019803229cc001892514ea01840268902803329cc00187c7124a167420b89d3101a099443985e1021204dc0bd83e3098d001e065860d000236245388e150386395473484530a92001a001c003001733ec14b8a750a7a29c401f8a7914da124410e82a700ea0562001c0cb1b120c240188cbb19020ca45fd844f0a4a2c4c39f800114e238541c58a6f1bae182422280f90046175c00c854900c2020c6ce80370062032c1c58dd70002362465d8c8106522fec227852516261114184873f14de182407c802314ea006403080831b3a146c53885c3003a006c001892101722fa4454805b0a4200ac407800b01a21edc53885490002032c6c4886718de00c465d8c810652113c2928b13088a182470a8ded00ca266c2da809d19a202bc302805514fa118c050809e806f399c6f680dc805720344e98a71147a19a42b588248033008c2eb803101960e2c5378dd70002362465d8c8106522fec227852516261114184873f0c1203e470a8e69005629d400d8019019600fc24d855d006d00ae6ce886715ea1aec4cd85b5008202c2011c03101960e2c5378dd70002362465d8c8106522fec227852516261114184873f0c1203e401f8a75093629c401189190d9e146c0ba81a100c200ac6ce855d006d00ae7348001019636240188cbb19020ca45fd844f0a4a2c4c3048e151bda0372011c03101960e2c5378dd70002362465d8c8106522fec227852516261114184873f0c1203e45f488a91c2a029401880cb008a0e2c5378dd70002362465d8c8106522fec227852516261114184873f0c1203e45388e15010639544a980a70062032c1c58dd70002362465d8c8106522fec227852516261114184873f14de182407c8e1512a6020c015852114ea367443381e918de24845f488a9043629c42a485c300b6008c284805f101a274c53885490002032c6c48d9d10ce00c470a8a3d0cd215ac03b89a312be26a406186950705017e66881b90c0a034453e87b70186017c29b810a80bf274c53a842714e2022402f402394e2152400080cb1b12020c6ce8867006207a415080b917d22fec65d8e1500d6008c0618a7d070607e4368856b19a1029e6f6807a814b333c3028a7d0e7a1aec4cd85b500c239a402080b080c3))) (q (q (ReplayFast.packedGroup 5 0xbf405e80c106c200d44dd400d803a299a001c02100060034073402194d229c41c58a6f141600c200ec111039d00460f581e30359001e0038a6d003229c2003c007001a000c4cb400794ce001c15482970c35001e53a8a71024629c400c802114e200ac533801d14de100c03f80230022050c0038213004a023401d85fb04cd00860088a750066299c53a82c708be1dd4534868f05522c1424d803f124a20d401380210afe185c3e2402794ce117c3ba82c714d229d4582849b004e1a3c01f8697124a20d453887730c7607142c4821f127600ac01680530ad1007653a801114e20074216833b0c05008e00884df14e10046539802314e1001e0088a75095e050c538802314ce137c0608007085a100c00e8a6e802329cc0118a70800f299c06082fd085a0074003858900220f6407280bf0c8d00de5338a7511fa185c41986fa80670af40e4400180020692018c00101fd005e0008016805b00040cf402b800218ca012c001031d008e000841e803b00041b5401980020e6a00ac0010145004e0008756802300040be400d800205a2005c00102ad0026000899c800f0004313400382820006000800700061fdc53681e914ea0064533821b1b3a0ccc534859d124a004c1338a73011a109c256852109a2240c34485370e92025c00486e2800f367411740018032000c53a800114ce001c000822e800f1fdc1338a6d011a07a40a4800716ea06d40064007800629a400c82670bc2176c3e387f714da249453a8a73007201745b489d3101a2a243178665050900065338003003229d4000850f0fee29b40f4807c8003001c72a80190c1237b40188cbb00062fe44ec830d06d2032c6c4844f0a4a1ba467d8b130e7e000436c80851c2a003c4cd85b51bae219c53880110c1a002c0124011806232ec0018bf913b20c34227852519f62c4c00c86091bda00040658a711c2a0a3403d40078196004401f803114ea0494640800317f231bc5a6849b1976276418683691b12113c29286e9003218246f6800114e2385401989551482221c72a82910e7e1b640428953000e29d4065807f080621ec0c840079bae001c146807a8023000c53487c714ce004400187f68023008c00e8dd7002229b40f480ce8023000c00c8a75002a1fdc5398a6d02ba0042011c0311976000c5fc89d9061a113c2928a75162633ec0b58a670a7a1fdc0d4401d9caa000400c8609019636240188cbb00062fe44ec830d06d2113c29286e90e7e016470a844500ca266c2da88671bda29c400e8001003218240658d89006232ec0018bf913b20c341b4844f0a4a1ba439f80591c2a1114032899b0b6a29a45388549159e) (ReplayFast.packedGroup 3 0x24ac08a859d0c41002e00580290345002e5338a71003e006c0d0800314ea00ac0d8802d14da0934007800b0f8e29a41c5400f94de004c539813b0022000c5388a6f002639a46eb8007190232ec19489bd14da39543e386c117f6078c4ec820719f637b45898315030e182407a851d1b1208a400783550e6206643908a8b1c2a266a008c02114d227c40f181e700c62c0405a400b94ce29c4001802b005a29b40d8801f14ea005c0058a73004229a44f881e303ce00443cd868f0812068c079402194e2000c015802d14da06c453a892b0b3a1e3c30b802e802f299c00b401d94ce1b940038a75000a082c43a8a73115e)) (q (ReplayFast.packedGroup 2 0x6c4081800114ce003c0018a7114de0054168801314e600ac0048a7502060a84561803f09360f342fd80810eee232406f400194d202543e3892b0b4e00040c08011000e29a42ce87c705a2002c34080b70166003400280670039004601f87b9006e0124079400f8716000c534800f0d4a02cc2a7400f94d2) (ReplayFast.packedGroup 0 0x29c4000801914d900065058a670016000c5388a75001e29bc00a802b05a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000080080001400000000000010044020000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000080080001400000000000010044020000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000080080001400000000000010044020000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 77, 86, 90, 100, 154, 156, 175, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000080080001400000000000010044020000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
