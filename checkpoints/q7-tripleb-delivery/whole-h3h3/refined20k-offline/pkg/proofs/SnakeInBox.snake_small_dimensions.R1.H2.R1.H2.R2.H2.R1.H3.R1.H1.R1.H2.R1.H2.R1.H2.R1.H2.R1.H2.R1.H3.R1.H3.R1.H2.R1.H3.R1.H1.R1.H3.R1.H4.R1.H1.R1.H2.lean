import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc54831)) (.fork (leaf 0xea1742c855) (leaf 0x122894))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18628c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde1ac3184b) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x17a2b45288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722d459895)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1021f42e83d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1942a845)) (.fork (leaf 0x1be2844f897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x116a2b)) (.fork (leaf 0xf61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb8569236)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c698cb)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3945a8a5)) (leaf 0x1422744c821)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1181cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc8589310)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1642a815) (leaf 0x123896))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635469853)) (.fork (leaf 0xd219c32829) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc78881)) (.fork (leaf 0x12223c46889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4561234)) (leaf 0x1ce2bc53827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13623445883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f899) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1d232463889)) (.fork (leaf 0xd219422825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x2022043e841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x73066)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x15629451883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3446684d)) (.fork (leaf 0xd219c23827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc33857) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x121812)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e22c457831)) (.fork (leaf 0xb215422815) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1be17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc778bf)) (.fork (leaf 0x10d18f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1131c7)) (.fork (leaf 0x1ca1d432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12222408809)) (.fork (leaf 0x13225c4a889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xba56d236)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2344580d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec578ab)) (leaf 0x1822844e821)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3346588d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x104a07) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0xd619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c460881)) (.fork (leaf 0x16625449883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c436869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6565234)) (leaf 0x1d22a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21642b849) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1962ac45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba36c4e89b)) (leaf 0x1c22844f891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x17e2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x14622c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1c61cc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f18d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x118629450))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1be36c6b8d3)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea15429845) (leaf 0xce595242)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e22c457891)) (.fork (leaf 0x1aa1742c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x1021e434839) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746689d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb155b2b4)) (leaf 0x1ca2b4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15224444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1a432863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x110197) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d459835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c69853)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc5089f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb956b236)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a2344580d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x1c22844e891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x120890)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42e855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x10218428821) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc60881)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde19c2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5563234)) (leaf 0x1622a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15623c45883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c4e89b)) (leaf 0x14227c4c821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x17e2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ae15c29847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x20220430841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238440861)) (.fork (leaf 0x1be27c4781f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e639471863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba36c668cb)) (leaf 0x15629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xcd593242)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b448831)) (.fork (leaf 0xea1642a815) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842f821) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x11318f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfe1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x1ce2bc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1922a444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd618c2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f89d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x1722644b889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea2d459835)) (.fork (leaf 0xee1642b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x6d05a)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742681d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19a2744888d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x340380600a113c26048020)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1a433863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcb58f240)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5)) (.fork (leaf 0x1a62cc49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1101df)) (.fork (leaf 0x1021c434831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11b806)) (leaf 0x15e2b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be36c4f89b)) (leaf 0x1822844e899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1c5)) (.fork (leaf 0x103163) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1d239c728e3)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0xee19c2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcf597242)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822c457831)) (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43a859) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e234466891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2744d895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f4768dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb0d5a2b2)) (leaf 0x1ca29451825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x10d197) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 114, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1161ef)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2844f88f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431823) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8d6a236)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c578a7)) (leaf 0x1822844e891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a23346584d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120810)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1aa1742a845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842c821) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x15229c52889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c4f897)) (leaf 0x1c22844f899)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1de2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xee15c29847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2022043c841) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1b435863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b23542c855)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c6b8c7)) (leaf 0x16629451883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xee1cc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x121892)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1642a845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x10aa13) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x11018f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x15e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844f89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1422644b889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe1642b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1021fc3783f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1be27c4d897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbbd702de)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2744888d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x1c22844e821)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c31827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa15422815) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021f43d875) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20230440841)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x20238460881)) (.fork (leaf 0x1a625449883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021c436851) (leaf 0x139842))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb6d66234)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2ec4f89b)) (leaf 0x14227c48821)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1622bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae15c23817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2644b893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2781f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8d9)) (.fork (leaf 0x11718d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc48831)) (.fork (leaf 0xea1642a845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0x1021e42c839) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19224444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xea19431845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x18620c21803)) (.fork (leaf 0x114197) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1da2f45688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x16a2cc52895)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2844f81f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c632c61883)) (.fork (leaf 0xe619431843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x4f01e)) (.fork (leaf 0x16a2744a893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec568ab)) (leaf 0x14227448821)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19a32c6284d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc9d8c240)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045f8a1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e460881)) (.fork (leaf 0x340580a012223846010) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b819) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19623c45883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235464859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2ec4e89b)) (leaf 0x1822844f891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c69873)) (.fork (leaf 0x12622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0xf61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd219c32863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x10f195) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10e18d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ba36c6a8d3)) (leaf 0x16629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcdd94242)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1d42c855) (leaf 0x123816))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1161bf)) (.fork (leaf 0x1021842e859) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc7e881)) (.fork (leaf 0x11518f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10e1dd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x1ce2bc538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x11e23445883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2d44e895)) (.fork (leaf 0x14227c4e821) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x19222424809)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1be2fc4f897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x72064)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x15e2ac4582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0x128820))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668c5)) (leaf 0x1141a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcbd9031e)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10f1b3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1021f43d83d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda19426845)) (.fork (leaf 0x14227c4d897) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1141df)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb7d68236)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c698cb)) (.fork (leaf 0xe21b435865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394568a5)) (leaf 0x1c22844e899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10a163) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1622b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x15e27c4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122814)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29cc55943158e2e2a92189c991132a2afa187c94d061d0c464bc8971157d0c3e4a781ec85eb1c6c55242f385e60bd41b681e6860f1e3c4dc8778860b04cc09a81ea860722d4180c9ed13850bfe2da82fd87de0fb40f342fb84fa2c2413c42f5954a0bcc23881e7065a0e32179caa508e2021407a42dd87d60fa40f342db89122ab416cc90712d50b5e1dd83c103d50b567a08f50849309246d342d384923692168c2491b450b3e1248da0859b09246cf4219843232f2165c21919750b2610c8cb8858f086465b42c5843232d210ec21d195d0b0e10e8cac8583087465542bf843a32a215ec21d194d08861108c908577088464742b98442323215bc22119150ad61108c888567002c64042b1846e30a2157c237184d0ab611b8c24855708dc61142a982ca301a117c22f17ed0a7e1178bf4846708cc5f4424184662f9a10fcbd90482087c5e5429984822f1a147caa30d8109fe54f86b484e32a7c33a426b867a22e45574269954e028c23f812484af0da42ad42558b120d341d642538eae1d6455f4251916627b446c424f840a1aac487869e849736ec1a78dbc8493366c0008d9c84732a9c092802d025508d6042807a84570e3402e8394844b2ffc0488c00844332141038c86843b328c65281978f22065c558421b99262c0464a42199962083465942178dd22aaa088cc7118de310c57c8c44820b31640828c5a8017002c6358c5918b605b40058223046e31ac0888c19185230ec005823702ca31ac0888c6d18a2314c6218c45186e309c1248c1682db30b457b8c2e8223316c62c8c0f15d63042005c24b022208dc6158223183a08d4606822f17fa05b410c821b043a088410b800b1e9e3d345c6400b80162e6a10bc217175108861128bb2843b08845e0421b843a2f4210cc21917c105b61158bee822308dc1118165045e08cc61f8c41185a30bc6148c191836303c6088c0917ee2fa4088821f04362f245e58bc5177205b45db411197b22f4c5ea81110471092e11b822302ca315462b8c43188a091c61d8c29183609266038bff15c63002123cc45188630b45798c2e848309045da81ef176d090610d8bb884731ca45534237983e0824610422382ca08d46054165846e08e4111821f04362f6c5ee8bd517922f2c5e28bb902ca2eda11cc23317d508de1178bf8846b08d4119822b17d908d61178bfa84672f8c0018be4845f2fc41028bf2845708641118bde8433087410c8bce843b088410e8bbe844308941108bb0844b08941158f4d1e962e2a115c00b1731089610b8ba68447086410f8bcc8433087410c8bbc843b088410e8bae844308841118f4b1e922e22111c00b172d088610b8ba4843f086410d8bba8433087410c8bac843b087410f8f491e8e2e1a10fc00b1729087610b8ba2843708645d5821b043a3d147a18b82843b002c5c8421b842e2e7a10cc21904363d1c7a28b848437002c5c942199742085e5508b9c80172a745c7400980122d1c005421580122d14005421380122d0c005421180122d04005420f80122cd4005400780122c6c0054005800a2b3c003420d800a2b340034209800a2b2c0034003800a2b24003400180022b1c001420780022b14001420580022b0c00141ef80022b0400141ed95462a7c55d41eb95422a7455c41e9953e2a8c55b41e7953a2a8455a41db80162a5400441d980162a4c00441d780162a4400441d580162a3c00441d19516002a0e7ca890015072e543800a838b29ec00541c394f2002a0e0ca25001506f64d2800a8377268c00541b791ae001a0dac8d5000d06c64698006835f234400341ad919e001a0d5c8cd000d06a64658006834f229c00141a59142000a0d1c89d00050686449800a833f1dcc001419d8ee2000a0cdc6d1000d06663658006832b1a74001418f8d32000a0c4c695000d061632b80028303194c001416d8ca2000a0b2c64f0005058e003864b0009058600386490009057e00386470009057600386450009056e001864100010566001863f0001055e001863d00010556001863b0001054600186390001052e0018637000104c631280088247188400441218c3e002208bc61d0011044e30d8008821f181c004410d8c0a0022085c603001103c62ce800881db165c00440e989260022073c363000903961b0800481c70d7c00240e186ba001206fc35b000903761ac800481b70d5c00240d986aa001206bc3530009034e1a8800481a30c8400040cf86360002066c3150011032e189800881930c4400440c783620012062c1af000903060d68004817306ac00240b78352001205ac1a7000902ce0d280048163068c00240af83420012056c19f000902ae0b180008153057c00040a782ba000204ac0b90009020605b800480fb02d400240798166001203bc0b1000901d6057800480e702b4002406f81560012036c0a9000901ae053800480d301e4000406780ee0002032c0750001018e037800480c301b4002405f80d6001202ec0690009016e033800480970194002404780c60012016c05f000900ae02e8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a9a344c2050d3d1a1e3a18aa68d0b1ce4553467d909a2aaa33cc73d154d18be4238aaa8a37210c5554515801218ba15cc5150a362af2119caaf1422167427a416d857205b463c8c7b18e231bc088867902da31e40888c6f18e231ec3a78c5b18be31241198c2d042e30ba33ccaa502762a9c62c8c5f189208cc32bcc2d185e0ab637c8aac82db195c1568c5b18b205b41568c590cfa195c33c8233189630c41558621044a0a7c120863305322f0c56a8bc48cfb0ab462c8657154a31146248679046505b66218c4902da08ca33ccc2d018630ba244ce590912396a33bcaab108a2da442444959556217c24a467586e20dcc0f3421d956217f45588193043919a655288590d660c52333caad12ca2dd4278465f99e61ffc67a435986b22aba32ec4a303cd04ae0958aa68cb70eb41d8834100c207aa319c63317ad0ab61568c6286c70d8c78a465986c63c4a32bc2ad18c908961128c028c4318846094655807a018c1c7465381460c24139465184be2c0c131464f9c1a0f0c707464d9cb2254472d4485855e121439b81268c972ab44c0848f12ce23740f44649871a03741c7464786ea259a322c807048a07b4321c00503d519066c082af1afd18fe6a78d2d1a6918f655280f515de03ca31dc87f108518e637a88428c6f0d342834635872a182656983908baf2ab418884f08b6b2abc19c85dd09bd140655280fd15a603e2215caaf0672172426f43cf814617f413942b3850209ea157caab11050aa62da8ab2848f05fc17281f8846f1dfc3c182e5006607e2111caaf093e159c26f42218a022ac210ec5950bad086e0f7865a8433243c48581e882cb113c2258abc820b38341e78e0e81ab084c576842b0c11002e10d8635043208741178ca104420abc154800b02ca088c11b8c8118de320c6168247020a30bc6168c7118de2ffc60080d50e022a92082cc07183604146178c2d18e231bc6078c1102021c7c55341059852305c6138c3d18a2041463342a9855230dc159811118990abe1598111055e3144634800b190518d60e48cca8437337466d86350436333231ac22f193a0b0c16582bb83923322117c2bb0c6a0ab4634822f055e314a31acc7f055a318c62c8c5b18fa31c457d8c6e855b08bc6278c4d048e08ce10f8c32845f087c1548c38843f0ab431a8637045e08cc319821e8c6f089460246358c423052319c633154e2f543418bd28c672f4c02c8bd48c6336340038d8e8c5b37240028dca8c57375c1ba8dd88c533a142408e868c4f3b942be8ee686c70d8c788859d1e1d0d8e1b18aae8c4b3cc410a8f3285633ce40048f3a855f0aa461e82b10c42088c60c42a9855e189411282a88c4b188460b41c9997e07246604621981e0294608461f98de31c43b3876103d91876330871287bb2ab449f83dc8c370d1c1b883288c332acc48685968c2f1e343f84615922a1aa434f46138bfa181c307c4d90c1b026c0f54607831613aa12bc58904ad18162ce8aae8c0716ec55945ff954e1bd443f87388bef0b5c0f585ed809a0d4a2f1c43d01b2110a2ebc34d09f9174623f85cf80a60eb22dcc7a71555167652c85cf1565166e553873d033216663a481ec8a5b0a04141828703d60f442968abc8b1f0e541158aaf09ce137c072858e8b2f29544d48a448b1f02e40f545878ac215b455e4583957a0be414082788aef15c40df85528ae71c64552455995ca09822a4c28302ee098a2a0c03f01fd14ee2ea828704bd14b62b083d3072914ae141816b04c514a655785690942137a293c50f0a2207aa292c4b7096a079a28fc5630ade2af228cc481076d0666553873d03321ce228bc2d7071d13e62e4849f0b7d13d64e08aae89e325ac55644eb850609ea26cc27304f202c426bc28503d5135604780f489a70bb442244d18ec61d9455f44cf93de27ac4f489ed03da1d743af8abe899b3b2c4f88ecc8993255c4ac81ec898b0b5c1da44c192de2ab225fc25d15be098225ec3750aad12ee2ac8b2d0aa50e961f183a4897317d42df44b38ed21dac55f44b1815e07aa1aac92306a9125655587a3103221121f9c3f310be2aaa249c8db03d1123e5568921091d124678b86011e31123e46d896688ef2aac42f8476891b2ac42c485568917217c422448992aa254c0f6447795561e7c36c887f108d119e4f989f7157d118e67c8d0c88c335041448d4288bf2a94390872b0e3104b60968aa688ab12a421dc5890aa1063e0c7819f03d110d677c82111df510c646189dc885f39642298e5a882b3b2c76689fb13fa07b2097c12f154d103e1f185ba82532a9c5738128881b38c472143ff9d22083c74943df9e360f7a1fecaab0dce21221fac59107610fce55586d90f3e0d5a1b0c3611e490f7e1b08f2287bb24644b543d993d627a455f43d594de29a455f43c790fe2aaa1d4c9e315610e9e36a869e874b17242dc439d8b220eca1ccc5cd0b750e264078778870f2ab4373896a86fb108c590842486f33b2c2898ecc86c73c3c2ef8f1086c33c7c1098f2086bf1624558435d903620640f4435b923e24740f4432b954a217c1954359916e29544e0435790fe211a1aac92103d10d4e1da8b2507610d461098608867b16e4559432b954a26043738712864f12642ab432586d60d9c0f3432394b628fa190c18704f90c7e3c787ea863b114422681ea863726dc4dc81e8862f) (ReplayFast.packedGroup 6 0x1a223bfc9b1136607a23bec97d12ee25ec5528571007e0e3a3bdc1a5034e1b523bcc42f1cc51dde555879f10ae1a522f3caab0f561bf428d42578ace126412b450d956214342f3850681ef2a9407e8ae101ed1dd62b383690aad1ce655885fd032213f2396cead1d810b3e7508e7d059d1cae72e8e6c8e5338dc72747279c6e3922391ce131c51092e1258dfc8e4337a46fe46319bd2380a315c6310c551c7e6a38d5a8de3351c6b045838b0634c2338cd1d1a61190668e8d36858b0b1468641c9839233aa319ccd119d518b60e48ce48b87334467242cd857e1cb472542bf857e1cac71c42bf853e1ca4715429f853e190470a429f849618b46ff424b84960a7c15f82cd1b61092e1258dea853f170c14f87271ae5170e2e187231ab9170e2e187211a91170e2c1871f1a65160e2c186711a3d160e16286331a1d0c962e385c30b050b1615e82c519f50af60e482bd19cd08d6102801305ba08d20e4c2b50392334a017c00f001a07bc0298325005d1b16240899a8c8b200411e86448cf72aac3d5887f0de2210a1c4c7a9135a081c3c787810711189e448867a8c4b2a044ce443595021b1210fc21f0e71090610f8c5f0482189c63b42b5843e0ad43128c6086c710d41b14735886a1cd2398c7310e691dce7638ed68ee33b2476a476f9d8e3b523b6cea71d711d967538eb68ec739d4169475f9cae39a23aece551cd11d6672b8e668eaf395473347539c6239123a8ce091c3d1d367058e208e970b246fa42499ace09223a1cd6904911d0669e8d508e7f34fc6a9473d9a2a34a2005c00b1a0d1cee0058d048e73317c15a421f8e72087c61a47399862312a158cf2905610b2e79382b085873ca479642bb9e4e3cb20b6c16d19dd0a660b68cec801705b40058cf0845f0a6466a416d8e720aec16582c302da08bc64f47398532336239bc29919ad0ac679582b086c33c741b043639e1a0d8a39acf0b06c5196678486588e673c1c32c44359dc610d2398cee10869188676f86208c533b7431044af9db612ba169ce8305a50b4674082d087ff39fc1ff86291d150ffe1ff8e968e5b38d4395ce270e533844320cdfb0c5b092c6f342c99b6e0b22163cdb5058d0b066d982c08c5736bc15f424b859a18ac3168dad049636fa316c62d1b9918ae3158dda849335ec12442b79aee0ada155cd75055518c66b8829e859b1c9c16686311ade19046c146318c623642393cd590e473514390cd2f0e3f346c338cd0b0c6733dc162cce3057b072466742b598ea09020e4c62703920b1415e8c9718e60ad20e4c1c91985189e62e86259862311a112cbc504490b565e1822485630b5415886251e6d0ac61588f3e85ab0b5431386251e69189e1588f3c886b10d477b86271dd910d621a8f008c43188477a86271dd5188621a8efe895f12bc77986271dd112be21a8efc85a70b4c3148e8e85a70ffc74d42d185a218a474642d187fe3a62167c2cf0c523a22167c3ff1d290b2616482cf0496371a167c62d1ba90b263158de2858f0b1c164824b1b890b263168dd2858f18ac6f042c185820b1c1258dc2858f18b46e842c18c56377a15fc2bf0582092c6e042c18c5a373a15fc62b1bb9092612482bf0c82362a15fc6311b310ade16982b70c82362215bc6311b2d0aae16882ab0c82361a155c6311b290a7e167829f0c82361214fc6311b250a6614c82c902da326c16042998392331a120c241058e0afc15b8c9884830724662422585561884112829f04820a6431940418ce2010455244a5895e2ac425289af155d1c7677785931de11a9673c84731cf514b6142852c898b0dd426242ff956617d417f407b840a027403d4167840e07340c681668d3f0814352869e8d5b0814356869e8c2f1fdc30b471b840a020c03d4639955621fc31c4637956217c431b461b8002186a24ec207093a05c40b34719840a02f404e807a8c2b18e45554597840a18522acc28302ee15642a443a5874a2aca275c597156513460c384ea899f27a44f584d1099d1c5e102808507ca01ea1d3c205074d094600282508e2b2acc52b89b1147d0c1e10383068e27200411e8c7118de1d543a78645029a2a92388c443164e1112386c6fb1022093a385c06d01021102383c44715d2110217acaa50e2a2d4417a4705955a259c5ae896e8e0707ec57e81fc825304a40964701908e2aaa05dc209017516f62de8ab289fb13f455846f9800222a237bc211144d1bae4e18aae8dd3277c55846e193ce2ac236ec9e115611b5e00288d88dab2774558462393ca2ac210ac2150c4503e607c8aa48da71c4c55246d18e2a2a92367c84915551b364228aaa86530004194428f814a0a3a365c96715591b264b48aac89bf137c5574497840e059a107c20f092d1b1e102807a81e703cc55240fd81fa2a9207ac0f5154903de07b8aa481f703ec55246c383de00ba1b2c00506c9139e2738aae89bb137455744e389c62aba270c4e1155d13962728aae89ff13fc55845078a0e2ac2282c5051561140e2818ab0836708340d9459f8422167a038c00300e10c661038778800f001c18c46c192ca2ab235ac9c5155d1a9e4e38aae8d3b2724557469b842a2a1234cca43156500260048a8c8d2f28f4559469590962aaa349c9bf155d1a465228ab28d1f2904559468d947e2aca093c127154d04960928aa68b6f16dc559468b8e7e))) (q (ReplayFast.packedGroup 6 0x59416f828104c925360518272922715c4489492b955a0ecc1db851915b6199c37a8aa6922716942d785a9129a2aac489892b0e7606fc497492b9556081c4958aad011e2a9438e494d955a023c55288f906390cae552866f0655251e5398946929726a44a4ca73148d24be174892e90931b9c37a88491549251e4788ab0925f05bc02d492b955a206c51d808f154a1b9c3254913955a16942d785a906d2244a492c17f03f9247642b885d03f5245605181269227100c20483950456038c0f588f9011e2a9247ccaab0dce244c409816b0506060c13084970f5a23e4174862e92272aac0df8169092e02c433b885910ce0982488c1790a2213a2156c6fd06a9030e06182ad154d0d6e539835b148d1bbe553812b0252025c02685268c0b1bbc302424599e633d411e824503d51d1e23f80a3087916663a38598921f0ce42b3838c816b07e405a81fa9217096c05b825e920b0ccc1ca47b1826e04e455e434b87c20d2c3d8482590fe209238bc0a10e2d240655785670b6923f603e807504b11e9e55988fd096e1e9a47ecab30b9a16f23d3c2dd0f4d222e08882b51116316247cc2af04f51d8e3b1841c9143023c46c85dd0ec72cbc20f43cf8d2a1b3415786f5079e2a9a3a5ce630eca39c43b782d10e6223d41b08eb3113e3b0c1ef8ed10c521cca1abc6f506ad1cde3bf87da8e3b2aac37386768d4b1a943b142cf91421a9416744af8e3a12ba1ffc6a507fd0b5616a87368c5720f431542c1907a0b02163c83d058d0a6641e874a845f0b5414c422585aa08ba0e4c22505aa07220b6c2d502d90afe112883d05aa0afc724424b844a0b5441e824a8b070b541128582859b089441e82d505990a7e11282d5107a0a7c714462d844a0b5431642c585aa089416242bd85aa089415e42b585aa089415a411185aa0894088473d80161cf2398c71d0e610d8e38e83628e6b1c7439a46218e3a1882314c71d0c511db6450876c8ecb22843b242d18d4a0b42169c6a51cee0b4a47bc8a11d4523d64508ea48dbf1b7c37181e891e7262c34d40fd954a04d401c80fc91e3064424b405b83f2016c0ff463b8c762aaa41ac4611a99166e553815f0cfe166a419c835106607b2477c481132e0d3421e48e79196083c55e4793807e0b943c9445b88ae116c55e48d9811e177420e45bb956617d42dd48d798e21d3c63748d59c6610bc12048d38bfa064c13a48d182fe1e2413148cf92f61b9436548cd871e232e1de83bf1579232614282830bee231e16b8343076d22f646e88bb92ee1b2a45cc5710372155a455c089050a098a26acaa5007e11c426a484d8bba2132454c64f1c35229e3278e16914b0d8439983df113d228e4f8852315611cee42f808f1549002e16a873b001608c466f400b8532002a450ce9d094a3a7a16acc9302fe3252112c2d50086089244fcf2f0561227632f8ccc91372ac41a688998b1213f244bc0330ad222560be81f8912728dc51986d49123012401886c2911f11cc382481f86fa207c0f5488d8902265c22346f38de61a0410d4345868a1134383488b98e204ec63741af835e188a444c05300661b0a41bc837154915ae509856b155d221e1a48328910b00dc36141af835e1b52441c5690aa521f606281ea90ef021438c455f8abe2af243aced11da60de475d8ebe909b023c42642419c76087e7268e5e8223087c088824090e7385c385cded1c0103d607c80f50e16012c0f548719d96281c766437d811611441be423199e608c467a445d9cb2117472d486f95620884592850490db3abc75f486b99e6201c67a4869869e111a426c17d04b5212e09685e30609212609a8aa6899339642648e5a908f05f42724845812e02ea421ccf3100233d20a9c8b70f0e27bc349414d98e231bc0a6815303d5210618c81e8907f3944731483d9b520cec6d5483b8b12156a232c46503d51e763ce87a103d120e66908d34906f19b43a48572906315a425d468b954e1d1c35e868a8c0b1afc34440f181e22af22f0c5e10c09194e2fe81930ca51f9655787c70fc920be4ba898307b120ae2b8803f071920a613b8b0504f1209e0f487fd0435209642b879f109d208e2c985548387070c55f459d8b921672410c1fb15fe080240fc337089a109a154cab30bea0aa240ec7ad0a35205e55985f50731205628d8b670d9d2036331821a90170ba436747ff8506061c3de47fd8f561ea40f447fb8f5a154a3fcc1bf03cd1fde05280a30d091e8e3d287a303d11fd615780a50d091fc61c78b1f07251fbe142809b04ed1fa637a8aa512f61ac43a3885f06291f96557869d0d4e22cc3c381ec8fc725cc4bf83d88fbf26ac4d681e88fb722bc37c47d785d62af23e9c05b00be03ea3e5c5f50c021a5a3e4c16703cd1f1e4f689ef03d91a7e35c869e8f8b129424c84a9155e1f0e52b868c8f83169c2ce47bf845a00f438147bd84f62bb413e47bb8b9a16762ce868c8f73154c588855a8cbb128432e44d5954a0b9426a47b785ee0c2c55e47b5955e05f42bc83390b6a2cdc26e47b390f6214c38047b1865a0ca23d3cab30b9a180a1ccc39915651e6e01b85de8f330cc41944797855e146a3cac87b10a21b3a178c2f10d9d1e4e2bc817d03ee2c2c0fc4791845208b40f545df867215e41c6459d8b3a177c557478b807a08b40fe478585ca05bc0fc4783806a074c36146ed8dda) (q (ReplayFast.packedGroup 6 0x98412d80910d5a06440e88ab112320d544f689ef0cca133c2cc81cf11262a9a332caa50ae619942b881f88d5b2ab40df8497040e179c1aa8a47128e1ab23d2c85f124a1e9452348939226224a4dacaad155606fc24b8a2d149e295c4da8a5515561b9c239842711f209ac42f8676936b0e1c4d2885510ce0984356899513220f644788ab0935b0c4c22141d1955a2aac1c3819103a22ac41ec89910d5926965568aab0dce19da290c52113e22ac24bac16f12e904362d285af021a05bc4bac975155e0ce41114975837e26a44788ab08c131bf437d81e88a7b06fc37e86fb063623c455841739472169429e8aad155605cc37d895a8a7b023c4b4452d824a2bbc09343cf88e625dc2114173955a2aac42b86770f3e1bf418d8ab103220f3a086c0b7155a2aac2d485b102e61bd4553810d155a2aac0b986fd040e1bec0f485b10b5216bc2d280b70f0a0ab43738aa50dea2a9c296853d0df20dd437086090b5216bc553860b0c2206444b580cd069a1422304cab114e62672086c0a30b71033607080c7021a0b5c18281eb0bee013401d847b019a01c229ec8c51186029c05588f1156114b62d885a9155a02dc555820702e60ab437a8aa70dfa1bec0f485af0b4a1e144d289ad0a5a231446180ab11e22ac2296c5b10b5216945558aad016e081c0b982ad0dea2a9c37e86fb03d216bc3c286e7154a27144d289ad0c16184437c86e106ea236c1118a55136a25cc1038a7306b625d44df84bf05ae0644478852d0a7a18224dacab114e626724b9c19111e225ac43784fd0a7a031c06d82d712e607aa4d6c0a30b71269610381e90152029c46286f906ea269437080a30b7126962b885568dc3164c2c48ab114e61b82462c913118a230c1af4913869e1c1a3c2caad0dfa081c37d81e90dce2a9419d89c511622abc0ba891282e705cc05b85a50b5e16a42d881bf154a05bc55584970f0a251c492885910ce1ab41304925946a19da3c2c57106d226b2356c26d0b73110c591844084d706fc2b8833303d624bc33b4173936a1ab4135833b02e509ae3568925138626d44d280b713822aac2d285af0b5216c44e380ab0a9e151c2dc895b097e09ac5568a3506ba1e144cf844684d709ac36649c7840e2aac24b88f1032e2ac44ad89c9097d05ce0b881730dd527060df82e512a11e1646288c913391ab64e189b5040e269405b8aab0c1618442d285af0b5216c40b786ad12b612fc3c289c1138e125c4788197156227261368443128e0d6c36e886906b9271e055853d0a9e14b456982d707211e165568aab040e0d544e286ad12b6199c4bb848f06ba291c40a80f10f0a16e44e386cc8f0b251c2428784938f023c4ab4785888e0d040f546ad938a081c556835515561e140df86cb092e0dd44e3848f06ba07a45238947088619dc05282e90d5a1c3412d49c7807e15c41c881fd015e0b5a4e2c42715c210824e1c207155a26941aa84810cce1b04278837508e62494415452d892e14f41ca822b0a59270655585a50b5e26fc0c180f110ae05ac36685b9092d24962d78925030605a40df8496924b2ab410389a506aa199c19d84f108e61b041ba89b5124a2ab410389a506aa26d4333833b09e211cc4b88567066a07ac01d8516924b06fc01f85710c9207ac32a81fd124a05c437549bf902603c24dac0b70b4a16c44d78a5b011e25a2434c8c310d126962d789a5145215c40b781bf092e065c0c883690c46164c2ab49af88e2023c211448b95561e8c24549a788e625f24d2c0b70b5216c42d789a70b5e28d41b481bf02de15c424b88f1032e2692135c85f154a1cec13549a7955a06fc0b78497032e269c48c8a3303221b741a78707154e19ea4d6c497032e23c45588623143a155a4d3caab148e251c3d5863b154e028c23f8442934b155c2c986229347015c1fa49a188e61b2a135c4710852108c135833912e325c455748c98902265c4648aa6933f0d3c1a6899d95621b845b186dc9337028c22144859556125c4ad887f097e2a9c13681350909263e0268128931b2abc52a89a912e1262e42c86b30da525462b889508f0b06fc4bd8aa5007e15c43c2498987620ed42c9834f0da9261602681ea92fb146427849759026296c523497380760e424b8c6eb16be1a724a9c00308b207aa4a8c03f03f1145e1b48516922709ac11140f182d60a0c25f40cd819a03c2424c34f0e8d1bfe00181ec816f2ab455585af0b52244c37f854710921bd455380fb12a602da424c6ff0a8e16bc42486ff12a2244c305861112e2151c305861112e6182c30885a912ea2aac3cf8aab10be18bc15780a304f20a042c0816492eb2a9c1f94973807a25643814971954a11c401d814f0b0205924b7caaf0672163a05bc49712d602dc18e496d91861be24aeca57148d212618e895302d2125a0a7caa5029e0b8407946ff92a216bc1b4895c81f71b9c37f884901f5231646188c492d709ec5738276890b0134242496792ce2ab24b4c16f05ca096a4b3c6e713021b2a4b2c47110551f6e46d87da81f72a9401d847101f5231646284fc92c716e42ab495d837e155a4adcaab1026215c33b4959847e090c0b2495785da096a4a6c2af12992546489860b0c2216944a8486390c6217c079803b15491e965558a3b06aa1e94366495588e625dc20f47d38dce1bfc3e9495383060c724a8c56302de) (ReplayFast.packedGroup 6 0x85247acab30b96244a39fc73f1a5a34e2466caaf14ae13d23b6c3e70ccd066e368819b0da5070e0e581c28caf2a9c62c865702211d962c388cc8d4b1a943b642d385a61db2160c2d30ec90aae15582c0845f08bc680483d82da340a3b6c8f50ed90b2647a8eb4858f0b1c41e82c91bed27fe1638df293cb0b1c6f842d19ce60b424c4c3531311278655889e513c228741a783ac8f0f05743c345058042141239bc1590e6d1e6633a81e70cba1e624fcc48108fe27cc5534605920e1aac30249d5930e27522cdc15d0b35222605f8888917b22f455648cf919e2ab23cac79515551bb640886ab0dd91ece3d98aaa910f2acc52a89a9147d1e0e1b7878286070c0c5574235801a08d21b6c371110d0d2e1b684ab0695074629881d093ef12841f083310c35205640a8aaa93eb204435c86a30dd909fe048827e8c670b5431949f3955a25ec36d84f093cf29cc34849e394b61a3a4efc4ab095a079a4eec8130d19276655985250b6d275635989cc939f295455949cd916e299c49949cb82fa09624e4c5670aa5221e2558886938f39c416847878f0e2aba4e1c57b04290106337804107191e1e3e387870dd50b663c0817f04b9085e556897b05b1030e0618217154927063528764937f0d3455849b5899a2ac2162c2bd058a118c1188cde936315c4465826c92eb265c278497392f613c2097caa702562b6c09748f780d601bc12f4501954a0224280474f9cbe0ffe47b8e6f07fd01b6046897300da25d20a0c1410e9e2a9a4d7c079012a097a4d6c07500fa097a4d2caa5062a2d242b949758042006426b809b017525ce04a807312e501b603e806d12e7097c174894692af008400f801909ae14124a4c021003e31c4637814d02822a9446b8aa6923701d448d472b94c61a6a167c72b059d24962b88924928f18bc1578278925f2ab44b3849391ba124a492c5570f59246e03e825c92272acc2db8b310b7923e61008ad703fd1d86555851b16ae1a5209dc13b0ec22a92462c0e303d522ee12d807704c1222e69a8d4a90df2a94622888a8e97103471787571c7e1a94728874a908b2abc52b869c8a0b0c1442244d78506135a06dc4fd01b6141209cc917123607a209bc13702720ae41824565955a1bd4419455f8aca157a434c36904a921765568977121a22f424781e890a30f8c2fa84f890672ab448c89970ccd1e861d98b2307611e661a383e10f311e1653984ea8dff2ab448688ba8ccb0cb41cb46558f42198410d4513954a260433786d088572ab4486897b0d950bb6176835786ae2aaa1adcd411066350a136c391163a0e3a121c31b129108fe02e806101e5083e11f82431579043605e80bf03cd029e2d780a702190746289852f156207ac4fd86fe839f11b455e410d955e159c2158175155d029e0b780a6819b192432a81ea816f11cc27840ab91ea3aca053c0a70b62169405b81cf0cca04341038aad1556182c30885a90b5e074415686f50dfa1bec553877f03d20da40558813146a26fc25f82d7050e0a0410780cd13e20d6c0df8497032e09b42dc88c30daa164c2ab40cd86d22ac42c48191019a25ca0e8c1cf021a02dc2d885a50b5e16a43c28a3b10a206fc0e8485185ca14f23c2caab0cee1e14047895686b716240c8834d0a1102ae1b48207148e0d6c55885890f4a251c055897312d60336066886e8f4b0d34383435b86b6121605185b883a32aac3cf8813097e26fc3328aad092e23c41368ab113d227ac42e862f10f222040e88851141e1a6c24289790f49074627885d703a12176409808f12ad214624089ac8f0b215c42e853d837e2542053c1cf016e2ab42d285b102de029c4868471011e108a0b9c85b141a1a6a053c7850a7a16c42d28aad016e073c10388510a7a2aac05385b10b5216bc2d280b7039e23e4086817314ae023c4ab867682e72ab43338481148e05cc55881bf128e0d34223485183d2237444986ca82e7291c0e5814b0902081c555835b088602940518689154e024433b899312ae216c42883d8814f16a42d781cf014e05cc4e040a7814e21a44d4889a90d305d455747858a7a16c42d28aad016e073c449848e8a7b16c42d28aad016e14f444981ce8a7b2ab455586fb040e1bf40f488db0dea2a9c2d885a90b5e169405b8785055a130443489b1155e05d45558aad0b5e14f2434c4810df2231443480a7015623c455848f9955a28e451d889310ce1bd437e8785154e0d7446d84c10df21204462886903222ac2449c08f079d219e556848f0d9623741ae47a5938a1ab619981ea841f15842c387b108da11ec107466594aa26ba0e8c473011e108a0e7c16f0b5e1694556810d154a16c42d480b7039e28ec0e88a3512ea23e433285b10b5216bc05b85a5021a073c51d8571037e2a945568aab0dce081c40d864b06d2155c19981eb0a6a2c7401e85168ccb06fc5528aad15561b9c103881b0c960b5c1b4849711e2065c55889f10ae20e541c88473070e12044c4802b03d60d941d58556899f2c7421141d1955e05d448041cf839e2abc0ba81cf15562a940df81d1134a2a92135c5910ee9074624b8aaf10b2219c42f8261016215a4272892f0a5e07aa0e7caad15562a943738975040e05bc4da81cf08e625ec21388f90f4a09aa0e7caa5134a2a940b789b5155a2aac37381bf092e065c4ba820710b22154433886510be)))) (q (q (ReplayFast.packedGroup 6 0x1600281ad035205d455881ab082a2b3434885cd00da088e5578339044501b64f68251069e230445f806c84c7071c3fc4005882a05d40d48ab1000a2abc1808acf13da05fc4ce834f118222fc348826315561eac1ae42638bea173451083e315562a943a3881b04c62a9c1748356800b159c002444592f624ca21ac721036f1c7c3154005882a05d40d48ab1000a1a442e581b7133a0d3c46088bf0bea10d440d8aaa886b0da41f1874715562a9c40c86090ffa0d5c17484450032006c21a4445800a135c4d68ac704c110d619c81eb05ae08ac4d28473076a120427841b782ea1a440b18ab113f6057c3e381b6884b16340b2441590262aaa0bac17510262aaa147c0430da506be1b488cb157a16041db419586720e520bac425088a05d440c8aaa82eb2a941aa81951242246448686610dca1e7432f8c43056a0b540b18ed91556217c69681af11ba25844af81851bca1b4c735827f0d6e10d414785ff1aaa06b472d89191c8e243471983e71c4606ac7078df91a12346439e816d1a26349439f84611a7235343a182990ea210343ab8a3b1e063c640b1815f1562105475d8d63056e27947028e1b1c5e05d471f8eab1ca227b4731899f138e1d2c1698cdf0ede33a43988cfd06c2344444f8acb07be357c39982ab0c5237b47688e011d86385c54882c8835f217c330821b0c5e1f9c3f081ae8afb1c9c1674445956206a45668425154a246449083e7032a058c002815f0ae2098c17482df05ce2aac1ae87fd10321bf43178357055e2a9c051836908fe11141b486fd0ae200f41e0804d04da198c46e88270fc22622222c4d709b209f42fd85eb032e232c0d78593076e267c3e389fb155e0ce42ee84dc84c72aac1ae87fd0ae22b34002855904c6016c0e3803d06d20f0413684450bba156455d805b1359111655789ed0cc623744cf844484c7135c0f5808d04c5111637286f304362a9c02c80a308fe11141da83c10639109648683e703522ac4238808f11422abc1808acf13da05fc0cf869d06aa0b944558559007e15f4212824703ee0f043d7805f01e603fc29e851706d2198c47586650de604345534acf955e27b44b84acd82fe05f418041b5888a2bb422341ab835606d44ce4429863a0f8c214430186022aba565cd1908c2348444541b7893e172c42341ad835a06dc4ce48ab85ca22aa564c47111412b1e0b1815f02fe05ec37587c7155d1d2e23f80570e952ade3738ab68e9716441b483ac82eb0f9c48c890d1c46391c719874a82cf05d40b34ac383622a9c62c88d7057921be26b827c856b06c415a886e836330b461780c2835306a40d8899c881f17d420749f793ca3812423caaf0ad2211a1ccc5f507c6173419e8b3f073101b6555835d1476206440d87ab158607bc55585f50b962ab4304885107c627dc333806d014e12045634ac38dd605fc2e68ac2958f079c562c0a108792b0e4978a2115492b06407881103d123d624f88f4853b0b5c14e88ca957705f40df825b010e1e6255cc17b04b90ad615a811111ae316a55bc85f0c5d2ad62b8855495530ea45b986229547012c0308390934b011c015839091430ce445045738ae60c544d2804305d207e2541caa5026a2a0a550c34d0bfa1d1a388c45101321c4254fcaab10b219da54ecaab102619da54dc0a315252a661558d4b1abd2a5e1f081e6952b060c13b4a93887a2cbc21f4a919c5a235646a83fe951f0c741a28443013207aa544c97b15112a360b884de9517107c03c842695131acc499449d83221272155c83d055518ae41e862a856f20f415b4743907a1d0a124c83d0491092e41e824a853f20f414f442583d60c741998424950f178434844418bfa026c2204a8595620d3431b80b309f917162e2821495072a9401c80f6950312044468073118929fe55587a90c7129f6254855694f7126453cc5690aad019e0338069087901ce223807308790c8e559890d064529de55989190d2d29c61f7809f0e3529b63268e469147177412d46e38bc2295c12d45218a42228c0f546818d021b8a531c4611a9529862b887fa8b8f171c10a46e995621b545be86e883a33b2c76689fd03a120ee52a894a88ab20ec5878454947b2ab443388190c1121861838a3d0631214e4298861157d297e239897710552096409882494bb022407f4a598dfa22f2529cab111321624077c0b30a0d03ae07580ef071929362c4850894870a0c1304a418506029413b4a3f86ba252a4abc08912ad226644c8ab0947b2ac40cb8898873b0b5c1ce4a39832e25aa51bc28705022af2518c097025d28b6141818b12d528ae1db8adb076516562ca80570759289e1f38696907b35b41748d6a82db20f40b68a2519d105b60b68d00944b33cc67a8b1719bd203671283e71c45074676581d11d991b8e371880c94471dfc42046938d262df427a475b8682111c07183b48eab1d543ad81ec8b4717842d1869891e312b44784a21811e0b9412d4a1f8b2616243114a1d92ee11cc1e780df083d20ee254883a942f071c4444a15954a11c401f863c846b043411a46a7955e1bac5b786a6935b07ac26b808d11ef26b44d788f70175276e75d89db1d79086645682190df108f60bb823d03fd1a0e72f8e610c9a391c39340598d0601645534a13811e096a503c26115ca098a502caad1232265c3604a03884a2b9421349138bb6) (q (ReplayFast.packedGroup 6 0x257c39e4adf92be39024f1c95f1c7d08be11789e282db05b44f142b79aca0ada4c4ccff131128fe48c8a3e9503265c5404ad195a22aca2a0c2e90a8119ae3358aa495532b7c55546638cc62a923fcc7f915650e661cc8ab2881f103c55946818f561a02412c6f510491e1e0b087868a0b007c282473782aa1cda3e0c4a50f81237e1ba88de806b02fc01a47538ea62ab23a5c0c30e9529c65548ab08c5702f453845838b0618aa4c7caa7026a263a5a1c08304b50cfe04187188653079c19f832896830ba43664ae5810e01ea049c09315c90a3e1478aa49547023405d4a7590ca21541ec48bf95463b2a0a0caa7028222fa004ca7500112cf62378b338b9a105c2348a3713490a3e14783908de3352c37843d187a2135a57fc4d713490b4618787c705a207b22cdc17f04b5057e553815f0b35262e4c58aa495a3172416e85b6957715642e689ac951322dc47c8aba927f1ec407b48b5861e2752231c4630c811c7e5338a888b07160c230871e8daf250c49f86e885a3230445a86d6843f087c1684a8395060c720fec1ff15a207f2513ce19144d042e089810b15792316462844689cf2ccc4ea44e198e2050c6374147955e139c57f84e0828b31bc0a2814684d309a45534b27964e18aa410c821040205fc27a4acd8c3e2bb4125452d8a5a2a9a149cd411a860a4c5664b3798862a946668aa718b2235c0d84b35861204921adc03707210a5e6a08d4306b60a5c1498642966335046a1829705260b5a597c2c91d852cae02186d2964f1f5c38f4b2581ca07aa591cde51bf2193c56e418983121b4a590ce0116012c6e2d2825a963300cc0f346578cae0ad44448c4285670bdc1594b179ac60ada290cecb0a423b32589c39f13f218d45524607945a181a462c07300c62312588ccfd13112c361dd890496171fbc2904b078822112c51b825e9607191467a4ac587de2b12580ce17144d09a6184826884a7094c3e343d187a228da57ec06f012a16e257dc4810981073e46581cf07290d961dd836495471e0c7664429850610a24d2c25d15fa097a48ac4631a451966157887f0cb22a9c4d28aa312291f5e23186708e470c743064659855e21fc3eb43df8cb20f7a21ac4350e452be66f78e0095ef19c40db4af59c2e289c71d43c99c1a0f2470748a7914e289a579c3d5148d1fb633f87ec95e31f1c1d44aef90b22a722bdc57b15792bb66798cf5048a08244004aeb806e07e2574ce4d0e9d1836223844306821832155cd5f05552b9e2318d231a692b9603f86c695c70d1c21e4ae1807a0f041c848a39ca21d7c3bc89c1138e1dbc0558ec31da218a44514ad7850a135c16b83410769051e0a38abc845b08b402e870295ab0d1c19445c785ce171a439c873144d1f5e3eb8aa6872b0e5456b83928faf028c56a47838a5e14c40f542e185c21f5a376ce3d1c9a10bc72f405180a202fc3c1461b8c36079a01ac035005d14b6051852c81d7030c37a8129154e0c1407580b48d7f1afc3764adf90fe18ec5b5862e8497092c3278722914b22945574add8e421c8a456c8ad12d92b6e2968aa693bb2acc52d89dc8ba7174c46540099102002256cc7ff0c1d29a604b81ea8e9329a4348466b8cd61d2417a44e389c62aba13ec28504f9254e5558ac1153d0c5666f89528313062418a4ad58bc61362439cdf91bca193c4394ad392f61b4a33ec2e90cf9254e31689528c4318844514acd852e07aa22cc45d03d6396422c8e5a9077242441d495388c622740d848a79bf237bc70088a68993396472d845d12a613220c1c69f0f8d05a60c18168900f0f6437044eb8c0217d427548019002201c0f648f182de23c2563c6010be61a42151cd410546350a2cdc5990b3619fc5a9868684fb025c13e449782de125a55dc30f12652a460028598808b00c402246638dca198c369483d98de252455181ea8c370bf430d47338e660f7a406c58d11951d4e483899713e50b1617486cc836334240d882c48e472034391473d901a1d4a206c80d081907260d881c8857f20340d88d09107a0afa125c1b11a12092a2c1c1b11a12160a166c80d1a1206c441e82cc8c5b06c431642bd83620af2088c1b10221118e68484628923342439e400b9a12002c68a8d2a86c312441b043df89220f7a513c80d1c59278e6848d1293133424688495f901a38ba455c3950456039426b428f91560a3c1ca48ab930e19cc36946698d66216433481890da519a642c866911560bd2361c2290405011602286c2851f11cc14748f995621e344f78aa8917f025c09348ab808611cc1c648a582fa172c26f429f9a1220340d88df9053d228e2488735114922860bb88f90183030413047f58bc2023c3b1460783160a0c30387f504ed227e01583b8909f264c42946f18de20aaa0b8c03f02e120d65598a5713b9209e2408997087d05c60b8857903f11fe63478b7f144d1f9e0408061118905a60b48496871715e41c547af956624344f1479d82fa228a31fcd3b0c7d1d2e15786ce8b3b1ff443f884e854f172455985e10b3a2e0434742a3854e0a8c0f546659a5a34e441a4301807a0e3a002c005155901b6555862f00da0c02271c4e71606138a2ffc4d70ca110562c08a36860321fc5534251807a0f0413641ad807a145a0d5c0ab1d8500160028399156506a6559849f156617d41d2417580860e32036c94d0c5d) (ReplayFast.packedGroup 6 0x1b9c4bb88b70b2603ac0c780050b1a16242c08aab154a03ac11e8533042a29541f18816842b08542e684050bea0f8c2298484842b2ac446d88dd0dce25dc45b89330b9a024435487fd03d210141f1847f073217d4051839b10ce0c1c147844b058a0b6410a8a36847b17341f184b8831f2a9c21484a5093e150c299818f14aa0e620c7c18f126620dc2e68a8907c6114c2fa85bb0b72219c1c380a51332264c4468597069e07a411e859c85972ac4187893b127a0b2a11ec78f14ea0ea20c7caa710fe2ac446d88dd0dce024435886a90ffa07a43c7831f0fe619fc3e386a702fe063c33e823d03fe016c322831d0b9a026c14288fd017510a62e683e30971103e162825a880b2ac446d88dd147e103a1cfcdf91bde38043278b00873717d44cd439587362a0217fc39b073e2312165c78d0dd104b655380bd02590aee05a81ea800b0da44b2800515590a3e1fb8405088509c653a89e0800b2a940028aab0dce25ec36541b585e202d2036c2bb05950016556800506ea2594552400586ea25944bd8aab0dce001442c86b300da2cec558849f094a0dd42b8898b0cd20a3c021818104e20e3431388e114ce237c1cf839b116224cc3c3840507ee0c3c0da406d800a03ac03682ff1556001403688131076162455842ff955a0dd42bb85710aa6071c17e8aab10261fec1548639154a2a9c31a85f507361d1a154caab1026216438e406d81d60dd42b88553038e15dc17f40058b223794666822502da002c68c8d250e7e164c5558589055212941ca846101d616ac2d98d2d1a72353414c8df90c9e1d4466f8ce906ea150c036846d0b86262456582b713ca381470d873d0ae216342c085a714aa127c7548ab1099a3aec76c8aad1cd62c4c32c842905d20b941738d55154a0aac37383fd1bda1c04456881b146a001470087fd154e2cdc3bd8671032e1e343ee81b70b3210fc5208686885315c457088a10c1a26bc0f582d706820e4456280370a4901b6555858905520e542c9854306ea15c42c0858d15c216ac2d385a1154e171c5588aad1076206c52a806d0dce085c3fe86d7127222c40cb844512d62cf404884288b8f2a9431588890a49168655686f5132e1d4c2788a5f154914fe2fa8ac4872b0dd4075839488db044415a865718b2310c3158524872b15c4570858d0b022cf42368395071a171c16f880d006e17943d3446d95760eec59e8904855303ac1ba85770ae2154c0e3846d05fa16241548aab0ff6164c570861b162617d40508659158a178c1a7839b09ae18d413b8aa5032e1d8451a86e888db2ab40758375155616242b887fb0aa615dc1548593038e0bf42fa861b014201b45528a5f0c561c6c55380c312e901b65588a73135225ec373838707ba26544c886d7133a065c53a806c88b311bc2e242a981d60dd42b88553038e15dc17e82a8887f391c1ba864f15c22c0422c8adf0eae39444e08e630ede271c0558ec31da218a41b182bb05960f7c2578ecf1d7e3abc1ff8b230dd90e8e638875518dd0d7e08885c2864b1af43a242bf9c0a073e70d89e281db1734047825e81d714d429f88a5155a15141cc82bf14be0c940758aab102603b42d885a9155a162455885a107122174355870d139a04c605284530b7103b641d835e81d70afc2a285350c6a03b401f8aab07320c944098aad14be16c42d4853f0a8e04c42c48ae1073e0e8c1cd83bb156203ac41d8a9d09e2073c17480b515010c962a282bf073216c42d285a90c1614fc2a3813105ca0c940478b1b02fe05f41728a55155a297c047854904be25a455585810b1228dc55889a90d4e1cdc21f8b0708f22a9c30687050dea21fc00188db10ce146c3e3869f0ff90c9615f8aad0a8a297c555860b0a6a151c098882b0c6a11b4076829d06491cde556883b147a236c4618736857f0e645558aa5057e204c58142bf95562a942c48ab107322ab44bd83870902160437385b10b4a16a43058131057e219c247883b0e3a0ba4583848508862a9c05286390b2e1ff215fcd55199a310c15a863315562a942c88cdf0b8626246968acb055637e4112816d1a4e199458b89ff1c0a22a4005873f058e1d3439e84611a32162455884cd1d760e64556897b070e12042c085b10b523b64735860b0a8a04c46f2864f1bda38045808adf057e2aac552858907321604556897b070e16a430585930a8a04c44cb8aa70dae065c4b5829d146e11a41ca42bf9c8e39443af8779138e1a943b788ad154e316459b88d70ce206dc59186ed07fe0b247618ed10c520d8c16182b107be12bc7678ebf1d622ccc2178395059e0e6c1dd82bf00e60912456c74707362ccc1ca45a1955a2aac37e86fb0fbe1bd455389770712182446d87db15f622b41a785f501462a4a21fc8890c56186a0e7c5f5158a182c553852d1112028c17c861b087e073c22d810f152a0b5a192c635007e1c0c03182e5016a03b45568131073e0e8c1cd83bb05ae03ac1f1808909e2097c2d08a81154e025c1924b4587c60594221412d813e04b2581caab155a1b9c54f4071809a01c2451cadf11450f5e7298e6287a308ec003429d946e0f5c1e8429b853a0a6c465495f8042025c26c4743960633ca377caa7026e1bba11ac013002a08d210cc8db02b60862163c743058d092612482c685331d0c14c436184920a62161c36105850aee1b082ba8e7b))) (q (q (ReplayFast.packedGroup 6 0xc8c5578aa506ee12945568ab314aa243434686910c02206c37a881910ba018402a85910a8609cc1cf83bb14be25f21cfc4d703d6026c21c4273954a06e42b8803f05ca05dc36140618b22150c2528aaf06462acc52a8055156201840c984ad095625c43f782b311620d740f781e7014220a413982870506135c18582d70332161c31a43778b2222e2191c323167e195a0ccc3bb03310c8e2c885e2862310343ab42a38ac20efc31a41cd87760f040e642a189ae0f2c51b429b83721e44113420b942e079a0e6c2a1053506661a083b6820b0abc56d40dd96020e7c1e48105054606da03fc5ef090e145202ac3690cb2164402a84a500fe2a9c02b847f0b762ab406580cf155e131c26580a30612049c2a187ff123607aa067caad156624345538a550d22180405183090a861362065cab310260c8a03fc65900aa12942c883391aaa193c696846115662ab448689dd1a3212443a086f51cd63c0c19d8aaf1d5229544b8868d0d22206440d860110ba37e42a18de506c21d4403086bd099a274c56789ef1c8e3aec1d18ed900fe316408882d502da349469c8d4d162e27947028e1b0e7a228c18c8ded05562b2c33f81c908ee311203fc0a30612168426c406195620d340c98b0b09fd015632c8ab30b220874556890d0766018455686591566243410e833b0b22015455289f30b8a150c26b807f03322c7c4b187370f7a082c135407f8b2219645598aad121a0154552854313e6171426b89f9043a0cec3d083ad06ee033c4b186e90e6e0c443ff81eb0c1e09ac2ad85fb08660734065807f01b90186553805708fe028c18485bb024e268c03084d708722abc3ff882903d617ec2f58377027a01d42ad80dd119510e6275882887672acc409825394b6125a0cccaaf09ce263206ec1210ca1015655686f50cb22acc2c884b31026150c1d9805501ba2c7c0b38335065e258c0f384d701061944174862f055e1ef4105877481bb0ecc02a805700b2164432c8ab309662ab440d8543121a087419d8aaf131a27ac4f4861909d629bc06e84d7087220a43d1809b0142000433681ea81bb27a44f58aad0dea034c06e85c512fa175c4bc887b0cf2066412944398dea135c41480a5013607ac3ff82af0e02213c31343b38b22196455984b30a86204c10e833b07661e841bb83bf077a258c18882f705c3135c3ff81eb0c1e02242fd85eb05c2194217bcaad0dea0abc18582f70e020ba421c85d90ba50c465598aad0dea2434557898d14aa27ac4f4861914de1ecc18884c089672ab437a86591566243410e8591092e221c2f08a5b155e2c7c19a896309a610e62c884b30a8610b626b866903d5050e55381410285032e3ff83350a861e841d68ad70c1e07ac1df83bd0bd610e403f8abd085a032c328442d81421ffc2a183ad15ae154c0f5842d00fe02ea3a2c85f0dbe1b3236bc0e10dad1cde15786868dd32acc23646d781a613fa35fc481070d1af655989090f091ac6142825c8d3702e412c468790be1b64380428b8516232a342c1b914f10a9655689970dea199a0e9c8db158107360e981cc85430a9415081ea8cff08c458845f1956217c4542467d954e015c184852c8cdb1f240b581e68cd73b6431443b381a603741d94669811223da32cc659167e0da42c885e28cb30da42c888b88caf0da42c888b88c8b17d419e425393d227ac129462780b2015c34245e383722ad22c3c4790b0d171e1a783b28b8b034c06e85188b7b348444582aa8b77034c06e83b88b6f2a9c0998a3089670a0c25945a181a60374515452d954e11fc29644c193d227ac55686f509e2264c4cc83d910a613022a9c4d10aa516762a1860e8aa7183c06f860c8a87013c299c3c10f41139e55286e710be1fa433587c6839b07340f344c1941e1a6a259c17b097d11b6409885708d9125e3478b810d1911b63668b5b0d2910fe42c84318dce1b3215bcd4b056d0afe4f282be8287050c0f54405938e1a921f4ce1b0e790dae172895086b70dac1ad439b95621eac3fe831b08610a7e576829e863337e43278b20861f0b9444a42c38ad205f42ee84e885630b0c158426f800a2abc24f8569114908f611e87c6828b0514638426584c6154a002c0051559057e0ae815e848f1f1c353418f941227a434e40058b2203ac002818f0b12091c5968a67156225dc45b826f156209941818aaa84cb2cb413284b707362aac5538389063109962e685b707d20fac13185cd0b7a023c1728aab07120c64553839b02de099424b426f8bea0e6421483e3096a12dc2a1830f15562a9c1c486f510ba1aac3868131826224ca132c26f04c90c664bb86bf132e124c2604247831e0b942c48ab1000a25dc2c980eb165a2aac1cc8a551352023c2e6879d085228844b484b50a8614cc0bf830f0d4e2a9c37a887f10ce123c45e8a4713a20c7c18c869f0a4a00cc12343a993fe38121cdc5cd142e0b7419f89d8800f0be4003430392ee1cda177c2ef0b89091e172824703f61a9c18188010fda1f1a18fc7fd10810c661028b430ffa07a40bf8318861f222431581e685b31f7c3ed81e8831f2a945558005031e259a165cc71096631ba11ec6b1129e24ca10ac1bf11e1063e5528aab0dce00144bb859311ba236c2c48ab1031e27542738389131607a4336870d014a0b2c1f185f50b71063e00285891562236c46e8aa51556) (ReplayFast.packedGroup 6 0x1bd4409887f103a207c01c830e8ad72abc52b818f15e5070e05c8569155e070c4d484ac83872abc52b856b148e070c3f1860e895b2ac4256859e8cff05941e7466d8b122ac455685b1154e2aac04186f5104a204c43f881d0cf6005418d89a9040a2abc1be80a70406079a1cac571007e2494128838f016a0e5217fc6c10cce13c41ba84730ae200fc492838f123a02d417f465787b215aa105c67504150a6e0c3829a8c6b037c069888c8107020c552449d8b220da445c4083955a0aa202ac61b15610116556804505522a9402a8aad05522a9402284730b621694047841e80ab2ab41b48a5e808b16c42d285a9155a015448689191242020c553847f098e029c1548aa5138a196433a804481072ab402a892312422aac40985d280ab2ab432b849d154e2aac43f866d09e22ab424e8aa71332264c55588130f2a191c041805514ae16c42d2860b0c22205417886cf10b61a142a385350b0216240758ab1138a19fc4d483d912ca059411d86350d4d1a1655588130cda2ab424e8aa70c2a191c59f89248caf2a94154459f95620d342cf460f940218da24ec66d09e22ab432380150b6216a424e8aa5142e195c4cb860f01ee16e232bc685155a19b43238a170106005405e82630ae22aac4098015155a195c30d8ab10b1229f2342caad0cda191c50b80831556204c00a85b1167e15c432b861b1562162405c851b055e16dc053833f03cd127655682a880ab120455682a9154a015459f8aad05522a942b48aab1026169433b895b10fe207433f82e902f207fc06284e880ab2a9c50b85691556204c00a85a50b522ab43058611167e195c30d8ab10b12244405c851b055e12744c785b70dde01540f5449d817a0434131849c8caf2a9c2d885a90c1e03dc2dc41478cd20abc56d8279009a02540f540b98f5a155a041c66d155a191c2d28b3f155e051c2b484df01720aa45528685167e2ab43368647155e0aa455285a50ad2195c00a85b10106005450b860e8107285c08681e701061b1a342caa70cff2aac40985b10b4a182c3088b3f0cee256c43f881d0aae03ac4e2831d0072256448e466d95562ab43738aa50dea2a9c1b48a17002a19b40f380a704c6030c409867f0ae21a143bb82af0b6d1a1659f826f0aad19fe00a85b10b4a03dc4e24679955e15a432b466d95562ab437a8aa70dce2a9406185b1013e1c6a32bca8d155d183e04c809f0cad17164258aa681ef19642288656808b005455682a9154a19641318aab102616942d4860b0c222cfc228844f014e04340f381ef0066011418e80f70df619dc2e282e90ac624fa07bcaa51556204c3fe860f129a1ddc34a82e901ee02d42b187b08c1f065c059860f028d19a628d82af129a028c05882788cb3027c11a458f9516163a32bc0a703cd18d60bf878903fd189e2c886848c37295c2ec45058a0a0a3414a8abc8c1f204c0f4877f0f020c7a2f7c99307a9176648c894a8ad721142b585568ba7174c5554015865a005c0088015167e186a2ebc67705d22aea2e9c7fd0c710f3602685d3079a0a822e9c3b10b0228da2e2caab102619dc4ad82e9016916ee16f82608b3f2ac4529858904aa07ac023892a8b3b295449a89371252291c344877e8b0f164c2c486d50f1d15862c588b88abb1e3c18f455385ca135c2168177097d14a6557817d0a5114262d280a702de023435844e7816a0ba433b406180c22aca269c2e910b22852267c5f50e8d01ae03c806b0885132e267842080ef02542678076898f007c00c8099063a110a03bc09500ee108205dc451013204cc05d44c180b20952259c5fd089112b61a6807288732acc486868c8863204434443c98ac615521dacaa7013a2cd21d9c6bb0d110ebe1d78b2d07690e8e1e6859e801b003416e80870d8d0dde42c85dd011a0bde17489ca84eb031c059827485eb0ba40be81f885c3204c4d2421d956629cc53b420385ca225a0e0c6e715590696552808f05ca2852060c1770182080a0a1c9790e55035e13185710ab901061b4804080c317cc19e404186ee010403084a501962ab2030c3771566010410e83b3121a2ab202ac3430a0d01061bb8ab300c201542c88aad121a0694553805703820c241708b390a5a2a9442f897b0d7e035c4d183c109ae028c09387ff07460b5c0a185eb0bf604f403a82f51196010432842e18b2222e2151c47f04a9070606181a5154e015c13441239566295409141a58f3e2ab437a837715662434030859105ee129424c81a503820bdc2528377155a1bd4559890d0b2225dc333886709021e5c3e583a283830bdc0308b3900aa18d415182e0834b2a94215897b070e150c559890d154a27e40cc84d71332264c39b885f0dea1ecc06786870e4a0e8c3de82f50c02065c330869106ba294452581a50ef62afc0e086dc85ef164445c42e187820ef41dd82f705c10e8e3ff81990b39089e0bd822709b9048e3bf868c8083048c020439f92ee124c382437780c2127c0dc826a8127024c0f340d781ae268a113c0c50166089a049c10d01250c8e1d880d781ae0eb2139c3430a11033e42f843080c32abc2c8832315660184067806108ed033e5538057155a25ec48686bf13460eec12a80cf13522ac2030caa50cfa2a945578323156629542c88377094a2ab437a890d0d1a1a4440c881b0c0221742a1806107460d04139839e8747)) (q (ReplayFast.packedGroup 6 0xa841d840498092135a096c091121503de556806716ea2aac05e8923070e12041ba85b10b522cfc0968015155a019c05e820515620dd45ba8aab12460e1c24080f703ce014c12a412d954e159407a84ac81ef00cc28440e9811e25a410540bd80ce00cc00a85b10b4a16a43058611167e2ab424988dd0efe2aac37388db06ba2dd405e8387123228cc07b8aad16ea2aac05e83871232237446d835d06ea16240748aad1556162424988dd0efe1b9c46d835d06ea04bc2b88a7c81d317c40748aa70ba503de558812f025a04dc25e8aab06ba028c07b85b8825b2aac55688dd11b60d7455385d281d311fc151804d151d02f65558aad0dce237446d835d090225840748a29149e29240a38aad12c2124c46e877f15561b9c46d835d06ea0a94553814f025a02f45568aab132a2644240849311ba1dfc46d835d06ea2aac38e878f04e1053e46e88db09261dfc1ba8ab10179051e0a78a29155a124c46e877f11b60d741ba8147068a0a8c09684ac828f2ac40968146829f2a9c2e940e9955a258455586e711ba236c1ae877f148e250c55689610902124c46e877f1556236c1ae8375029e113422584ad01ee04bc25e858101d205920a7caad090a2a9c2e9414795621e3c2ae89bb13c104de4248586825b081c029812d03cd02f62c48481040e2aac1ae871d0ffa28b417488550626084409b817f017a2184142834303d60a842f6413784b6098404381e700a60eb41d88343054104be131812d810e043c2ae40f78896113c2b1851f01d328dc2ae817f0b75020e55688dd1556236c1ae890d14aa22dc07486670902020c0bf8055154a03dc486812e81ef1dfc249848b148e043c0ce81cb0122106c20880870d9a1114002826310aa21942ce81bb038a12f455f84470ad2063c4df4083955a243455588dd11b603a433388b714aa0d741ba80f7025a2ab4486866709022954172808f01da2134485896901062a9c2b2869f15fa03d425681eb1352000c123412d825e2a9207bcaad11b623742498207026e2ab44868aab11ba236c0748667090222dc52a835d01ee2aac55688dd11b60d743bf8091028e04b43ce414791d60d6207bc4450b3a114c07b844301462a9a09bcaa5010603dc553412f8d52165c22280a5126e114c2dc412d85d21c72087c17f033a103a07bcaab06ba174a074caad0dce1bd43048aa5154e081c041406780662aac0338967154a00542d280e9011e2ab437a8aa712d2082c04e823481d316940198aab00ce259c552805502fe0b94047890b109a03b42d88aad0c16184437f86670d9626842408893143a107c04a810f03d60cec11f803901e6053c01680e900be147c55e83af0b020e8c1a6865b1562153c4d489f10e06284435a40f5889a0d0444640bd955628e418f406780ce2a9c5568919002a16c42d4847f098e029c0418aa5017a019c5538aad123211fc51d8923124200cc2d885a91556182c30883690ffa1d842ac848501461c8c157844d08960f3413c40bd95562ab400a89190b5216c423f84c7014e020c55286e714760ba433b40838c56082a035c5890aba2ac2033caad1476248c49085d280ab0b9450940458f122332019c033008a2aac4098aad167e01540338083002a16c42d286590416003c05380f70116132a02acaa70dea18e4502837506722494557858900a9019e55680331232020c0228aab102600542d885a9167e296c07a8a730c36291c55789b9136e182433b895b05d201ac5538067040a098c0b8820a80cf2aac55688131232296c5398a47136e01ac55380a308fe26e430483690c362abc2b482430ffa179c33482af066a2b6c0338305089204bc1d580bd04c6155a07acaad1556204c59f8ab10b1203d40228b3f1562162431b80e10be20d3455680331232020c2d885a90c16184423f8137025a02642288448825b11fc1a680150b6216a45558aad014e07ac105804d013e04b447786f5098a1b0207acaa70c720da4492406b8c0a174a033c47f028e146a019c03315562ab42d885a9008a102c2dc80a50e1a104c4868083102600540518aa701421bd44128a7f04c60e7c2b8803f0b72026c28b84e68067020c00a85b10b5200cc23f8659098e06d2019caad0552020c022833b1556204c2d885a50b522cfc55386f5104a29fc43f86390cf619dc40e82f106aa0bfc240863500660dd42a2888f00d6029c33a808500ce08143fe831b0df20d3c29f4067956217c41a6806701e900ce0228b1d154e2ab4555881314fe19ec1aa80330e0a16a42d88045167e020c37a88250c7219dc43f881d05e20bfc31a89931332120442d8795067600541ca8493040a12b40bc85350cda070c022833b1556204c00a85b114ae291c1ea818f06fa136c0538b1903f1070e557837d014e080c0f341b5814e082a035c45100d6108a0bcc0b90ad22abc4d4865680672ab42d485b1008a2a9c59f8aab01061bd441288130c7219dc43f881d05e229fc33d835505fe18d44c989990902216c3ca833b08e60e540e18aad08e62a9c59f8aab0b5216c404186f5104a204c31c867710fe20741788a7f0cf60d5417f899310b61e54022833b0b122ac4336856b155a11cc2c085350b622a9c55580830dea2094409887f103a00542d2860b0c220df4053830f036a05e401981fd03ce08ec042867e836b204c37a887f104a06d2187c473104a) (ReplayFast.packedGroup 6 0x119202dc05b10f903de046825c81df023412c40eb865a0db2074c57104d9038e3178b6b0a35034e4098548819b030c37384d48193120433340c18bba08ca05eca55087102ce2b3849f0f71029e1f3890d1405029604287188127159c0ca4089811a269200bc5e10b9a1a62008c01700220bf42fa843c81071eb4555407b81de13f203bc8af12d901ce4d48aae80d7135c0f584bf015a25aa031c819060d015673083fe807b0ccc1cb403390262572018c3090b6d00be5558aad0dce1254067881b0c95005651685f6800b2cfc0028aaf0ad20ce4452400d947628f2003c2e90e76021c131805a800b0da40068aad000e15c401985a50c16184459f802f000a269400a890d039a0e442ab80eb03e607d412d40158b4a00cc00289a5005e00342b885b10c16184459f841f08d210542ab4005801a00c400280070ae200542d4860b0c22021c04680a703ce00dc13683bb006e02345558aad0dce15c4033896b007a1c0c42f879f0146251a01ec063096100be0068031000a001c2b88033002a16942d48aad0c16184401e8087163a023420480a703ce00dc1c7806712d6015401b8aab0dce217c3cf894705ae00bc1df81770166045408085bb00d5015638180af019900f601985a50c1618444d280670b4a00cc4d28aab155a00c43738005002a16c42d4860b0c22015401e803707060a14140828709ae029c06980df03ce132c383807b12f6168416d8581075e040c473406b86a2239a033c28300cd0156003857104d900365558aad00621b9c00280070ae200cc00a85a50b52182c3088b3f04c606fc2a78547124a027402a800d00ca269403581e103ba2c6a035c26d00cf0a1414e83d307b607aa006c09d001901560bb828304c20ba44a34053945a01260f582d7068628aa018c005002a2a9401880330b4a029c0448968806300c4315826280632a94002801500622a9401a8004806318ac0f34005800a001c55380310a8a15c41284005954e00c42a28547155a001c2b88033002a16c42d285a900aa014c01b804900420fcc05381e700ce24344f986350009019e043844d099501262d285b10066001c2b880310a8e151402a8aad07e6019c024806b03d5014e308860b0b4a00cc0038571154e00c42a3854500a601545558aad0dea01cc2a28571077609b2039c589156226a413681cd134a0244046808f03d608340bb85d70ae628bc51a8a9080d7023403b89a480cf2434002841b15fd0156552803f00aa11c43244055954a00fc17280c10859014e5538031155a001c2d885a500aa00fc01b8aa512f60124029405588e615142a38571006616942d4860b0c2219241c7838d039a269404681eb02ee12fc2dd8aa5101a0fcc3818409018a0d42024c033002a169400f8023014e079c0438afe80632aac55686f5000e15c400a85a5167e01240038b3f155a0dd42b88033002a1694555860b0c22155c4928263010e0d5c4d282e9039a00c458d404980aa28ec382847306d2012400d84d705c2021c131855680ab2ab42b883690049006e2b88019003606b2029c473063a132c213808d0d5901261dd83410a321b242398904806307741364025955602e431c4007806600542d885a50b522aac556860b0c222cfc033808300622ab403388dd1556236c1ae8b7506ea00542d885a90c16184437380bd040a248c1c3848101ee26a40398aa7000e008405381e700a61d6c33b8a3f1322265442a886514ea292455f8211064629cc50f86e1032e0d3c4b58025075d00c65528049154a01540bf82e5011e242c4b488dd11b60d741ba80e9142e0434102809301fa1dfc24981eb00d600c2024caa705ca2aac0418aad011e03b446d88dd06ba02944b485d3155a1bd41ba82051246098c0f38667097a120407a856300920a841d840a5811e16041408a3702ca11ac21140318b42271407180d9145500961e28a36800f01cc55380f713522ab40338b75155602f449183870902005410282630dce237446d835d006616942d4860b0c222cfc01285a5002a00cc5568067017a08140398aa701d22dd45558923070e120413186e711ba236c1ae83750b6216a4048808d06561a2405180a7128a16e40f380a500a6112c227808d0c16184455d855912b200c438182010a6a147c126865b000d00964d28025055e0324367880b10aa219458d816f03ce014c05181250b022d144c8899507ba201a092c375097a0ec42b182a0804b2ab446e8aab11b60d741ba85a500662694553801504c62aac556871d01460ba442f8b1b121605bc0f38053024a049c012807d0cb607ac29a805f03f50296174867680e703dc4d48aad00ce2dd455580bd12460e1c2408015040a098c37388dd11b60d741ba80330b6216942d4860b0c22159407a812f01ea12042c48a7d069a09544778563088e0edc03980a502ca011c1d382df025a07aa097c12f0122023c1958689106e029439786b908be1f1c2dc843d1016239433988e90ab226b41a78959133a28a4410412f955a16a42d8806716ea2aac05e8923070e159407a8993133203dc4d48481040a237446d835d006600542d2860b0c22269457e80a703ce012409785810e3a0ba453a82a116361e741d7817f133e28a4353412f80662ab42d289a5040a00542d88aab0aca16a457e80a703ce01245ba8923070e120413183750c16184459f84bd0ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c693873e81ff0c1407f4343956212641a145518bc2172c103454f921a2ab22a6c7a90c75108655689810dce0e8a06fc33701be10822a4c7ad1061082610488be806700cc55386f515590c6e4a484e10c86187a17ec7290d0500ce01986f5155900ce23f80a30bea0bf406185490a9a2a944c78aad0df61bf448c831b0a060f8c2fa85cd09ae08bc05d8aaf006601aa281c0230a0515363738aac8a932ab43738aa5002202942a484b704151526002842885fb0bf455286e7155909a6553805704d10bf62a48aa714e618ac0518601000a080c17e83690a4a15da17ec20305f9152637a8aac85770abc40a41fd866615c415d41ed9c661ca40fe41b3955e295c4d481b303da2dbc3c3419b954a19bc0cd41bb850a11440dd4547800a21422a2c5cd067a001425485be8a73289c6fc872085fb11fc17e4529868a02f228dc65d1061144655286e71315032e55980cb17021eba110cab10316144411045159562277c44d450b811e14ea22ac36908a914266fc864f0ea1140e00e8341060d0f262c083c889fb0cfc29244f9861a145225fc177097d13d63138aae89d32374340413382662972273caab06ba174a1b8c34706e20eb226dccdf0cbe114a26ac665162d133e4b98aac888b2a94373844484830ffc4398240867b180c59f833c8997103c59f849c898b0dbc39144b1803200844d641fb863a07ec0f54315862a19c21d7c34f075d01be04d806f04f1111e2238a92895b0da42a144a390aa219455f449b8c0218647194497808e07aa246c9a900650d0e55883430a1e04b2245c91907ce2a82244c74d1bf2381223ac0570b220eb217ec1e705fa2b8a008c47f01460d1c008446d856a170a235c6e7153d11962b88556874f2abc45989ed074d0aae53182aa88a733a458843a7874e2aba226c08f04be03b4543421d935208721edca570bfa2ac44d483da888f18041f385ad0ff10d96011801d06c911165698aa488871a4c557443f8f5a29ea21ecd391a9910ee18a8af680df01bc04a8442884f29543fa441f87ce0f8c3fc44158a4a10a2209c3e30b9a132a208c86511e5009e04d8026881f16441b485e287e72ab4486897286cb0c74199836487d711f455e43db8c0217d434c43d391ba1bca127c24f15650f361ae81c4878f15642b8801b161a07aa1e2c5db13850ece3e38a7085b707a424982da86d70eec1b543ab9566206410e43a78d3a2d8435a43a38d922de4365430f955a2604187415f90fe057a190c283064105ee0bd8a42873f18042d143958bc2172c0b8438d82f613a21c1c471007e177a1bec36914c10dbe2b8836904a10db610e8ab0845315c41148702818b031427f436b86660e4a193c567064d0d664868886868b12944d4848c865f2abc1978528866315c432e817d15d50c7e558857f0a1604b2187c4930d91049623a8124860f0f8c18e844886070cbc56a42ff8042008c1b482d70686162451542f7838e0dbc44242f5956626a441a419d920620140ce40fd8912000c07e42ef83720daa108c21115650b7e3bf883485b704e403b42a586360872150c3e30d19048e5598909024508463bf8a57042101165088044853b11fc1a6859484e32acc2e4849b00c1097646381ea808b0114557424f94e607e45b68696846f0ffc0fec42f1cbd06ee04d8aa281bf037c07384dc83070ba4380414394fe0d52098c36f0f35043e1aa8ab281ef2ac41a6873880c7177407b4027803e00641f3831d0b7100365558aad121a127c55784a9156216cc252825d03762964252849f155e29542548ab1155a243412e8977116e063c2d384b7096a16ac2d9800d148e08dc03180c3021a199c55384811326009c10285d2804f079c013875b021e1e541ea8a0d0285043e04782e5134a096c26b817f00061a9c0c185d280c71c5c11b8aad121a127c5578a5512ee00342548ab104ba22dc2d384b7096a16ac2d981e704c604c4556820b154e1bd41c48063011e043a098c60903d2199c240820b11222a9c1e382f103fa1aac098824e83fb023c485831d0c1906ee556815b02b207f412a834f0375050e42d8142846f2ab424f8aaf09522ac425b84b50b660dd42a685390dfe030c304827103ce08dc031427181421c6a0bac36902e909860868233154908be00284f8826f054409b419f845e33cc0b68225199a2c5467a414f8812053a087c19f021d0976486830284ab0e7c556424d8e8a2aaa018c031154d091e42c82f68487217c17a4077935601da11dc46d1555033e0678aaa846b19145594233887e2aaa10cc47505dd063e0c78aae8013286c004421195661a645bd868c81c7038c5554207948a2aca052c3eb0149018e3d480628177022c05d41678946059a101c373142d07f60aa821881fb03f472c41fb811a132a0fcc9e7156507ce00e801904890786011801f04890776199844d1405016e272805b03fd011e1db80470759072e3e381ed118226720e1caaf02fa070a0e2c6a10765070e2bc85b48377133c55341b58aa22c3c2ad41b3955e26a452b87e4835b38cc393419d94321bda0cacab3092e1a3455884a5087505e64d489e682e3125c559414f8676101c2cd84f4828f2abc2ee8aaf066214a209bcab10f1e15744dd8622825f3b3c7818620825b2ac42838b090a0504962b78912822b021c12d4103850608a40d940ef850a03ba07ece5b08ba) (q (ReplayFast.packedGroup 6 0x19a60558ec48cbf39443ae45958b2a1d02248c4910e81196e2ca873e8017002c39f465989221cfa32bcf030e61194678187328c933c1439846459e0a1cd2321cf050e65055e0488688826f055c09b455b894a156a06fc0df155d0db624f836c8c832adc555424d849a2aaa10cc60b043105560aa8aa484cb17ec13245bf8b7e2ac20d8c547036118de04188228a8f0ad42a341c983922c42167c40d0eb100f61dd803c859b0b3421782ce8ba71bf45a04031806207aa288caa512f614422b7caaf02fa177426f423b955a08ec2c58641102615c42b7867b14fe0d543e28369004915be11d8653154d08ee2e986410ade08ec3cf45d3955a103c31b8641102615bc558800505ea248c49085d28c6f18dc3c98aae8aff002c2bf456f8cfa18da04fc09f152508662b782188c83132c5594637955a2a9415484cb15650a2e14582d68c6b391c3bc80f71ca116b6723842f0ead03de07b85ac8c3b31c43b38c6e8b73026c22885b885430f9c150457d9bde0c621ffc64f15b90a266a182891a8104b609683fe895f38cc217857c82e725fc0b944318d761a8c218438b86d212ba1c1c03f08e20ce41c18b29071517fe2ff8d348c37241c45a446388c60ee229cc5391c75175e67485d68c1f0294105460390262aca21acd2d086917fe11889148bd7204c30d429b853607aa2f1c91503b516f647f898a8b6b2c042d645b18752136a2cecded01f110d648a843483b334840ec44af8b22178a07cc5a301f10afe32782be888b127c4414131807e010c222407d955e0ce4098807c87bf0f7c76c84ae8abf00644af4545955e149c30e415582a205542a2455b893e12a45788aae8a3734b42308b268a1b183c55544f98c063aba26dc64f039d116e23085bc88af197c48a8d551a5a10d669a83b988c22a620f6c1ed07fd0db6252849906d9004e55586f51551003e009800f037e146a1d2c2af04f10e46019817085bf0b7c55943438b1213e218fcded0b3901e616b8079119508be1f1849f045e0e9217ecaaf13561baa14acdef0c6107b617e81ec84e30f9454b40c7818e1a6a133c54d0fae25243a142478f862aca110ca6910dd060e48a8cf519e62a9c62c87130c6904fe0dc85710f7d04b672386ec825703dc2d441298db221fc40e4121856a136c6664117869a17f423f8a9a82270a0c55c4089850a0222085ccdf0b6903e62d880f79bf2380204ac54d0869024e55686f5140902062b3809304da11cc595407d83ce197433c4079813617ac14a827880570eec19a839080532ac40148ab307c609c2014cab1069a126409680290a4e162403c802b155901e6553847f009a0da41e083b880bb017444f402b86d22aac37a8ab110fe162421f86150e022aa403c8ab10b1217f41a68499025a00a429382210dea011c24080c909e211cc16b87f100561e8203cc2e910322ac424c858901ee0d540f785dd0f3205f408a4029956216241a18019155a00a4555887f0dea0da421f870115520ba404685fe80530da45588589154e00a418680190686184a014cab10bfa2a9c23f8aad013616241a684990a1a0c7c31b802900f2020422b809508b6157c2ad810b0242045c555843f00fa03e455586e7048d03e607c811904f101f6094812701860abc0c140298c6e2a9c23f8aad01362ac42fe8589069a126428680f711360c7c22485670ab6155c555843f0c822a94373807d00d200a43cc407d825601d403e813f157a044c123412b955a2aac3738aa708fe026c095826706ee1882123c247128d19064ab8aa68c6f2a9c55885fd051918d648a889d0a8d060e0c180e30ca118ce1de8479076d110e557878914ca283c221422382fe1e2455785c90445189e01d81ea849b055c0ac881b04991886157862e8c3b2abc24c84e2848715a4121404b8f22012c0f544f5894a26a427a404b80961c0a15ac2b516222624512846c8c1f00cc54e460588c6118454c460387fe03f472f45ed954e316446b862c8baf08c458845cf84621f5a2e1c5dd144116fe2558349113104b655885890259124e5568493084116de1f1835e8a8b1b7c42f861c89f30d3423f86750b9e079a146c2f9051a025c13c448395561eac554435f8be61512132c48309f108462b8826483b734b423081d99a6a0ada0ebc813000a08420eac1d903ae07540ed83d5091904460888b11131228941af45b58ad633a44c484db199a0d7a294cccd0cbd135624884d4849316542cb873f0cca09220adc529156504de0ad8136839315ac0e445b19c3a278a2d6ce1d15bd16a670e873c8b4b386c56f448993fe12222d1c9ff1c0d167e4f284888b3b2794703419f833e34922cdc19f1a4d002e0cf800a82db05b4692459782da349a2cac16d001506c60d886408a9b06c433845478362348a15ac2b50c650b5615a82d48223044431942a5854a2aca258c54d15550d9e2a381a882f305e4559401f803e12c210ec21d156502f605e8ab2804f2464013430386ce0c0a0b9ca6502e5161e47a8ab2808b0114557412585d604921acc35915650cf619e8ab286cb0d041b243a387462ab20c1c0c3030501de46d891700ed135639f84d484932c5c12444d589aa09222bfcd2d08c21d022b5c11105a9158e23883330ec508966aa83610ac605b411282d5199a044415a8c5b08ee311221ecd2d08c210f22b1cd2d001611843a0455d82da) (ReplayFast.packedGroup 6 0x13a41aa414795561b6431d867b096202e4556898106aa191a08acaab154a045440d8819092504560218aab0b122abc2ee8aa502fa15a40a38aad08421c7425e82e9022a098a0cdc2e910be07fa0abc5dd05d2217c34f415188c2355468c8c430242348454c8d2d1a6903f67198eab155e1a4c76689fd0a6203f43ac89c101c33aac55783d70e52271c3a781ab1d5e016e3b988750a45010e5578aab02fa2a9455689810dce123c02d84e910fe139c1ae83fd103a202c49185dd04860e1c02180e104b5016e015800519be310c0958ccd08da2a947358ebb1562118416a8d1902da04843328d55162e13547558aaf1a42316c354848900b6391c76c8df90752092c69686a71bde229c07b86350cbe0b044e381ab0ee6195c15886510c523b4443a8ecb1d9a3abc4fd89fd0a5e2b3409640e18122117c0ab405b955e00ac555812b0ad200145528aad13021b9c2478ab10842246446e8a3d054a1c742ee836d040a0ba42b7884701c22abc2b4817d028e03bc02d412b954a2aac55686e708ee1e7c24a8641049a22040cd4055955a05440a586e50c9500ae0158257155d00ae0158587155d00ae557802b093e10a2015cebb1562310c16a8d1902da04843328d55162e13545528aab03823aac5578d21005639ac02a8d2d1a6a0ee4244812b0aca1d4c6f2836f1c6637b40bd840d0b3a3b6418c867282572aac0e0847700aa2abc0a3817d0bba01f4174811504c60cc203ecab1155a2aac735887f1d763aac55787010e3a1ea43d5881b1db20d543258df910e60dbc1d4864f02f6092c2d2868080ab051c557856902fa2aac43f85dd0a92137c3808337000f0ba42b4817d0f3a281c00384d68057310c16a8d1902da04843328d55162e13546908aab154a070402a879f10be1c046968d3508c22a642448881155a093424a819b1bca37b42d1812b155e070c250856706d21c7473582af1d762ac42ee8eab06de05ec0d689190bda03dc03e847308de11a435f802b1db20f242aa869d0b1a38ec51b8e33082e0b820d6caaf15620dbc0bd8de51bda168c7358ebb1d563b6418c868680fb2abc0be85dd00fa243c0fa811483372ab4552885f061e217419585131302066c24981bd04fe1b1431286b680ab316c62182d51a3205b409086651aaa2c5c26a8d2119be333423686a909120154719840d1cd61a9c6f780f91db206b462182d51a3205b43328d55162e333466f846d154a2aac0e08ab1155a074425286a71bde03e473584d50912103475d8eab155e24641b683ab1036192c1b78873053e38ec22e8208835b391c217865f107e06b472683191c75082645f869c83a32abc0be890080ab310c16a8d1902da04843328d55162e13546908cdf199a11b4354848915563b6402a8ab114e624243268c5b1d762a940e08eab155e070c2528207125a2ab47358a771bf2219c1d486a706de21cc591824b1bde03dc0e84055955e2a9c76c8c4305aa34640b681210cca355458b84d51a42337c666846d0d5212242b4817d18b63aec2ee8eab067213747358df91a5a1a9c1d4857d08c237bc12580f7099219c402a41d19c7a19e40bdc20903a101963278adc80572abc2b38369154e05f419781e503c6098c12d817b11760274048806504720cac01581ea8bdb37e470085ec8ce33b344a484e10f050a7e7558d191886048469082d502da19940ed865b058e34b469a8cdf199a11b41dc8489081a37942ce87590d4e37b418c8e3b07ae193c2308ebb15622a943388ecb1d9a27ec4fe861f053d1aae4c889950dce0c4c25188790e011a1652587488c6327f44fd8b230c3e10ea133ccdf1886333423682668bdb193c580429f8eb23aec5588ccd1d562abc66f8631160238ec34283d71d963b340d689fb0a5e0a7c39444fb988617b4552434195260d0426c44e5955e17743da44c389e613ec272424b8c9e0fa20d6ceab155e3aec4e381ab05a61dcc32b806d0ca218a443a8eaf085e1d3a02acebb05aa05b40908665162e348469a8a99075218d472380f70cbe271c1698eab03561dcc5588aaf19be132432b8ecb1d9a01b429789fb0ca22bb4314824b10ea38f47578e4d00aa130c0d642678fae227413346a998b62a9c30281b118e231bc4a4813b0e85016e131805a8cff15f471d44c99c8e18d432f8670898727044e381ab0ee619c432b8ecb1d9a01b429889fd0ca2132433f41d19d9607442618063850a018a133cc43154a099c3eb412f9da204ba353c4611a5a34646218aa50a3606dc133c8430a9a099c0b1861e8d473ac433646739c761a721c6c527071913e676884cd09f1118e164867283630ee4231889d03611a860558773099a3af21bcc37913691a7e08a833088cf1dac233469d885e1a12090c2d502411a6e55989210e291a6601f89b08d2b166c332466f9d7e0ac4769866e825f02ac09746819c8e10bc34046879bda16b431a86708d031d5c34045238cae1a1a148c291051513e675e8ab11da23b4c7658ecd10e23afc29184f88d0327043404693885e19e63ac83d7058219e2339c6570ce51a1e33782b08d0b1d641eb867088a708c422946838c8601b20e4c23103911a0641f86788cff1d3c3148eaf10e919a675786688cf31dbc4e38657035619ce1588ed10cdd19c64e089c70ede06ac32b8ed100da19be314865085930b243b8466d85923b12055c0ab0ee1))) (q (ReplayFast.packedGroup 6 0x17f4051834b054609c41a1825109b2046457241c992861a3a0d8caa515662ab448c86e7042e00ac52a89430d21060e5558ab310262a9442c8aad0e39013e027839c81f3072409040c59562045c5538aad156603e455284771556243455882150bfa0da42b8887f154a1b641a5834d0b1227e42608a93013602843fb826303ce146401b82d70e06062c06240f99562045c5528aa715561b6446b8c59085e38cc7238ebd1566310c16a8ed91aaa11dc66682b5057a060c2cb863f0cb62c5c16381b100521224557840d0eae2bbc3538def01f208840fa41b19a5a34d421a8a99036207cc4358296836334645528aa711ae316462181b083eb39ac18c81f48307310c15a8aa51586060a110ce47085e20fa10fcc43154a2a9c62c88d70a99082672384ae837b2acc0de869683eb23540bdc9c702f60b4c1bc8ea903e9081e43380bc83ff162421f41f9949e283420841f59d5e19b423186a1099a195c75e866e81fb061c07e41f18b1a09920bac729022a05d20cdcab314e626a452a8909040d05d60898103138e0b4c0ba83791d52066a0e8c5fd0136114422081c1904e1db20decb7f0d1d066e08181131382271c0d5877309f2148a0bdc9c705a605d6597846282cf151c69a41578bfa0dcc33a81910a290556723842f043d054606186db04d1051e0418760828317042f2833c825b0de475441158e5208da089c42f07ad040e217875881fb05dc08140ef88c21bc2070ca190945037e55389970d1503762c988f88167006401087ef160a2b62053c037072d027640d891f0d2d02062fe87ee80fb1264135402b89ca00aa03acaaf0ace151202dc52704e607aa021cc43154a0ad423b8ccc805700ac2c8807515662abc5568aa500861b6c02d842b06ea22e462182d51a3205b4555843d01ee355458b82c70a1211846968477199a0ad46908d3515321d4c0dc817d02ae01f202dce3318860b5468c816d155e00ac558804300ea2a940e185790bba05f419c84dd00b610f407b8d55162e0b1c284840d08c234b41b485910a8639ac75d8df91d563b640408043154a11da040cccd056a348469a8a990b6205ec340405b8bba0ce45598aad0db615e40408a051232265c1ba80b70f3622ac02d865c81032ab436d883280eb132c0154069850216ea02dc0871349012e68c8c5b0095010e0218ab300562abc24f849c809704446908d3505122a62021caa708fe2abc0158aa518862aac0dc859106d2010c02d8de502fa159c3c58aad0dce39ac55884f500d22a9c184805706460a6c26b8d55012e0504025812712f601d42ee857305c224c421c405b82fa159c0dc878b154a2ab4373859106d22a9c1848057130211fc1fa832306fe0dec1c0829b048608a404b8141024e1b443f388ed014e259a021caad005606e42c88aaf0ace2a9c1848057154a04ac1b783390bba016c23f85dd037205f42c8856706d22a9c02b83f506460b5c26b808d01de0b840f8804280d30014059405b844e2aba025caaf02ce15a40be8aa70612015c71985dd00b619d41da809d010e01a40318113024e037c025405b9a5a346462d8ccd0222348469a8df905aa05b421e81db13ee136c2308a991bda380407b82990b3e092c55785690b223b641188aa70612015c1d88323045a0a6c22e8949057a173c28d80dd1c763aac3ac89c11d760ffc070404383361c72015c39909ca00ac0028aaf154a02040be8c4305aa34640b686651aaa2c5c5558aad0db6016c3a980431bca03dc14c864f1bf21d440e1854b02ae054403e405b80562ab455280810db639ac0218de518860b5468c80f702da048433282990c9e37e43a88d2119be2abc719840d1aaa11dc58b8ccd13ee05f42bc84e5038611b40e78ebb0b5e34b469a83b910e638ec02d8aaf0bba2ab44cb8a0512320dd405b8ed900c603f202dced909ca3aec5588aaf0bba0ce42bc817d09ba3aac2178e470eae27046fc8de51a322c5c4fb81cf107e1a044e38ecd035627ec297805b15da3abc302824081fb2abc19c822b1cd63aac4b788bf0b5e1a4a07bc16d0cb5020627280811d762ac462182d51a3205b409086650cb6010c6f282991aaa2c5c2cf802b000a316c3278eab155e34845528e6b1bf227dc1f484611a5a34d454c8ded10e618d44e381ab0b5a03dc1608ed900b63abc3408115025902e66388c6f0c3e1da423340818086193c62182d51a3205b409086650cb6379414c8d55162e167c05c8aab1bf227dc1f4802b000a2ac476c8e6b155a242475d8c5b154e3aac5578d2119be34b42308d35153237b443980f7038612941b6868503f20eac40d8a511262051c19c85dd154a2ab437383f3085625ec5588a730ace0da43cf885f02aa1aac31086d3010207a450c817507820eec3bd8417032e03f20a3cccd06de11b4353817b164638f434941159d9618c476640fd8226088205cc0431aaa00ac2308d19188634b4557856706d2001462d8e6b1db20b540b681210cca2c5c7198de51a4234d454c859d0cb60a642cf840d155e0ce475d8ab11d5621cc71d86931d963b3407e85310a5e2c8c41e843a80870e6455780430932010c08a8aab155e2a942c480b90ad2051c40d8819035902e65558aa5154e2a841f380b91036206449740b9954e2a841f38aaf005216242fe8aab154a0e540be8569098625343b080b906ea259a0d6caad125e) (q (ReplayFast.packedGroup 6 0x39ac4e0406d92f624341ac88671bc9019e051847f00d9001e0038aa5154e11da003c05f15662a9455680ef154a2a9c55686db11ae316462182d501f2165c66681750aba2b0c00382310bc60b1c2848d2d085e06e43278df900be2acc7238e6b01fa2aac6aa82a9086a34641d48273043e146c57c85b50442271c16980671c662bd4726874f00f903f67358037099a2a945538aad0db6235c62c8c4305aa03e42cb8ccd02ea157456180070462178c16385091a5a090c230859106d2150c6fc805f1d522aac11d8d19043e1bc41d482731382019c71985b10442271c055849d03920ac4328822703563aec1a684ed06ca03f40f581d1025d03be01582a880cf08ec68c805f156639ac230842f04620da401b84f5037216442a185710c9e37e47238aa512f624340ad8d5503e213ac4fc8867093a146c2da80b303322c8c11081eb02ae271c07e8e4d09da1d3c0a34007954a2a9c46b8c5918860b5407c8597199a05d4561855d06d2193c6fc805f1c8e00dc696846102ce0adc1638509039a3464015821f099a03bc1d48aad085e09cc5558d550d4e2be42da82211cd6271c16980671c662bd40aa8e4d1d761d3c1a582c903920ac432882270cd23aa419c81ff09320d5c161850f000d019e735887f154a1b6c01b805f156626a426683690c9e391c4bd890d017a18644fc88671646055c726874f059202840e48ebb13b60ac426089d70fd619440ff806683e32acc486870b15f237940db82071aad04be7548e33085e11843278df900be391c6f2870b15ea39343a78669025e085c1048b23036e35520e6caa500be2acc55682a882ab10bc72385b50442271c1698af502a901f6050807d1d7506c6051847f0681019e754806682ab39343a780a0828f3aec050cb2f0ee6072405082b0814f06ac0e480a6825b017c5598aa505522ab2053c2b1044e1942050c651044e08b4096886c80bf017c002839880db01b40cc84d880bf017c0d88369093e172c25c83ef042101b6026853280bf017c2fa83e3090a112c051847f0a0607c41b48aad073201b412080a109ae073451b804d0b021e82050c2410ae2113c0f883690b9a028c2fa8279134a0be404384030812232c053841480db2a94154405f881e2a94553847700bd019e334822680bf337c27d8c4305aa2a9455388d718b203e42cb86651aaa2c5c12484611a5a00dc55784cd1d522ab47238ccd02ce2a64244806707320da45538aab10fe2a9455686db0bea2abc01b82a90a9e27e421483e30b7212d402f8083028e098c380881b1032028429f82e9051e0d3c1e384e905b1019e71983990b6e10bc1548ebb06221a9c32781f5039e0884160876f1bf22be457a8e4d02aa06ac113822900da0f7c767886d1cd61d3a02fc2410b9a0da42b883c90aaa1634137841b163a102c19989a500ce0a1c14084d7070a239c02f8702851b06ac113422b9382271c115412d825a3aaa005c59b001509fe11c859a84f708dc2cd422b835602ac11542739c8e10bc327818284d7140c55d84d705d209aa004c995001109ae2fa80a3128d09a669684610b29099e3ea86f6830f0b5c0c3829104f5031666f8c4308da048421a884319be310c23681211a5a2a941558435018a059a132c2950a7106c625383ed060505ee0bd8a6d0361096e6fc870a806f2ac42db803684af0da4232422b844e08ac341424d8b0a0efc1db424b885e05ea033c4d700ce0c02121c0f90bfd090623782e7078908e616a8453024108de085856b0bad08b6769866a84573b4432242299da20d8a113ced10cd5085e757872c83eb37bc2d141db9db219220e4ced90cad06c62d4865e83070fa43ab417b8b521d620bac5470c7d055e5808e3c82530ba4366411582ae2ac206ec58901b9027604e8ab2821329245358a4682072abc4e481c715a103de1318464818b078418d40699162254a029caa5130e16f201bc0c5154a00dc55387531c662aac5598aad0dce060c4198ed91cd63af43278c4305aa34640b6843d154a2a9c46b8c5901f234840ed8de51bf227dc0e780f70532167c2068d2d1a6a11840158d5508ee2a646668873158638ec3538b2302e9012e5598a4914d61a4201bcab10b12193c6fc81b11c6603145528aab155a1b9c55983691db2060c015846118860b5468c816d087a34b448c8e6b1d7a15c402981bd006e12941a28561124a04a409080cf1aaa316c1248ccd04ce2c5c0258751036e16c420688a7020638ec089817b022a2c8c4a18666806f2acc0628aad1232060c01581b100a606f45558aa50dce1eec01b89430ccd00de0c18ab1042a15c42c482ff06d20dbc26b803680a7060c55880c500562aac55682150ae2162432782ff1bf238cc55286e715660da476c846118860b5468c816d087a34b448c8e6b01ee3af440c881b0c9637941b7829909ae1d4420680370bc217740298ea9094a15840908d551a422c5c69a89f71532073c4398e3b0d2614841518613021206ea029c183018a2aac5568ab31032246455286e71036192c558836f0b120da45638053051a157c044830d0baa176c465834d145500de4d28089010e014c02485f90bd205dc2ac806905ce232c1368a2b006e0d240f341b1830600ac5598ab1018a2aac5528aad12321b9c10b8a5503922a945598aad12321b9c1b4802b036215c41a281c712f6219c10a857105fe) (ReplayFast.packedGroup 6 0x2cfc0028369138202ac0ed82b10c86089c0d58ebb0b1217cc1f1847f01460d34259813d067a01741e08401080e0e4a046caa510b21abc00380371302198c04640df800e2a94553887f01bd041e0038aa5154e1b640af4053954a1acc42c897b0312299c003803700a6054c30d410391621e1a080cd2d18862a640538c6f09b21e9c083810105ed003e24f800e8073160c01c40a982c605840038aa50b320c9202fcaaf093e159c02f83390b92137c054810281c7001c0e5803680df2ab45598007123200dc12784a51352070a01cc1f5039e0a5413280258496044c0124011955600444098398802300445538039093e172403783e3046900e601c8398801f20c40e3800e80df127c555887f000a152430a403995562abc01c8389002605cc0088aa70dea295c4d484830f2a0d5424681d50cce264c1ea83d9141206740c783a7036622bc4fa84e6807316dc5584011955600444098398802304bc2fa80e315561e7c10c8203014a14941f18485089e112c3d680110c1e05a418e803900de051c0a886f505e22a0c08e807f041e05bc10041518072013423f80a315561714296830d05f21d2c107851f1239051e2358aaa81c72aac0a3806f01c600cc1cc41478b6e2ac2097c5f5028e2aac09785eb0731051e1178aae825f16dc558406f955621fc037812f06ce2aba037c5f5014611fc1f1850300dd05063278182801f003c568412f955604bc2f58398827b17d41a68307031609d4526407f8c22163403f412f956216242548ab10be62aac43f82af0be211fc051852d069a013418341239556108411988dd03a5004e091801306d2035a091c12315922aba091c12315662aac00983e507c20f9c40982470ae2098c1b4834482470f8c00940d787f62592058c4b70aed00964e089c70ede06ac0ed80248027004c556406f954e11fc05182af074a2534296806f01622612012c2270c860ac200dc59f0d2a2c5a009c01306d2259420c801b156617d419e401b81ae2a9c1c18aaf004a2aac40983db0bd616e400d40d786d200fc07483bf077a004c4b2841b0816106401284711556080c26980791566029410c89d90256184434c87b10a0a0be4171812e804b0094559835f15610096558858901d60da40098aab102624342fe87c5070615c44b28aaf004a102c55387a5027a1bec37e81d70246029406b413d95562a7400984d308360da44b240799556204c286807880272ab40098398825b096c09a40139556004c1c18aaf07120da44b2812d1026295c1ed85b900362a9c242840909a62a741568390826b073c57a824b022608aa097c5710a2e0a2c1e8412d9556004c23883690732204c2f58919155e0ce42b3836d054e163a009caad025a2ac42fe85b915422a9c2c483691556006c55984a9124a004a00dcaab0dea21fc1b484711026209430a8a9d0f5a0ba401f801b03fa2592096caad025a2acc1af8ab0825b2ac42c480eb06d22aac40989190f8a04b400283830ae224945578025048e2a9c1a28571007e2aac1548813037e071c131826105e608142e9877e825b2aac1b48813156224643e28589036904ae0a08ab280e304d401d83c100e103f6113822d099a3af443640ef85fe17da053c12119be18b405340e581ca125a04cc099088e1c42053c167113a2b9a046c13908620b6a03ece47085e2ba203ccab3121a094a036c3490415018e0038037154a22c411e405f893e2722003c00708fe0da403189a300be11d42c881990a862aac020830915b21ffc2fd843303d607ec0dd813d0bb601e202fc12d0056391c2178df90c9e310c66682b505aa001c031847f06d216442a1819909ae355412487510b2e199458b89a3166234b40968d1910722a641d4818300ae0c2414d8e6b155a01f46fc8c4305aa333415a85970cca001c031847f06d2355458b89a3166234b40968d1910722a641d48aab00be2acc5568aa502a2193c01b85b10b6a38cc036870a80fb08844e382d3000e0da4031829d1d7600dc266876f00be2acc552807d155602342ee837705c21c7203ecea9014d018e73580371556001c096802b00c6017c5598aa50f3e2ab432082af1c8e10bc6fc864f1aaa310c66f827f0242346426a87510cca2c5c696883908c22a641d48183022e3aec0958de506de1c2c0d8849b02a9018e031807d044239ac4e3407d954a2aac55686e719be310c6fc8d5504fe04840968d190cca2c5c696883908c22a641d4803700be2acc015864f0b6216d4719870b12f624341ac88671bc9018e66f8c431c8e10bc6fc864f1aaa09fc090812d1a3213543a88665162e34b441c846115320ea40c18e6b0d4a017c00381171d7602840968df90c9e355468c802b006e13346218cdf04fe04843328b171a5a20e42308a991c8e10bc26a87510752060c666846d155a01f4754817d0ae2028c23f83690e9e39340318aa51556017c5598007025a00ac0fc8aad13021b9c66f8c43199a11b4723842f1bf2193c6aa827f0242346426a87510cca2c5c696883908c22a641d48183006e26a408b8ebb01de2a944c08aab0dce04b4015805f156600dc486886706b103be719815515f2146c3538cf319ea316c401880909d2123c273835d12461a5c2f7866680c734646fc8ab31bca1c2c0aa81571c662c8c486851b09d60a3c0318b0d048901f675d81ab044e194415881c90ede)))) (q (q (ReplayFast.packedGroup 6 0x23c04183c90ae2104c212855480d711c4035402d95560da400880050efa04ac2d38a60803f007c555802d0aca2ab4008847101260dd42e6806a805b2ab40088005005901ae17280a6805b2a9c05285cd0bea028c23f84150a0602fc4c780a8803f2ab40088005003e2a9c23f862b014617d42e683e30a06105426380bf131e01aa00fc5f502462ab40088aab01a62ac408e89a9006602ac090863b05da28bc51a881b025a023c33380df019224bc2e683e3003e113407a8473079e255448584d7029e189c11f88fb01e60f4c01683af05b104b62e6808f155a0044176825f050a0da455682ed08e20f1a095c3c1077602a2091c005093e10a2090ca3b0c750476557849f000a10a2081caab03ce07bc1e681e882030b5c3d040df955a2aac37a88670c71034e00284548023004400740c58022180a05cc2e502ee034c3dd8a208157206425840a989ae0b9425f842c814f02241e3409f90fe179c0a1408d811a2aca00dcaa50dce00ac083801a81331644256407f92322aca00bc07f1566005c20f8422811b24640bc407f8b9a0f8c211407988f20faa039c69100df1804059404f809e07aa034cab31246206c34b405388c234b468c856b02da10f402940638a3a0d4200bc5dd00e6005a030c2e90d9d01765588589069a11fc04c805d0ba228ac02389df00f62c94283405f9bca193c112875080bb11fc04f40538222076201cc4710666077421382a08057003c0154025811e0bac2ed825e804708ec555401b81be038a007caab155a01bc00780050731003e0128aa50dce21640378369000e2a7402f803900de132c1b48007004a00dc55286e710b2037c54e805f1886048416a8d550492193c66f8455028e203c0468de50036003c75484cd04fe199458b8ebb1c66008c3cf8b69199a11b46fc89f70202031421a8c5b19ea265c3e880a88073253c4bd89070a221c7c1d1818100d10096552806f00a6001c0a38811101e124c59f80050dce216401286b312f6241c2888131099e06241d1818112a6069c0d18039000e00dc552895311860da407483c3120e25ec0378a6700c60b4438f80ab126a17242ef899d07ee018201cc1a9155d00960378053000a01747198c4305aa2a94037805304d2355400381471022203c2498de506c2132c0908cdf0d2a2c5c2cf8e6b167e00141b4864f006e133401c879f124a1eac66685930b121f7c2368ebb1bf227dc0128007006e33d443587cf0765009621a870b004a06a4754405d83522aba012c1cf15ea009201cce33154a01bc00381471022203c2498005006e0024373885900721f7c0d4806f1aaa310c265812119be1a5458b8de51bf227dc0f78aa9154e18bc1578037099a0b5413483610b3e1844305800500fe01740df870b05ba04ac03c407f83de01bc5548c5b154e18bc1578037099a310c16a8aa504d235546f283610996048466f8695162e167c59f86110c1600142b883690aae164c2c0807f030a37e44fb805d0e16031466684570c2e18b418d814502d20b74095407f8b0201bc5548c5b154e18bc1578037099a310c16a8aa504d235546f283610996048466f8695162e167c1b78d2d0c22182c2b88369000e0e8c2398983161a0a4c6fc89f700ba1c2c0628a99199a029c11186550cc205143ec87cd0426282c165403980de2a9437388590c5e21e401b8e33000e051c408880f0926001400481a900de2aa455382af006e133462182d504d235546f283610996048466f8695162e167c308860b000a00e40df81c705ba04ac6fc89f700f21c2c02e40399d5201bc5548c5b154e0abc01b84cd18860b5455282691aaa37941b084cb0242337c34a8b170b3e051c59f86110c1600142b88369000e155c2c080dd007237e44fb805d0e160314666822308ae20b4316807f006e2a940d1844301720bf203fc1450636254c095816903de0b7201cc5891d76164c0378aa918b62a9c01b84cd18860b5455282691aaa37941b084cb0242337c34a8b170b3e34b473580050c9e001c1d1882f14e21f543f08cf500fe195410d8ccd0e120314638803880ff16240038037154a04e44a986c11186250c4ce407998b62a9c621812119be35541b480c5199a079422b80e90c5a0efc0a2405d8c9e073c7548e6b15ea092c08989c700b9014e0378aa50dce216403f897b0d6606240988511000e241c1b4803700f2051c007805f1022014c07483c305a202ac0c088ce8157299c01b8aa50fbe040c4a9407f9c66008c00383690ae2020c0378445155e00dc2f584cd188602ac66f879f199a11b475486370f560df422a8ebb02422a94373864f05aa35544a982490d2a230c03b8b171bca167c03f8435063e0406735812c80ff00dc67a886b0f9e156a011cc430156048466f8aa510b21b9c34a806f08aa3aec1b480b11c6615c432782d5000e00dc6aa8a9d155218bc1248b17001e017c5538c5b055e3aa4266807f1cd6048c6f2859f0046071c16e812b1bf227dc09a870b018a33340f281e308ae03a431683bf08b20512011cc430156048416a8aa510b21b9c6aa824919be1a5458b800700de18bc1b48a9d00be2aa455381231bca167c1b78e6b055e01fc01b84cd001e3aa462d84551d7615c432783c90aaa12ec2c984a511f237e44fb81350e160314666824108c2115c316831b028a008c2f281008157132c037405d9cd6) (q (ReplayFast.packedGroup 6 0x193c0158007006e16d40898af5028e38ca043c34b0b12001c5568069154e00dc015815f010e13b427b8365145a07aa043c369199a00ac12b80f703c6077c043813a80cb001c556807f1cd601a45538037005601dc06f80e3154a01941648003044e19a43518ea906d2193c2c483271556020c08f86e7013a007c497855105fe0ce404a84990ace01a4553894909c20e3441e4095812a07cc12284d706ee025c31082fa812b01a462d800f1a32310c166406580862a643858e6b00d2316c553800f1a32310c03281f303c20bfc32781eb15ea252404a81ec80cb310c23680431532003c68c87d7036e19fc03281ec80d32aac00c800f1a3203b432c843d0086118415b82c71aaa2a642448e331bf216c4095864f154a15c4735887f0db20da401b802b00ee001c06f8aad019201fc4cb808d00d202dc6f2836f0bc20224586870b020e07ac26b8af505d2044c38089c701061ff435288c302c216240c5846509ee09dc30384370981058601b802b00ee001c06f899d137a031206fc0df062d006606f80188173037c05c407381be01ca034c0df00d1023606f808c82bf037c046405d81be0174559409f81be027a01cc0df0071028606f80a08097037c025415d81be06f202ac0df00aa2aca04ec0df0139056e06f81ad1565056606f82de82af037c0ad40dd81be0372069c0df01a5055606f821c817b037c05e402781be009a0a9c0df05e9011606f804482a3037c1a28ab2829f037c1ac414b81be0652017c0df005d051e06f86bc828b037c0b8414381be20d209ec0df14ed04ee06f86e31565032606f80c8817f037c05f40b181be02c2055c0df015504e606f87c11565043e06f810e8153037c054407f81be01fa053c0df014d029606f80a48127037c049407781be01da024c0df009100ce06f8032826f037c4e7402d81be00b208fc0df0d2d046e06f868c803f037c00f410b81be180a07cc11b023e0eb2021c0f9001e3464696883918b6010a07cc0f9026e2a9c08580df061200dc552861d005631c4637813b0f8e13844a4800700ee0c5c1b4859100ae0a6c1dd85c705fe2672085c00f1a32042c696883881f3003c68c8c4301f234b441c4137801e34646218aa511ae03e46968838826b2b24003413182f604aa090cd191a5a118409040fd9bf2379415f40e58cd21a8407e8002815f0f2c026847b06a501ee283807b01ca0eda023c481069a011a056c0ad015e07da048c0910e1e18f2097c02b0f262aba096cea9138e0b04062cebb15622abc75484cd018904ae719842f059d0496696845a824320e4090400588fe0012091c471007e0dac00982e50a16048c128826d09ae009446541238aea15ea090ca991aa904061b48100823b11c41c7410985ca05bc29e40cb877a0efc3db8186818b1dbc14680028173023c05c8ab2809f0da40274011818a004406540e180220aa45594003800603840e4410780260f1a04fcaab013e2aca081c01107b62aca07fc4a90f8a2aca079c3e701e503d6008869a808b004c0228ab2818b031400740f38676249c5014019803200da001c0030561004e009800e81db003c68c8c4305aa05b2071c037099a00aa001c6510006190a01cc0391565038600181da81bf000c1cc40dd884e2aca069c48b1565009e0138ab2805f00bc55940c98aca2aca05fca23156502c61cf8ab28157217455940a992422aca053c9231565029640d8ab281272434559407793522aca024ca4f156500ce4d98ab2805b295c559401f90322aca00dc04105dd0066003819b0055003608680fe800b012400c801d0bed000e556800d000e24641b480111556034c558811d135200cc00285cd011215c4058801b0006007c102814b02b2206c51f81090cee293c174855915760b5c199802d154a21540038aad00122464333896711d626441898a75033900b61ad82dd0a4a0ca200fc0d3156200340038aab155a002448c8a73154a04744d48033003e01dc333898100aa0b6c51e8a3f1322042433b80e1026d007e0698ab1155600cc00f800d1556006c08380030ae200145568241000e24640698ab114e60da4552803301061ea45308637073615541e4864b0b56065c2c680a4803f006c0ae801f103219dc162802c803700341b48005016215c45568241000e24640698ab114e62a9408e89a9155600cc05380830f521eac53086370aaa0f242d584b511f2163400d80e30126001c48c8aa500ee0b6c102810281270dbc049839b032e0292053c0d315622aac019811d155a00340038009123229cc55289a9014e00342b88aad0022173404480071232034c5588a7306d22a94555811d135200cc40d88190c960dbc00f820d13de037416b81eb133a2c341a789a6814f04242ec86770ec20b1452781a1005a199c4b388eb11c626441898a751432099c31140a592d6135c51b84691619024e40d81c4805b0034556801101a62ac45558033023a17340448007001224645398369154a26a41e38473016e264453a83dd1339007e5568011001a034c5588aab0066047455280071232192c1b78a731352006c2fa80a308fe09aa006caab000a007c0068aa704060da453085b309f900361b480931556007c556801105ca15643d587a906aa034c5588033000a0da4016857109e21fec24089970b5616cc00684c481272ab4008801f05ca03b41408005024a) (ReplayFast.packedGroup 6 0x2a9c0068638803f2ac40aa82211cd604b200ac00d00222abc05e84a5029e2ac400a80030b120da406b8257067e03ac1314015801a004455780bd094a0da40a78ab10b1224945538638801b0da4001802308e2000c0088ea91cd6003401080c91c8e0054719842f000e337c2bf810b1a32067c21e84611a5a029400f815b188a08e441c82b7058e142418889c11bf20b942ac808f155e18f462c8d55024a16c411089c701ca01f433f81b7062a15c401e814c804700fc0014021800600fc074896508e215c408582e50ab2023c29d8011155e01ac1b78517077a0efc2f085db080e0fe404d81bb0292048c03c85fb0c1a112404689be802b000c00686f5003e029408580ab06d2259420c806a801b000c0858aa705ca0034238855900550036001810b05ca156400180a5003e00545588aa701a624bc1b482ff042a00fc172808f08e22594196800c802b2ac40018aa705ca17f451682ff06d211fc2c48305002a019c15181190a010046001801102fa170a008c021002200a2010cac90005006e00184710055005e1a685fd08a216e404d81c0800f000c0038aaf0f2601045644007804634640038c590ad605b421e8aa708c234b4248801b00a60b1c0108025026e005c00140259c6600947198509005e04aa012ce47085e14241884021803600840018025026e005a012c00718b204440118053004a001c62c81110046014c0118e33000e2a9c68c80c91bf2379407e864f02262bd438581251aa900961108e33004634646fc85b1024a3552010c0211cd6271a010c2d30041006e66680410132009c55880770006008c1728559063a142c238808f007e15c41b4803d09ae154c0f5802511a217840dd80b3029201cc2fd869901e6030200bc4710006024c0038aa7002e007c052801b093a0e2c2528537007e05dc03982550a2d00be06480fc8043000c04c8007154e005c00f80a5005e01040108027018900be3c982ef0ae200fc0bb80c50b16064c040802703d6024c1b48255033204041d0811c804f000c0c9858b0132001c55386f5004602042fe82b306d20d34319802f05061ffc01880250616120412681af02ca009a018c00306d217f40c980230102162c14187ff0c0e009413b830b00b21e8443480cb0baa147406a402f80060d34319808f03d609742b1836508fa176c15c40278baa018a010c00300822b2200ec00308e215b4333838e800f000c2388006802f000c00b801d00420bbc09f817703d600bc2fe8026805f000c00e8023004204bc1b48571037204fc0a887bb0aa5008600b8021005e008400b86f5154e0c242fe84d0805f0aec2fe84d08043000c047801d0042030c37a80fb0061008615d8017003a0d3402782850136234a00bc003003a19f437a802f0576005c3ff809903d5005e0018ab10042053c238808f08a201bc00b402f80062ac4010814f08e2023c00e82ef027e05dc0f5831d00de005a004c00308e2023c3b1832d01e20022010c02100062abc02087928043000c5648aae803b000c01b802f0b16064c00e8035000617f42388020806f2ac401b8035155e159c19a8039000600d455780410f2500e609a88d906da039c271403788e2000a017c00308e200ba01ac003029e01dc01c40218006036c36b84a5017a046c2f0808f083a039c06c84fe803b008400e8aaf066a01d2017c3e701260772015c01900060da42b8803f072e0b5c22889568033006419c8aae8033000c051847f001e2aac00c808f06660cb41828009037604240f5879f00e21f4c026886306ae0414317401980ee003c19c8003065a0a0c19d8009021205ac02282e5140d003e00181c70069002600181e704e221da003c00300ae0c2400383690b2216842a184d701761ffc0804007800e002400782e900062aac3cf83570cf9003e001808f00a20c240118271031a14ac13e859100ae0402004c0030b220da4184805705de04242b8803f05ca05dc1cb808f07760b5c182800d012e04cc23f80d101f2049a003c003067e2aac003830914060da42c880a30a860c8418e4007800611fc02b80510b2201041b8810903cd000e555802b006e2ab4003808d1cd600646fc864f001e34640768659005e379421e82990ea238cc0218461056e03f409580031aaa2a643858af5022604b44de8069154e002418480570b22178403b80df06d226741b780890b8e0eec14d400980322ab46fc864f001e34640768659005e37940158007087a0a643a88e330086118415b80fd025600dc046804900ee01fc0258aa51a5a000c75d8e6b00d2316c06f8c430012355454c870b15ea044c09689c7137a0b4c4ce80a1118207b456e81b7062a187c1658a1911f1000e0018de5155600be0038aad00fe00dc015807701be2a9404e813d003e24ba001cd55001e346407686651cd619641b080b7000637e4385864f0ea22c5c4fb8095080a16d409840039bf2010c07680030cca2c5c4fb809507721c2a001c0370056001c00181471c65000e2308d2d0006337c0348653154d000e73589c700ca14a40218a990e16003c68c806918b62a9c621864f15ea000c0f68add036e1f5c316894909c2021a001c58906d215c46668007155a01fc00780370056038c55282c90006089c0af86690bc23aa419c849902fa29ec16189110106078c27784f3005e22ec1b7805a816f010c1448a98812b))) (q (q (ReplayFast.packedGroup 4 0x44557836908e200242c482ff001e023c069811702ba17f40aa8019060a00141428957019a19dc01082e9000212ac1a485bf01d6249451581970cce0fc41c0894104b218f4048868902fe015405f400580222abc0068009022e05542fe80190b120da4002400f80060024007800d00222abc0aa8116801f0044557802d001a03d4070858908e20da40698103023603fc019892504ae182401f8b41037e11fc31e808b010a01b403d40099562033400181a500222abc0068015007e15c417280e100ee053c007801b001202d405680b1129a207200ac00d0f3e033a009c0cd0006023c238800d00222abc00f801302ba180400a8ab100320bfc18280230006007c00a8ab105fe0044557800d0026057430080190b120da402e847105020a1c14288c909ae03bc16b803b015e121c00e876480470d2c010c00312d6064408685410ced00665168ab0802b000c009801f08e200340088aaf003203740a240138006007c00780150026023c238800d00222abc1f3807f014e02a4069833f0ffa2ac40948077005614ac00481e701620d1c3a3401f802634640038cdf033e316411b8665002a38cc6fc805f001a00445578d2d08c220e415b80fd0256007c0018aa7001a004c43f806108e20da42c480210f521eac492810f094a041c3dd80888043) (ReplayFast.packedGroup 3 0x23c52984ff0272031a003c0050bfa0d340008aa7001a0044557802d013e051407f8a52800b000455386f5002600340088aaf000a1ea43d5810f02ba199c06486010902001c0a9814302b22ac425282050b12005c1a6811500f5001e002800700222abc00687a90f56043c0ae801300022a9c06486f50cce12043008083026e053c05e836902ae052c55884a50a6a005c1a6807a800f38cc0098001154e001c3cf80c9085e337c62c827b046e00443d487ab021e199472386f50cce12046668e6b001637e40298121058e14241d481410b6208840968589002e0da4023825c800b0004553800d0c7100060018013001a)) (q (ReplayFast.packedGroup 1 0x2a9c006809e8007054c0018061011e1eec4854007800a001c0068001154e1bd443f80610bfa0d340088aaf013e000c0c58589001201dc05c40098006) (ReplayFast.packedGroup 0 0x5568aab001a00445578001154e1bd443f8005000e2ac403b80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000000400000408000000000000000080004a0a00004a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000000400000408000000000000000080004a0a00004a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000000400000408000000000000000080004a0a00004a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 58, 77, 79, 85, 87, 90, 107, 175, 182, 206, 234, 250] 0x40004000000400000408000000000000000080004a0a00004a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j8.mp hpred)
