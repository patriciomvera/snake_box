import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x10216d) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x10d1b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5588f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1378be))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xea1cc31853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x79072)) (.fork (leaf 0x1de2c45782f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc157b2f4)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2cc53897) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb6565234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6a054)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c63867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbf57723a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xda1ac3182b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c64859)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba56d236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc39833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021f43683d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc59897) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631461883)) (.fork (leaf 0xf61bc3582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546685d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d459895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5b036)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11d80a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1b435863) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646b859)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce39471863)) (.fork (leaf 0x10f195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x110197) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61d439853) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e88c)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d893) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11b806)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf61d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x10317b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x73066)) (.fork (leaf 0x1de2c45788f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc05792f0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8a1)) (.fork (leaf 0xf61b43582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e634c59873)) (.fork (leaf 0x16629451883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x110a1f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb355f2bc)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc598a7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1aa33462845)) (.fork (leaf 0x10616d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2b44680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xf61bc3584b) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1b3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbdd742e6)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23646b899)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x10e195) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59833) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434859) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c457831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d197) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021f43d83d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11e80c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12789e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2f45688d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb6d66234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e25449883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x72064)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xbfd782ee)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf61b43584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b899)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e638c59873)) (.fork (leaf 0x15629451883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61cc35863)) (.fork (leaf 0x1762cc51833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbbd702de)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x101153) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b452825) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa25449815) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10f18d) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d459833) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x104151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11d88a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8b9)) (.fork (leaf 0xf61bc3686b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x115195) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb9d6c236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a31461845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f89d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6589b)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13225c4a889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61dc39853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d452835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021f43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc59893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c457891) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13783e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7506a)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc56891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622bc558a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2c45688d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183456f445f95ca130404a823288bb042408582bc88b72a2453e84a088af2b9411e8b37047110e604a8ae4884f2ba446a828711b1108e196832905611086198832f0561107e1dd83c1083322644a444159f2e3e9a1a7c34f1bad0fd61a78dd487e70d3c6e943f1869e37421f7c34f1b9d0b7e16f8cec87d70b7c67543e985be33a21f3c2df19cd0f7616f8ce485c70b8c66f43d185c633721e7c2e319b50f361718cd887970b8c66b42e585ca33021e4c2e5197d0f1e1728cbc878b0b9465d43c385ca32e21dac00b19610e961aa8c58873f0d5462b439d86aa31521c6c35518a50e260e68c3686930d246134387869230921a6c34d18310d661a68c1685fb30241ac82fd17f50df61ac8bf685672b5c159416395b6058a0a3cad7028d0dee38d86730db10dc61678585114e15e21abc0ff15c10d3e6e580011b990c9e03e8072864b068436d42ff985e30c4046c58f011a2ba2172ccb505a232da171ccd319aa0586572816115d90b866618b3319890b7e67082d519c503c66508c9f18e62cb463a40e79912039c645400b8016326c6448c8b03a2002c1828355193603c46248c5918d6002c1aa81cd193603c464e8c81190631cc63a8c6718ae0dc462341d198ba2cac62f40f19916322461f8b231881002e1bd80f106aa316c1828c4d069e30f41a48c2d03a20b8417182e505fe0b7c0058fa51f462ef2005c00b17950b7e16f8bd885ff0c945f142e585fe2fc2171c2e518010b861708c1083a30c9c60f40f186aa0c140e68349069a31bc6388c5d18be31646248c4b187e310461c8c27183203c417e82e317f22fec5fa8be903a22f9a078cc0918063014078835686f70d5418281cd190a321c6398c7506d231ac62c8c4b06e330dc6178b1d18610da663a8c7318ba2ca462f435986b22f941668be686b30b8c5f443578c322b821aacc4f05a63142182c1cd069e30ea0e6c35506ae0c1417e82e3181630346028bf917f62fd45f481cd17cd0d5e1a68c1a86ab0d24614434f869e0d341938c1c869f0d24615434d9826000c60a434998420b3c611432785c20c1460742e185ca0b845ff42e585fe0b945f742ff864a0bfc5f04325864a0c9c7d18fa117750c9e0058bc8864b0b7c5eb430585c20bf45fe42e185ca0b845f642e585fe0b945ef42ff85fe0c147d08f9f17710c160058bc685ff0b7c5ea42fd85c20b8c5f542e185ca0b845ee42e585ca0bf47cf8f9d176d0bf60058bc485cb0b7c5e942e385c22f6c17182e51f363e645d942e580162f02171c2df179d0b8617082e31f3a3e6c5da42e380162f0a170cbd105bf2b6c5e6400b95ae2efa004c00916c6002a16ec00916c2002a16dc00916be002a16cc00916ba002a16bc00916aa002a003c009168e002a002c005161a001a16ac0051616001a169c0051612001a001c005160e001a000c001160a000a168c0011606000a167c0011602000a166c00115fe000a164cadd15b22be215ecadb15ae2bda15dcad915ba2bd2158cad715b62bca153cac500150a96558800a85472abc00542a1955a002a14fca4500150a76521800a853728f400542999316002a14bc98500150a564c1800a85272604005429190c6001a147c861000d0a2e42f800685132174003428790b6001a142c859000d09f6429800684cf214400342659056000a12ec8270005096e412800284af208c0014251903e002a127c8190015092e40a800a847f1a8c00342318d3e001a117c69b000d08b634c80068457197400142298cb6000a113c5c3000d088e2df8006844316f4003421d8b72001a10dc5b7000d085e2bb8002841f15d400142018ae6000a0ffc56f000507d62b5800283d715a400341df8ace001a0eec563000d07662b0800683af157c00341d58ab2001a0e8c5210005073628f80028397001c28e80048393001c28d80048377001c28c80048373001c28b8004836f001c28a8004836b001c28980048367000c28880008363000c28780008357000c28680008353000c2858000834f000c2848000832b000c2838000832313dc004418f89e200220bcc4d7001105de269800882eb1194004417388c600220b8c461001105be22f800882db0f44004416b879a00220b4c3cb0011059e1e4800882a30f14004414d85ca00120a4c2e3000904ee1708004826f0b7c002413585ba0012099c2db000904c616c8004825f0b5c002412d85aa0012095c2d300090476153800082370a9400040f78542000207ac29f000103ae14e800081cb0a6c00040d385320002068c28f0011033e0bb8004819b05d400240cb82e20012060c16f000902ae0b68004815305ac00240a782d20012052c1670009028e0978000814304b4000409f8256000204ec0ab0009026e05480048133029c0024079814a0012038c0a3000901be050800480db027c0024069813a0012033c09b0009019604c800480c701c4000406180de000202fc06d00010176034800480af019c002404580c60012021c05f0009010602e8004806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10d45a784328c1f183c603439d873a324a2e6c5cd1ed518fe2e68f688c7b0e7464a42ff85fe30ca2e2c5c5188518e6574884112ca235231bcae9074e18d642088dc8b830b3c19685c08c5b3a4c4878e948c4f20244bb862301f9188604a861f92ea2b8230ec95d0ac6251443482ba8c370bc417589448c331cc40ed82c90c2b001415e46119b6220246d745f19b06359c6af452995be035c59280d489472a7457682c70801125640287c888e3179c3e444538fba1f2a1fdc45315cd0ed60af83fe873f057457243899216241c57e436988e22bc21aacae5048208ea186c53310f90c162518af085cb039c25e42e383ae077c43d42e186e6243c57442df861a2b9a0e6c3fb15d90516166852881cf051424a8ae281c7229c45182ba817f39041918e4280170b8430a82df05c60d2466882e5073e0e2400581cd060a0d546588c9f196631741b480e318be31746508c9f185e30c405f85f115bd038e61b8c4b01ce317c62e8ca1193e30fc62080e30c222b82073cc59188e315c6368c8101ce325a1c4c38918ce0ed40788c7c873f0ed4078839f190232640058cb28c2b060c67d42e19a1e343430a8cfd05c233fa30ac349199a0f441f583c9830633e21a4c3c90c2a0e7464c8349073e320a30accaf073a324c6448c8b195a32845978c9e873b0d2463f8c7d06d20d3617e8c6286930bf41c48c6885fb0e7430a861906920d3430782fc8c330bfc61a46158b8a3112307c60f15c230142a88c028c1f300c01b8c048c1b36f40038dbe8c1737ec0028dfc8c1338241788e0a8bff3b3c4bb8ecc8be72bac79e8a291e7517365758f6709623d922e5cf8705ba3e221d2cf8f00123e421cfc38918da0e942e2830518910e261cf85cb05fe0e222e5c5c5188d0bfe61782ff15be0224618418399de060c67786b319e1060e5718cf103062bba2e4cae71bde37b41658aec8b8f02140408ae912b22b7a119c23315c9171661f80971881170e64f8ca10ca6193416445c180fe01ca2dfc86912ba14c443e45bd92ba14f4433887c8b7720fc46e45b98a6e1b6a08fc11f057916de45685830af116d64698ae8847b08f457245b380ca01a410345b1813a01e410345af89622baa24fc49f15e116b657085e70b57201431245a9809a12e22d2c6d515c5168e0298306896329ec2588af08b3f18d4164459b83c2078c15845998fce09bc571459795f609ec12082388b2b2c7c10545938486050c10645918966091c104458f83c601ca2c3c3e307c20ac22bec43b087a2bea2bbcae7061a0c4458a897d15c115d64468897059115ce574884112aa229453b856e85e32bbc1788ae68ae32ba446c8b9f11b508765708629043a18922b7c8d515d115b64df8aea8523240c14888f88ad7090c11d40a7846608e40538569848a0af22b3c08701ad142e13987ca897b081c58c820a820b0bc4219405b95de10d45a6842e806f016c57340358b061812015c8bf0979009e35787590f95009601a803715be2b8c285803715c600d456f856715c2010c012802706ae00ac082450b8fc6142a2b3c5db0fc61aac40487cc8acb219c15d4563917a158a12ec25d0ac7219c4a2455b8fc6156a2b0caed089610ca2afc7e30f95157648f89190591156e35585cf100a1f32185c30b15cd15666948d3e8aaf35cc1248d748207040c57045558d561f4a2a9caef07aa151e225842c8a8b23745744265889a10b212ec25d04ca21f229cc6af0cde199a216c42d15dd14be7a782d91ea10a4611082908a4f2b84292c27f0209148e0828ae08a430b2441d88dc81ff2b8459080fe812f025c2d68ae08a3f399473d451d9db60b5c76e45159ee2145228dc84115d514661ea84988a2f2d4425040f98bb61f3a01ccae708a20c2a015c03715c600d456f802b007225f42d680f90a0e142e2e786ab0985141e2f985f70a16141a278c4f11ef514562788f788947128c5a084988a27142c315451185120a3c43d450f95be1f8c2e786068a1b099c13e887a8a172dac316450990822ba2283c5f30bee18aa281c84515d508be57186d5045e1b4a269c22709a60b22280cae708960c3227ec5cd0af113e65758845056508ae5738451061900e6015803715c600d456f803912ba138a015c037006a00e4014802b059a13e427e8aef15e22b8c56f850109ce2d6c3f186ab12ba25dc2ed87cb129207fc45782bb15ce08ac3698a2f0866112c576450195e22b9c576844b07aa10b2269c4d3051621ea27fc4af093d13f601b80350072122457144f9806a2b7c5708ae707760f044ae88b109ef176c4a444d3844e134a27ac71d0e422bf2279cae30dce1bdc36a44f19eea0b6c7bb44ed88962bb2274c75d0eb20aea26ec8b909b9138e56f87e30b9e181226ec8b7057513663878b8b0e21135e57186d317161b4226aca8d152a2bf2269c28705910a4614882c889a3057c22681bc89132b7c3f18488899f289c57544cd908229dc4df4427884e2ba2264c83510f9130e40287cc897b22f415d44b995ce0c3c5a4830a861f0c3c57344a787762b9a24ac67b15d5025e04b8ae489271274578448995be25742ed8604890f057c1fb448595e21d2453e8a60890329d45168ac288fb182456f447987aa11c6260849888d725b44b98afc88d3130c57244639212118a233c95712a22bf2232c333066a0ac2213c42711b2118e48682c888c3) (ReplayFast.packedGroup 6 0x13f61ee86971a8112a65a084ad15ca12a42cb43dd87960f7469543cb83060f2c68b4327859e004c210832683070f0c0c18d04831305f40c4845315c513be39481d30c3113ae35b88050bc61f22265c8b90b020b3c3a585a709f90a3616889990eb214e20a5c28d02950ae626582b882cb13bc0b2444189d6110215ac4eb05690bf617e86cc86b30bf464783590be6329a1e1c2fd0786172c648452f8a5e1732362c6c50b991b2629786c88e0f1b1436447059e3a3cb2381cf1b1e591c0678e8f2a8dff3c6c79546fd9dee3c2a37ccef71e111bde75c83f48deb3a4475346f39d1e3a9a378ce911d491bbe7478ea48ddb399473e46e99cce39f2372ce3d1ca51b7e71f8e548db70fa4713460b8c1638a21a7cd99069d1b666cd834e8daf35c46c246d59ade3612369cd711b0d1b466a38d588017002c69b46cf801634d2366cc8f07850bf636682fd18c91b366308c7a874b3dfc1d243eb9efa0e921e8cf7f1f050f267be8f8283a3074468f437d83a23472005c1d1001634821a4c37d1a0d074636683c907d60f440e88349199d1b361be8d0a8d970df468443a59f020e92278cf7309e117367b185cc8d933d842e6463f9ebe18fa363cf5d0c7d14be79c852e8d8b3cdc297460f9e6a183a2ffcf330c1d171679885c487eb3b2c1fa43f39d920fca28ecec70a3a17fc76a451d8a3a3b8a361ceab0d833a5c35fce810d5339b4353ce5b0d4b3914351ce2f0c23172470c43e99bd20fa2305cdeb07d10f9e6f383e6879f378c1e746099bbe0f322e4c3ef0c12182c6ee85c91be1182e3058dfe8c131824706434f9b5a0d3a1e2cdab07890e366d3838c8c1b368c1c343ef8d420fbc3068da10c2236ca306c60d1b811a866c5869f9aee1a766b0869b9a961a6669e86979a4e0f7668983cb830634021e1cca506b1060e2f9818307ba0f2c6638ca30785060e0c18cf28be732342e5cc6118ed0bfe5fa82fe882b2fcc17f43a5882a0e942e58f8c874b0e947ca4415882a17cc2e58f8a8be70e947c9452f8a5e3d342f98f428a5f14bc7ab460f8c1e3d2c2f98f408c1f14bc7aa45c58b8a3d242f98f3e8b8b14bc7a943f587ea17fc76c43f58a3a3b9a1f9c3f30bfe3b5a1f9c51d1dc90fc61f885ff1da50fc628e8ee087d30fa41f885c91bf10fc63058e0687d3182470a43e787ce0fa42e48df687d3182c70243e78c12384a1e7c3cf07ce17246fa43e78c16380a1e7c6091c210f361e683cf0b9237ca1e7c60b1c010f363048e0e869f0d3c1e686111b750f363068dc8878b0fd41e286111b710f163068dc6871b0fcc1c686111b6d0e363068dc4870f0fc41c386111b690e1e3068dc286fb0df41f481d119960f3a1bec18319ed0d661ac83e7079a0f146644359830633d217fc38d0b8a0bfc1c3835906fa183a29fc53f007e2b7a1edc3db15d91a567a283fb1e8d18de4cc86710e92199a1e0c97d15c20f0457340a7814e2b922c7c2cf012a163a09cc2d1030a056409c457f87462ba453b86368af30b3c2bf857880e70b3c03d807288e3201423845b995c61c7c2dc4693859e02bc04a80728b6f0b3c2db45958486050c2ca85928c0f0b3c2c7456b95ca054c2b545078a0e2b8201acadf0ba600d2282caed153a121c572437b86f62b8a250caf114f2265c530447988f22bc2004c44f00120ee4272850488c32b7c3038b6d08c106be4a28b7d129906b657181ad166206ba24ecaf109422d4c24e40ff81fe040a056c2d301591a462508af08933126457843f787ee2bb2003c00710411a3e36d8ae286bf0d7c574468d800220ba345c9c115d50b6e16d8ab889f70b7427d40db81b62b7a302c60515bd1a263038ade8d0f236c574468591ae2ba20b1c16102c50aa600082a88d07236457443d385a204e21aec35d15d10d861b08ae886c70d8c574436786ce2ba216bc2d707a50d961b28ae88d030b3c03940d581aa2b7a06fc0df15bd035e06b8ade81b3036456f40dd81ba2b7a019c2cd006519fe1fc8aec8803100457643ff87fe2bb21fec3fd15d901ae001806a885f10bc577443388662bba218c43115dd199e1688666846f08dc572423984722b9211ac23515c908ee11d8ae486130c245734437886e2bba33dc9c315d519a64e28aea8ccb1b5c57146638da22b8a330c6d915c5197e3698ae28cbb271c575465b85ba2b0a188c31115cd0c1e1838ae68cb32994578465794be2bc232ac9bd15d5194e5338af08c7b298c578462f94c22bc207ec0fd15c103ee07d8ae08937126c578462b8c562b82314c2cf0af118963178ae08a871894570440b8c522b82202c0090a090f1e202840b15f50e76571872114421b5a1a6caeb144e12c42b6403f807e150c57141d1878e07446548cab1942327c078839d03a232a40788c9f194232ac31d8c8b191e31e41a68c5d0bba317a1cecadf02222b846448c8f18f20d3462e85e918bd074631e839d191632240e8839d1912195431e8653069a31ec630838d0b8a0bfc1c383590c1e0df45f98b1117e919561ce8c890c7a2b7c63a8c790ca60d320e8cc7318f207441a6465398ba02d462f46519b3e16646ce464f9d26157474a464d8f962e3c3e740278fc6009a325c2e905de0ac2324c2c715d9191605e80bb0561143e56f853d0a1d190e4a18ba31291134669187231a4913362668aea80bb017402084d082030404570443595de))) (q (ReplayFast.packedGroup 6 0x171620a85c48a3b0eb428e46cb8a821b2a304c7a90c110e1e2a087a905fe0e1c71b43cf8f520f3a2cbc54105fe165c6c943e78f520f9a36dc7a90db50df62a0837c869315041a4418385fe15040c141d18a8207421f7c2ff0f5215041f78e8289fb150417f84fc8a73150417f8538879b0bfc2a087a9079a3972308c2ff0a8218422e5c54105fe172a463c2ff0a82165c6c643dd8a820bfc1ee43cb8a820bfc1e543c38a820bfc1e140f18a820bfc07846d180161b42353c5410f520bfc3534707882a1c1a297c4150a5d1b2620a86c88c1f105430745ff882a17fa37ec6950df91be634a86f887e70eb41f943f5875a3aec1fa48c58d2a3bca44bc6951de9224e2e985d7057522364b4865a877b131422483bd05061394202488b95be042c01e80de910f05741e9487f95da21ae0af823a8b73155c6c0453795c616e429b871f10d521e606e8b0f01b51a0e3428b9b0d0521de57080b3020121d609a82bc90df2b8c347886b97021692432caef08a2061c21648639ae6098c6ba4861994218ec64f485f81ce19e4106485d900a1c62148c2c9108e0a42367c70f0d9e0aea42dcf291e1e3c4a3f6c7ed0cbd216678f88171e41215e78f8f2110ab284450b846a90a70bfc2a083cb09a21562217c42f16ae10c2428c26b01ad213e04380890add212e434854992aa2512295cadf01b22c6406e41458a9214ac0a248498102091410648459c5a394441bce35105f385c70f482d9c9a385c34f482b89e220a636385151045209e2098aec90431f8c0438ade8d9f2bac53b88390ad9002e2a086cf104e34443de88210015209e1be800a8f7b071c67e469595de3ba41ed8eea8a83330c0738cc4882b1a5457742ff85fe1ef456f854108290eb675f8ebd075a20964b58ade90473e141d24821869207423c3c78715d117962f2854f0ea9207e2ba84b8903b134467f481b88960fda025c04b004a00ca40cce2d1c69205e50d8a19059104466508111193d20561d1839a902720d42b648118bc2179415d47a58f4a2ba2407c28b04fa23ea143c0531015099e143826712052036145827d1205202e01d803283ab18ac0ea85428cef2bac1648677107a0a3c442480396da1512400c28b050a1a12024c025009200ca3ffca2915d51ff65718a270cf2135a3fcc87f050a21f23fbc2c705511fd606682bc8f471e8c44247f386320af23f7c4c1094919ce571871b0ce60dec5b4868e8fd7024403a43598e360b2217ece731d0e3a72078c2fd01e20d623dfc03f0a7a035a3dec415007e0bfa3ddce1f1c691cde69187371a491ee678f8a1b1e41010e06d804301ad071e69181c71a491ede57681cd16920ffa2d0c90d0b4223fa3dacf011e251ece0858ae08f631514113856e8f5f0bb417382b08f5b024c05647ab9a461ca469247a99bb2140c6ed47a7898e2bb21d6cebd075a3afa110c903044223e23d2c83b110a0a2c2a247a396d2220a3d0c5850575048e6508c9f0246049415e479f8cce0aea3cece8b1d4101d603a86808f37112c21b473d80aa1cf23ccc8370d19076632f81d90cc11e5e7828f171e4d0b8617082bc8f2b1c1c2ff84f10d8e0f2428a83ea8f2735446b34791944e2b8a3c7c58b11bd1e3629982ba8b03160431442318ada08c432e478b8a7621fc0f585a48a5b14b40a246258c4a2dcc20547899082077643e81dd11091486574842708c6162c290478788c60b2441d86868f0b12bc24d478395d22104543856e8f0314f4513887c8eff169c31447718fc61dc20efc1df03ba1a2231ccae9150e18e22aac7dd0aa91df605b80b905611dee11b8b3504711dde15d875f02891dd63ee87718d561f523b7cadf007a049406c476d85422bf23b5c17d04c904a63ae87570eaa13a2093c129024e2bea3b4c6b90f911d963e48b8d0f9d1d8e29881448ec316643e7475f8d6e1ad415d475b82fe0ac23abc6b10d5e0aea3aac5330289159e01d85668ea7056c1e9473595be02dc39a475195d21614543874c8e9f2bac54388410d151d3657488410e1919de575865d0cd220f433b82c8851319a4144856c8e9720d4346474982fa2b8c359855e89630f6c1ea8aeb14f218ba239c4730961022e045808d811a2b7a39fc4af096312c4317456795be09ac2b3473d807602e40bd80328e7707c40f782b08e6b2b7c135807b01ad1cae40487c884ef09dc3e74717837e070c15e460780f6181a258c4b115d51c562ef8628875b0eb44b28ae885e70bcc17a82b08e272d9c56f803f12be255406b8711810e2ba2387c99713320aea386cae912aa15ba385c6ab0fba1f42240c6b70bda1f2216ec95b05ba1fbc240470995be037c58d80d88d9b2b7c09186c38106036a360cefd1e291afe77e8f1087e33bbc76183f08d533a6475646a787de3a22352ce6f1d111a8e7378e828d43391c72e469f9c3638c2306ce1b1c6d182630686088d3b35e46c6469b9af2364a27ec4fd1ac51a666a68d628d2f35346b443dd87ba34fa0c1c1831a3518666818d1a8c23060c68a45f39a0634522e6c5cd07e21b0c76245cd8b921b0475745c98b921afc74d45c987de1aa474243ef87de1a9c73843ef879a1a9472f43cd879a1a8c72443cd870e184471943878b920e1c1e683ef1bc117262e48e1c870f172c1c386a11b49172e2cb869f1b1d165e29c869d1af514e627e869b1ac913f627e86991a9d) (q (ReplayFast.packedGroup 6 0x1ffc32a85031082252a0fdcaeb01ce027c3cc8765144e234432a81fb10820d8a3ccc13f15c5146e073865489db140c28d894a8283123c23d808b05a205042f485ed0bd60aec245846f049e2b9c24884ed0f32096c0518aed110e2b923ccc48f08de022c16881410bd217b42f582bb049e219c34644ed85a20aec573809f04b6219c346425b82a213b2127c5ed05a217ac15d85db15be140c419894a8283022c237848b0922123c48888430282249c12d88dc8283210c56f82d109ce2444015808b08de122c248848f0282210c56f82d1122200ac245847b0922093c3cc8aeb01ce289c33d4799827e2b8a127c24f01461094358879909d1093e1278aec8283249c4978959128a237456f862702821932497c2d100562b7c1b3895f128a237431381410c99096e56f82d1027e2b8c57588ed0a0602241b0858310720aea0a0ca5109d2050412d8ae2924f210c56f82d109ce244401586b10eba1872421c92f12ae210c281814105962b8a421c957125e2444045848b09222584168802b08de122c23d8491091e259405184250d66106c421879909d1210e3e58927082e210c4aa884e92cb093c576496195c605fc46e414182821a2a3ccc15110ce1e624abc92f09ce2444045846f091612442478951091e11bc045894b125e255c247846f0116252c4978aeb10820b2a4abcae302822bac420868a92a30b44015894b12a2106c4aa856309d223743598aeb0f962104427841692a32b8c0bf88dc92972ba41b38b1b06c1096e12d82ca873f1d141cf492f892211bc247808b14a224bc53b8aea925f2ba44978b1b06c2140c4a58a7915d5252e20e8ae315d6289c33d80e7082e1932497cae9010e0d8a495c05906ad244604582d109ce11bc24781951222293c4958911149e139c425492b95d221a430e894515be257c04383628abf1d5c2af49118352065404584e70922123c237848b1222065404582d109ce11bc2478a5d125624bc043884b10d21b9c1b1492f90962ba2495c61d15bd24464888ae30eae1f2c49388a5109510ae0d481950855249e574882106c2140c165491182fe04fc46e475580b200e2373c95f12890b2e1658aea8d6305fc57187e30c99197602680fe873f05ac572408b81162ba44aa8aeb15d229dc4528ae910820e7a313c7e3027e2b8a046c7df0b1a1812044c0890119114e40b8003057910ae3ee87570f950e7e574890f0a890b2e3458b810cb9093e4438ae482d704f412184bc82b7056c1fb408b8116053e2768ae681a329e4534408b82d6022c27384db09c211bc245847b0922123c068842b08a62b8c0a780d105e20b44458839f013e039c5758911128a250c4af829312aa256c4ba836b144e0d7c5708adf026a140c15e845d05961ac429987550cca197c440824f053e11ac53586e70ada296c3b242cb92ea2b84573804d00062b7c1e08ae30c4e054427486ab0a1614a4022830905962bb2313cadf12ea2b845718a271162248427487650c4e025c35587fb0a1614a401f8665073a1c6c26a8926873f0f4c1cf49278aba23f2490c99706e5244645885ed0bd60aec3ca8150909b2b9411d8b21046d0e7e1cf8aec8bdf016457044c991a21c2a0a7c14f027a0f4a229c13f07a6244220ec13f04d60812068c0d115c605fc219436b8bb625744a240d181a217b416885eb057622c4575870f06d60dce433874a86d72134576839f07ed054642683f681a31074068874508a5034606887e7040a028421940d18866193457286ab0f9a202452b88b101460344468823302f2090c04b837302a20dac18f8ae686e70af4097813b06e615dc47f441d8d6610ca20dc7450fba193220bc273040905de01f84d682d7022c27384db09c211bc245847b0922107420d841712222484571816b0bda17ac0bb85eb05a217b415d85e715c2176c56f85ef021a09a457580db0e1228ac4af803f10ce13220bbc2d1057605dc575416b87a604f4571894b15c605ac3ee87e7041205e4497836a82d72b8c1b5816b02e22bec0bc88d10d561f320bbc8b110ce1e544958177124d252e068876510120d52068c74515ca0d5412080d1041124be0b5817115f524b613f8ae491e71aac261436b9162190c1e0897515ce0c2c4718ae1009a23ca0a8cafb02d605441b588b1057a190c4ba8ae706160134570492b90ce1e54495816f124d24ae57d816b109a238a493c84d0801204e57582bb0e1e204a491c5ed0bd615920a7c14f15c9248609f83d315da0e7a489c5db0bde1ecc06f491195da0e7a482c75f0f91240e026830691e704bc15e48e395ce0b7c1888577162a190c2f38ae08117022c245849111e605fc09f88e291e72b8c04388ed95be14f424448e387a62bb41cf47b38bb6179c3d98ade91bb2bb44438ae491b702141b1406786ae019c07d45e98bda00aa05ac0b50bd22b820eec88503ba0a2c16445e18bc21dfa0edcaf10f4e22c431e41d39a4634940e981db057918ce36581d11a6634c440e86188b3f18cc2cf48d9840a030410448d7821a043c57d48d585962b9a469c0f10786044464448d1901208ea1a6caeb106a0d32466c0ff0a561f4e4af83c106fe2532261c5e709851e56387874a8d0b2ba440186848def176c3264415882a3c64382885b0f291b162e787d28d2b105436245cd8d2a150417f87a90b9a3bba1d6c3ad0ded0fc634a83ad07e1) (ReplayFast.packedGroup 6 0x322a130c8b51cb219446a48c73078618cc6a28d551ad636046ca83c507ce388c36886d7069e1b6c7168e390dbe147c1a486191e5e3be47b683cb104634bc34c8d430d3a35443048d670d3e35f46c8838d079e387c4228e351cc6393473b8e610de239cc1d68e8d0df23a842e68eb50d420fcc7208e43112e15d43058f0e84b30f047168ae71df20264032806f06920de408b88630ca234e46a486d1116a396404284211cfe082430f897504c209646ae8ae119161b5402980f1069e040c31986190db602c46a28c731aaa0f2c6b58d2f1b02350c6ca8d51078a359c1f38d7d1c46364471c838d0dbe0f3c70f88451c6a398c37486ef075a1be441186990d3a182434f8e4d1cc239e42e686a1063a0c8457d482387960f742ac81c71a21171e246846d03ae1f9c5718b3100de04fc4af85c712ba2b7c06a803b08422554574437986f218b457445cd9df239d47468ea11d6a1732291cae102022c54291406580ca01a410447e7891a11dc23686ab10b626243f3898515c90ace28182b28d833be43608f290d9213c441185150d8e183c7928f0f0d7d263674e898b918a3ac428e4989804200643e68809014e261e0498ae4930b008400c8569012608244c280810fc62b7a42dcb53116a2b844ba86428b3301e42cc45cd87e6225c78285b3118a14742e68eb08ef7008400c8ae50ad2024c3bd482994223c82382c9550c351aee3bd8ae4813301e404e820880df01bc04c820886b31c7c1ac461f804200642b480ad0126187a2ccc09d00da08242cc89848d53008400f80190ad21eb21bcce9306f23a5208bc021003e328464f8123022e2b7c4308ae08c172bac77c87b91e0a261a2d9cef91e023c64382870709e2208c28a86c710b617fa0ebcae50c16075c571846d091a16cc010801908ee15a410584bd15be1fc435589848cb72a0c32d460b88da1234305824515c9182e25e85db15bd173674e8e7f1d0d0c8672083211c850c767218e41063a2b9a190c32115cd11f635483f083af11b424681d70b9a01c4102826b08f9075e5a981d7116a190a2e6c4bd08fb176c56f41d798be123423685b11d2616cc43182d31a72352436884771eda2d4c754848f1eb62ea472c898b0112021404085c700de01c45748e6918e6251464f820b1c5a0f0c13786cb0c6636246cf847d0c0a35140eb8d550dae0d3c4c286bb19fe18644ba8c8b079634bc6a18d511ada17c46ca83c507ce182c70b8e231c721b7c28f88711c9e398c73b86f1075a2b946af877b1ace34446be8d911e5e0e344c483cf08c6387c3d58e7f1c6a17347458e4b1d42398475a8e7307e63a1c44b8e9d0dfa3ac4575851d10b223147838f030e023c64414498b891a11b4103824515c921c64388e42931315c457549878dfe3c5c414c7071e4e13c42ff8828930b1f34404823893070dac2b2c8690ac926064ac894e92ff1f245bb87d090f321e456f497d82760af24bdcd671af91fb6571853d0fd9234e56f8c7511a51e5e2ff88970f2d25e64a68b7912851eb622e87ac8ad3090c2b44977848a2b924b8c32b095e12924b7c3f702620ffa2b3cadf07462b7c05c856692d72bac33a856c893b2bc426081e50939254645788b30575235615d84e90bd61f22086c10d021e0f1c22e47118bce17a2313c955114a212c2b182ba8bd322c44ba86428a27144c5704549878222c432144ed914a1522245cadf12ba14f4344435584e6130a152c8d515d9096e04488ed12aa1c42127c04500ae03520a0c0af01620ac2051c8971e09022e31381410116139c26d84e108de122c23d8491091e25ac051825b049e13b457582a5027e2b8a127caeb1162093a152c0e7013e1d94513856d099a293c1528a7115d2190c0438363075220243fd88d115ca0d541238afb05b211aa284c7e11446196a127c24f0146123c23784e70116189c16885090146139c247847b091611bc045862712d612442f48a7914ee1c4420b864c8bd306544a885030c9a17a420d8ae302fe23722f4c843082d142615d886912d2251212dc24f0146123c23d848b08de139c045862712d605041688491149a296452a850910d20aec2f4825b15d517a6573809f15d62bb43db844b019607ec1fb82bd11aa000c40b859d11fa089c31445098146139c52c848f08de022c31389691289096e2848aec849f028c247846f09ce022c31389690ac5028e2f582d10bda0aec433848f08f6122c237808b049e17a424880a3132e2baa051c68d15ce096c04f80a315da221c572496b94b62974572896912ca17b412784e910ce1a34573825b02ba2bb24b4c9550e221e624b2c563128a21a42744961810e15ca313c2d109ce122c2488adf0bb6189c3ae8a5d0c39255e0448206922305743db46b18b120b22313cadf0c4e176c3588aed1221189e56f85db0c4e1932497caed089a0fda208caed089a0ffa0fdc41115d9050624584910282296c497814114b62964526808b05a2139c237848b08f6124424781fb15d6265c57689270a1124be56f85db125e189c326492f95be296c2ed86b112222bb2493c5ed0bd60aea284c64d122205fc571841b082e210c04385089223221c5724843810e022438640fd81f62c9407e4753830a1d4a3ccc95f12aa0d8a215c5ed085507ee52d8a59149a07ec2f685eb0e1e2baa0fdc0a115d6039c5768ae7089607ec4af8945020a)))) (q (q (ReplayFast.packedGroup 6 0x4dc1ae46e995e229e43744a0b9082279242dcaf1114a216a504caed1eda09cc7b74a079cae22d472c47559ada17c2131c75515cd097e131825f0579281669c81e71a7516e65728d5f1ad616e20f3c1e715c91e5e75087969407028c78b446788ce15123adc1810eb528064ac88de93ff1a7c4fec69d0c1127ee2ec895d10d2251a4fcc9ef09a22b8c0e981171045094e6b982531ae927de6a485571aa225ea4fac26b109127ce4f78ae1191604441e549f191fa2ea447d44318ffe10c2346c2bb12a21a32469cae708a20bac183423d8ad208f21e1c9ef0786234a4f7cc5d016a317a4f6cd531ace06324f4c51d1c7116d657489630b1a16d23cbc5c70f2d21863a0874305750f0e1e180f110c2322a4f2cae912aa15122f2c8690bc9277e0c2818708c9274e0c0817f08c926f657883d509391d8e2ec876291931f7c326479b8e8a193239cc38d1afa36421b3c7390cad01e61af807906cd0e3644b838c8c13225c30443c5912e0f1236cc8970db10d3e44b834e879b225c1e64739972a194a2e8c5d112ba253a05ec0bd00a200ca255c4ab09f519b656f803d0e11125e35a847089072bbc1ea843288b72b7c4b1853d0c09114e71d8844888316bc53c820483f707ec41382bc87b70f6c577437b8a9e26f210dcd230e7234920c6c5571af9062e4138452823b232c464856c8237243410d88fe81ef2b9c4f2808913be0cbc5748017002211944aa8aef092e120c23a88b501ee046c08e80010e22278c57089e915c61aac576844b138e27bc08d8ae715de123c000811d002e0044232832f116a125c23a848313a6277c4f289e915c603dc3888ae115da1e6c22589c702e21ffc2a986ab15d225544f1808913da062c22d866d0fba07641bd8520831708143ff8017002209c40c5818d088210fa4f7c9270c4e107c2c28307009a142c1048ae5089615a40a4840093db039c4eb899915d527ae7208e43017e1fca4f4c48f02362bb44f3caef0f362ce42a949e5865e15cc57549e392ca1d6449349e18d1e2da433049df93be2b7a4ebc9d70ccd277e1978ae9002e00442328955116a2bac53b85731082160c2a28a7712aa176c27b89650c4e239c4cc8a688fcb1f643f28afc884f109c574471d8e3a1c84235445383f6114a4eec08101c1276e576881b0896276605484008807112c20146b18b4e150a213c6b1084d16662cc86a981021aa241fcae9121220fa40dc81b15d9275e57681611035274e572811d01ee274a4eacaed02be24ba4e9cae7138127460b0884c848f091c1208afa8a47024c29149cf8b3a15e24e6c26f0fa1272e572824302ae21324e3cae706222c5416f49c59c8215d472149c395ce116402c830693832bb422c8486912f367c1378d9c83a3225c0e889bf1a3107460e88d30937f348c6928b3d1a2126f62eb876293731c3c3cf46478b5e29dc1b146418c82191c16449b386322b9a4d8c1e107b2221a4d7c08704d60814440cb3f04051c4e440871311091b9e1d186e6935b04ac09783649357053409b8364935325544af8799026a0d7a3a3c2c3055114663a2874715ca2bc4260832b09ce1462243caed0982121a296c8690a591e6e1ea879a850f0604143432782820c9a334caeb0d162e7433445df8bbe178c15d41c595ce01641dd8306838307140e08afa934f160c31449a5857a15a4042806f80de026403280ac934733fc30c8ae31a5a34bc0e38d110be520ce41980e30d191f562e787d4934318b474e499f95c61c6c33a86608aa329dc57540378aa200dc570499d854a0c1a4cdc087040920fe41f8684932b082c58f820c932722c44ba8942924335cc12f8d7491c32ba41b28b1f06cd1b4e3698d6b1abd231647088e512851a264aa88a5129d088e34482230c091db6153876c912b16bc53b849c8dfb02d43e546f99c82225472143ad875a1bf21fac3f50df90f3e1fa86f8871b0e341e7437d86fa34c244bc1d11a651bf644b86fc898f225c78343e9898e3a6475943e787ce1ea41f48e288fe30f9c712451d87ce388a263c51d11890fce75b83f2864b14fc1924273898e2b92137c26f15c609cc3f88ade8f5b00843d6487f95be042c0a080dc8f2b06c43ca46cf8d9e2baa0edc4c103b5200e578874509411b1640286c48d5b2b943d3887e8bcb1ab42f2428781620a1a29ac53115be14cc29a885115c51dae3b58aee90031d0c2c28714876b2bb426083b4864f003419345cd85d217320bdc05102f5178645985e08ea722f4490468387b21d4a145c68315d10a161428ae90516200c40043f995da04b40a483f893231d0433686af0ccd0abe2818ad7055d0ab62818ad7055918663658618931f25642e889488d871b0c56f498595c2024c080428995d629dc144485b94fa18f23f3c3d707b20ac2374c7450c5d1b5e1ac886e8ca32bc42c3849a8c6729dc578461f90822a1c46f460b888e2b9a2eec03f0ff917361eb87f68b8f3ad41f9446d898e194a1cdc3bb073510664ac8418816b02d42ee8ade84c321043c04259875a1be20ebc1d7091a2d4c45a84771eda3aa42478f5b08da317c3f38ae319fe04fc598806f0132171c4a48aef09c2136c6c48f2f1c2e096413080810c3e2b92130cb530b8e12343f38ae319fe34e42478f5b08ee385c130417b816205ec40542619cd2362445a894906f2045c43182d31d52357c62f826112ea) (q (ReplayFast.packedGroup 6 0x270455680d305612c1627c8ae1125a2294248847b15ca1dec2b5808b160e2294382845115c2016445286430a9217bc183813301a62c1415e4b0795be1f8c4ac89650f952c160a0865c8d671acc2164b0388a221943f7842c96031c4427c496795c2061c0c282b10c8a259a3f7c185056113e657284f907aa2bb227cc2eb09ce114427c89df085913e65758a2705d6139c228842d086e05f40f28aed076a27043f7813702de034c2568af909f12bfe28183530f612be621f82b908852bde3a287dd15e92616570810913092bd63e58b7b0fa1175e2ed87ca83fb35f41e241f383e607f4249408d95be175c0464af38c7603821fdc3fb15dd2b7656f8c7513e516d65d285b495b7393c376483b908221f2397c9eb05a62712342c685084d0cce231872f07110b9e17383328d0b20ec34243d1912623221d2c3d107492a6678b8e8715312b661bc847c92e307944b8428b950e0a2a358cd5f0719162e40286b50ebe177c358428b8b160a2a3d8c7b103ba151256bce9d07e50e6e059839a95ab1fc471c4a8b9d3e0fca349ca8b138912ae0f8869284eb09d4255478f921a1e3a3cfc75f0f3d2b4e2fe86f695a319141cd4acf85aa15d254ec589153927be2c4890d11bd05fe0bf89ee8d831b041024ab98aea21ea1f5ce211c2e2ae21e4c3c907d52b3601b880a8e4f1d143ef86f68e4b160c2b745318e4a1c9c57e408d95be258c298808c89372d6424d416d82da2bea362c7df0d892b2e07885f29593393c5164ac79cfe1a8a562c46506d113fe19584fe958712bc0438208958332840938c9e8a5f3c0c7898f290bfe14bc1e883a50a2a17147928abf9df21afa55ece17157118e63af8a3c81b3037c06c8709011218e254bcd491aa21a5c54b4abb9d1a3a8240cc81915052ae63068a2f1c5a1a7a55bcd490a7227f450c88c6956b25544f28ab396de1a1a558c15d10992abe0108093014d2896572827f08bd13be2778d2290673c7c0c58f208e53348c3948d248b67131c2d9433386661fda193c013002a0c9a36cc867036620ca1f3c6d907cd0d3e1a783e68db71b6436d44f1869e1b6a1e8c4f107a10f2627883c88ddb28943764aa1944a39e2516ca251ced0df61be8a2c83a3074451643c59b2e0f12514cd2f145127e64fc8ae88a97152c5714a4194822ba22f7cae7078225d42f7830a86f71adc1bd4549877615223d6c01f0f591e560d48794873f079c1cf447387b611ca503ca0715d11d8e4348762864b039c192414781ce051a4f6caa115c918264f68ae489fb13f430447979d161e5a32ecae102161972556c07b0d2500166508c9f000a048a555c05308c92aa67508e7f1d150aa616082a8954f11741ab4967812a03ea2c7c07f0b1d01de04780768cb7259c32d48c7918e1822034c23300d208ea552c8090f912a8e6be869a8227044c5704aa19abe27b24abce7f1d0d181654f826f1662255c302459781ce08121c6c597071902360468ade953f165425789a4953b2434343469d8ab21a5a27ec4fd0aae1a724d1c9a3145128be7268a2e95333a7454c41199942046464f4a819942327c540812295170b544f5464195161822002c0050c8106360c68ae49537131c78b4a8b94c61a722e4cc7319fe2a2c2ac80050b912a661f980a2952f2b942ab8d7c85fb392c1f98a2f05f92a4e6ca83c495233c7c0fd8f20951f34b45144a8b98e62b7c67f8ae30ab215043d585c29513091c10444ef89de3492541ce4b145d2a0616a864094f717cc2ac4a7583d207b41584a7387820e3c4a64a6f967e08d2536c20716620822532c5591aa5298e2ac86988c7f390472186f911222bf228ac63f0a2927fe4ff86a094c3388471a4a5f8d3227f252cce8714ab392c5178e72949f390418c8e42905b20b451749f994ee27e2526cf131ce63c04523ce87131929166c8838c948715646a98d6680ef01dc34045cb8b961822520c84114ee1ec251fcf1f102e3c822a5c71b0cea1992296c54b0a5920062d38800947b201424a8b930f9928ee70b83cc94731a7c350428b921a0a2a07ec0fd15c128de22e80fe946b024c15e4a33901208ea518c8611191286e2cf8460940b34443088a048ae3118c2c485709413183c4154a078b1a286a502c559103a1502416ce2d1c4238d441649f9908215ba394c7290e620b224f7c13f1361263e3d384c10ca5097e6b9825f1ae9225e4ba894e8f0b2bc4195878490470b4c164427b804a09ea363c6c70a291ea644c8975131d1b0613787ca8b9328144fc4541940a27bc41143f194121b0217fca0713de281444b83f10f520bfc2a085c91d5916ce50485b2882b282420a4853940a27bc42946a1940e1a821c3ca0513de225c1c3459793de28142cb46ed940e1bb228fca070a3d060e4f7818287df281c4f78a05112e0fba27ec9ef140a13f229cc9ef140a14e2308c9ef0c21172e4f78a050b95231e4f78a05118d0f764f78a0507b90f2e4f783ca81e327bc0784559940a1562368ca050da1002e502800b1a8e356a353ca07140a27bc44b86a689e32824278451594121452517ca071cc128b65028d44945328146a14a25940e398a510c44b15cd287e01b80fe9437258c3c1427b808e00ca089c27b022626121e6ca05140e27bc71683cc90572824364882a9433155c6ae481783f60b4c40b4a158882283e53b808715d11a6e34d838c941b) (ReplayFast.packedGroup 6 0x1c3c34688f10ca50c362ad8c74856b2b7c15a853d08c101be2b4806f057908be1178ab882df1f8c0b742e38fc61f5215ccaeb144e19bc4cc84cc800f1aac003429d95da057c20841eb95be173c3f1896308b6143c46586170c2623fa0b7c8930f9504ae09b812a81eb103c2048afa800f004c578889d02de0f6c572850315da057c2678aeb099a29dc33a862f0ca6263c16581e7151a2a54003816f15ca004c57881eb08a2004c578889d15ca05bc1ed8aed15d629dc4c7862f03ce0f6407a877d053a2bc457584cf099a19bc44e8a770c5e1d74159429d95c2016413f83bb13960c4a0f5c7110571001e56f87e312c614f432d89ef10f61444164829d03d6077c171888f15fa173c3e2800715c2092442642b38bce25d40f6412b825619fa140c53d12c622745758a77144e27bc43d823f103d09a61e083bb09ed08fe11f8aea83db1594344419d9316296474e418f9102105a0b7c28115ca004c578889d0a0611445758a2712aa0abc1868ae100b209fc0b78759067105be2818aeb144e25541578aed02be11440f68af114ee227431e81db04d214143db8433037a034c0c7816f033a0aca19cc75d09d224b43878b1306e50ace57c82b2861b004c57885e712ea1a2443384e9092908fe33a8655047e1b720f6c137025607b217cc245040d0a060098af1113a140c228828115be1f8c4b1853d006a0be41ed8aeb15e2258c53b88190eb218ba17cc5db02060abc2de84e9057f1d2421642b58a7a258c5758a77144e0b2c4b5887b051e167a140cae500260a0415c801308a20ad457542b980262bc444e83db01ea2b8413f805912aa140c2288aeb14ee289c576862f12d6263c0af83d903ce1d643ae856b0466050440c85650ef603a443e8aff0a7e14aa15ac50312aa040c1578af1113a29dc576815f085a09a43ac875d09d21594387874b131e0542157c86906190a06578889d0bce25d4344886910ce13a415783db05010abe228842d04d22baa140c5510c5d09a6578889d14ee18bc31e870f0a0a0b3c069806284572bec1238269041107ce209872e8013131414080088197032c10141ed95da057c1fe41e9901227320ebc7e30b9e1f320c8c08b0c9505c644c878e829725d42f38642828f2b7c2c688ec82071ffc21b40eb8a42118c5594063830e1fba025c7ff0865004e0258343115203ac5828ae100b2004c17882eb055e255415a894d06760f0419c806300c203ec13f8ae480bf19bc32f401380960d0c4548aeb160a2b8402c850308a2289c00987e30a7a281c4b1887b153a2c2402f8039064615d457682d50cea0af42ed81d713ce1aac32f405f92c6176c20f401380960d0c07582af056a0cec4548b0515c201642288adf0026139c23b848d06722c24031806115c22b9435d8527021615a2009cb0515c20164009803915be004c7208e17160a2b846c48c8b01e21b2c0e8800b18ea04440c187f51aae1b4c278804b068618b473f8e691df2016427c8f5b07163aa4716822b0dca2bb479789e70a3e33f4377885304b2354c6b685f11526147471c8e4f145a3a2c75085c701461054780898b1d3a3a1c73982f91c3e29143048d5e80272b7c4aa804b068603ac15782b908860ad419d82bf029622a45828ae100b211440818955160a2b84025834301d60abc15c8443056a0cec15f814b115211441c583b70672004c0f6805f00c6051c1ea8aec82072bb41ea81710672004c0f6805f00c60184081810f028d05c61ea83351605051e0998adf15d6289c281842d086e05f40b88191087e12b4138814705160d4a025caeb160a140c228882909ce012c17881e912aa1e0456f895515c2016444c894514e62c2c05a8aed15ca09fc32e81f28feb28dc3de8a8e85af043c16b43b59e5e17fa025c82909ce2bac5828ae10a06114451389551612012c2ed853d083221ec2f7832315da2b940f2827f03e5012e2288b0515c220a45848b5b09f22b7c02541f38ad221aa025cae504fe079457689c1160221ac26080d3012607cc09c814115da016422883b5160e057c0c3804b0fea06f2414c82907aa2bb2414c4f9060a2bb42608ae48f7f20a478f43b183da01ca1d7c08101bd0d4e56f80db0f7e1174567887a83230d4c0c882ad075e0ae41d8478185e21e0240cc5650f010be617c8e4110312c56095813305bd01be040806e960b2c141ea8aec96270a941834145828a0aea582cb0509ce0bac27c845115ca079421689df08f22bb2588c1350ad1038e5d388a701c615941864b0591322c120a3caeb144e2c4421f827111b2051c1024b1184d6068c10241e983d207b43254b0d84de1f8c06b4b0592ea179c3214b0195ca13040af823290d72b94260886a90c31f7443087ca954f0794572497b9aa225ec5224a378c32134454744f989f20f5457644f98d5613e2496c9550aca29ca189cae106262a9a3bdcae1146e0c4e0958133062513e627c850315ca17ac2f68aeb14ee289c38789c10ada0a94337877a8a472b8408485228ef71d4c49344f98ef62c0457084f9125a2c12515ca2b086d2c16452870515c2016422889550c8625942a4842d0e920c1c56f80d301fa2c0c3108ae48ef72c143bd4b0b825604cc184477b891e2c0457085db15be12445728aad08f61dec045864b04fe15ac05a845116120af4583818704f52c260958133138d2c165808b04960f))) (q (q (ReplayFast.packedGroup 6 0x10040b18aed01ca2b9c2258b090002249c0b9816112aa22944f186b515d6176c56f85eb124e17b44dc863715ca0c6c172416381a62b9c576844b01ca22940a58ae11612206c0b0800112aa278c00b8949109615244e1864d04de2bac0b1835b0ad615d42938a6c82c72bac53b8ae713b6206c45282ad14160adc47388e902ca29a40b1870f0432269c1918ade8af309343d64575914a212c4aa89e30c3e161423b86270ebe1c3c333456b94ee239c47488cf14d218a438745599e2e14ba2a8c26b0ad201bc0a184bc8a7f123c5ad8017002a14e65738aed0c961fda293c955114a2524573897515c2053c20089c702e60c6c57242f988de1244045813f010a0be215fc2bf15e101c604e807106c1019e57082b10c8a014c033452187861b2c68c8a8f13d914461ec83d70ef9143e79384f98bfe20aa271caf1114a18ba267cae30d5619ca262c53d144e1b7225fc3a3073512363a18628891707c455644778ce21e82048cae50b3615a404844698ed62bb222dcaef07ae1daa213cd5f118d02f615882f30179107e5708c8b02221842208c59d0c510e9e5738309169a0c3a083cae30d5613d4083421995d2229c3a84211874e20920e9c1d309a22b8a07dc219042203ea204cc7515be2b846458111156d0fc66a48ae51abe155c52f438d9e060fc21a1c1e515c90ce61e186cb1a322a3c2f98559152e352429c838d14321a6a191caed0896276c2008311060e01040a4806e8627183c55f8f2482ab14ec4374007800e055444c8704851f289c41d415582aa17ac2f68aed000e0bac1ea8af1114a0c4a0aac323000e0bac452841508a20bc457683c10bce2b8402c85ed0bd6255457582b914ee2104513870f0f12249c165896b0f461d4c14782c9054a0b4c184827d02aa209c1fe4323800e0ba405a82eb0bce176c56f8af105de226420a83c108a229d45768ae100b22b940af80ff0cba13044b7810913960af215fc4c109250a065788a7705010ad62b285d0855f160c22d429f81ce063a14cc8050ee10a06387862e819b2b841ab80cd08b9032606481de84fb0c8c3f9426392aa15940d742519132225a03bc0770561033612882628153033405481bc80ef29d40a0807684d30c2c128c12d060d08fe3f185d6845f0a9418341eb848e2b920efc0b10065073e317865303ce1ab201ac4e90c5d004e28f86ee800f001c56f89630fc62bac420822f15d6289c420800715be258c29e887b0fc600d42e7850f0026073c1ea8aec839f001c56f87a909ce073c2e787e308a2077c15a8a5b057d077e56f87a909ce1acc2e78aa70fc6258c5758a27108214f443d81df0f0a08fc2d7869108d207ac3e6423f95d620fc11f842680272bc453b82b5132e1d5c2af87cd047e294c30b8613101e004a117cae100b209a45758a2710822b7c4b1853d10f6114444c8251045e0f54576422f95be258c5758a27108214f43f184510776139c13186b304fa08bc0be842c84a32b7c4b187e30a7a00d45758a270cb621044c188ed0bb6122c357866f0b12106414c86dd12e617bc14f82510aea2bf453f823e84d32bc444e826915da1aac140427d95be176c11141cf800e2b7c4b187e30a7a173c28787a915d6289c420887b006a22744508ba511360d0c5788757047e139c009851104fa0b2c1ed830508d210243e64007839e2bc415c8aeb14ee001c513884108a222744aa82af06722bc415c85e705661d74402876486732b8402c841107b60ce4317441195d62bc453b889d15ca2b8413f805912aa2bb40af884108a2123415282c7058a1d4c49384e90576107c0ed82cf01fa10440318097012606f42bc818b019a146c22e89b108ed024604886ba895b12ec46b448d95ca2bb457889d50a0a263c31e875d0e1d0c6e2b4831b048d073e00384e709b62d6c270889902962b8402ecae504fe079402c845115da121c16382c502be289443580630ad206f402e81cf09720edc123445f82fa1c5c0de4369850e0ac2003caeb144e21044aa82af000e117c1b483d515d9117e5788a77113a117c1ed862f0eba0c4a22fcaeb144e255442082af15da11440a58ae100b20c4c16785eb1606107c163830686272bc415c895515d621042b2831312990da6576836908a22b9424381e504fe057c163845f16050da60038ae106a722640a5400795d6289c4aa8841055e114444c800707b60d4c00383d515d90d4e5788a77057218bc3ae84e905661d4c1a98ae0800f2bac2288369000e2bb21b4caf114ee0ae45768ae5085a0da45708059077609fc18382c712cd0da6578889908a20acc167875d00c61924282863c85cf19bc2b2400795d6289c4aa8841055e001c22882e706d22b84432842d160629d44ef8aad15c90da600382e708a222644aa85e712ea253c2168b0310ce2a9c4ef82cf05760ae41b48ae480bf1d5c02f43eb8fba19e433040e381c61ec205fca8307d6293c05f825f13f911de0a083568887226453f890b141510fe25f83bf08091056178895512990c3651b830d0785063e137818e881f1c7c33242b595d6210415a44098c2e184c47d41dd908229dc41d81dd0a661c3c4b54353854a0712083c7e50d1d0316062810684c3258c130434391862304271433b858a0af2009cadf0fc6286a003c01315e2001c17588a505e225544a684ed0bd617b4281831395e2229457582b914ee) (ReplayFast.packedGroup 6 0x62c073816913ae091416282bd063616a20c5cae7040a082c03f82b100a60c1c18582c506350366434886709d2229453b88410322190c0c580e701b22b7c0d788a504a906be2b28229011215ac500418b914a21a443381910c86210453b84e9035e092c043841d03161c44570424b84aa2b7a0d7c86710d2159416882a310d2219c0c884e90aca0b4453b88a50e1e29a432181af0cd213345708a1d10e6288c0c582a104961f6c235424b8f9e118414b824b0ed90a8e56f818b035e2b8212ac5830b6e23a4500424d89ce0474434886709d22e8c04d848f15d215cc4528a77108215140c88643049a139c247809b00e212442378573011210740c5871115c1093656f85830e1e239c534422981ce08a436041af89d214fa0c8c5db0bce249c56f8ae105a2062a08ec0710136123c237849109ce22c41b58adf032201c427388b106d62b7c04d846f0922047404385e715c210745738167064e0254572411d892211bc03884e711620dac56f826b010e2364561848f128a25a44d4809d023a1c44570419195d215cc4aa8089035e1074570818b95ce2b94245816682d327443cf40f588962bb206cc26b133501c60388ae680f32b7c0df871708ba020c43c40759d420fbc17f86a70b8e3a7c051898b0ab101c604d849109ce01e43888ae100ea2ba40388aed01ea2b940ae816680e301d45748b5b09ce01c43888ae1116201e428187450136123c237847b092203d43ad816701160f4c0418aeb14f22bb43db844b01b202d432687e10fae190c42a851b06c2186c3cc809d1099036623d8b5b09ce026c248807911621c44570807515d203d43ad816715d6206c1528aed0896022c041810905a21c9c43c895f0ea6249c06c861b0865047622e809b01160af40a0866c80eb2d6c27380710e222b8445880790a06026c247847b092229f4576844b023a17b405a85eb00ea139c248809b00e201e45ad871115c2140c247816914fa22c457284ab011201f438641698eb6059c04f88dc80eb0ffc1fb82a502d201d44aa878f15d61d4c0c582ac82d3059c16882bb0ea62baa08ec4e708f601c45ad87450c9a1f5c3f088b115da112c53e850312aa212c321856312da25cc575811d0ad6237c2ba858508ee05840b1870f0e9e0ffc50884d482cf192c1b4416582a6117a03cc72715bd01c6038816700e22b9c03c816482cf2554574407992be123c237895d12aa2b7c1af807900fa06420b2cae700e2059427388b112be026c247846f12aa0d7c03c814b00fa022c1b48ae082cb257456f40719162139c0b2894900e225d4570411d94f22ba4505821910821c3c0b1811d05462bf2038c16509ce25243938adf12ea059c0b28aeb013605041688a7909ce25244a2874510d215943a88071108216142b588de80e32bb4045848f08de11ec248807115622b920b3c72715ce059430d828715d61d1404d848f16b60364576844b011e1f2457288090a46022c24582b081b31d14326826f09ce186c14389450136123c43381671672026c2488b5b0ebe0b3c158808b021203640cf8aed110e2b920b3c7c915ca2024245852301e5023e35c843280eb023c03a416595d6176c56f85e715c22b9c0b282870136059c15882d1124e17ac2f6874502c6139c2b2879511e225320b3c5e715c2176c56f80b5091e124421c807282cb139c2f38ae10bb62b7c05a8ae7091e1244178894d02ce2b9c17785e715c2026c0b282b10116024c572416782ce17ac2f6874505a2249c575879511e2058a0b3c64b064e1a04574808914fa1d3457541658bce2b8421c416394f21c3c53440f588720c9a079c08b0561026e2478b5b0136005c00a8ae70c961fdc576409b82ce1d140b18ae90002123c237847b0922139c26d84e116b6140c06980e505562bac53c809b02ce058c1ad8ae88137095400f809b0bda176c05a85e7124e17ac1568adf15c22664338845d10f20d1c1d48aed02ca2b942bc80f481372b9c3a28ae902d20d1c04e809b00da22c40a5864315c22bb41e0864d089609bc3ef830701b603cc11c416995ce0d8c2f48ae115da112c3938401138e2b7c0b48173049a2b9212acae715d60aac07280d30e8a000412a87450bda249c2f589990ce2206c0b0879e84ab0954573854915da276c22589030579095657089750c8622fc29f424d8f5a093412a8afa86c31ffc219435b8e4e021c56f41eb8a920c1a0b3c16315d2000424884e702ce021c56f85db06b6034c07282ab12ba2b9c0f58ae10a9222c44f18361009a19341378a9f15c90d86183844b15d90d6e00b8015091e2d6c573864b0fee2bb20f5c5db12ea190c4fd8a5d092e00aa0b3c163091e11bc24884e709b613845ad8a6d02ce29b457480d301ca0aac573852715c20e24233835b057a15240268307061e111c18d8ae482cf0d7c038836102ce005c00a8ae70c960aa44588ae714da052c0f5453f8ebe11c2293c5e70bd1119e1228ae4871329b41218ae483d72b841ad854903d615a457241eb95ce01340f5831f06362b920f5c30b088e07aa1adc5db016a2b7c13588d911160af214dc5db016a214456f411d8ade15143b9811d05361a2a15bc38908cd0ab657585ed124e17ac38786710d1507365088aed089610020b2c1cd02c21e7a0b1c4e7114a14fc07280d308de11ec24884db09c22d6c0a58ae715c22bb440d844b11c6)) (q (ReplayFast.packedGroup 6 0x272415084f503f2254c38982951299032620b82430986198426b8533018e13a43e587d10bd61b8c4dc40c7811622c402e8ae3091e11bc0008867106a1d4c02382b1054a0af44d48a730f4626cc5738053074d011e00e808b15be22c4000886702820ac402380250fa621fa060c045116211bc2488207018201745718045092211bc103847b0e8a10ac2648161083617ac4c88a4b15d6289c40940c1813e2baa053cae504fe1ab204fc74501a102764e3830b009a014c15e82c1056101de458805d15c6139c2ed802700ee1d7430e407780ba2b8c3f186f680cb09fc291404b930e1d1438588090471011623d8491014e027457380c901ea2b7c06380a7008a123c2488ae5155a0194025844b15d9019603b82b100a601942a4813b025e0e9a032cadf00ee050402e8ae3083612442478adf15ca2ab402e8ae308de11ec35580650a92011a04ec0a50182213203bc47b0922022c04f809d109901964c4826f0131012e03280a701ea12442478adf15ca2ab4237804b0042022c07d404b808a029c07a80c9016a12442478adf15ca2ab4043805d15c611bc23d8b5b08ba012c03b826f0fba1c244d28099004a03ca025cadf08ba037406d803f04de07dc426809f0562192c014804b09ad03ee325816880ef0174571849108f60114053848f01ea2b7c5728aad016a1aac22e80c90bd617b406388b101f6017457186ab09ce257c24880a7091e2b7c55680c7008a22c423d80190cba022c3e982b110ce009403b879f0e121f440b081f711a103ee2b482bd109a01b404f880905621f44029875901fe15943e940c981ea2b7c04380c7014e0194022848f08de252c1b183a915ce139c4af88b100ba2b8c247847b0922136c2708ae50d522ab4045864b0562050402980fb07821dec07f8425019103ee573805315ca190c4a685eb10ce159403b87570cce058442681f7048e111c58a82bd004a244a07ac05d15c6139c45886ab01b103961118358808f117404582bd0562011c07f8ae481b3176c013823f0eba1872063c8b109ce052a053c4e715c222c40a5409b89ce22c40a5406d803201b40534065808a22c427380650eba1d6404d80c700ca1d643ae88b109ce176c30e40c781ca1d1456f808703522b9c57287590eba22c4247846f08f612442738b5b011e003c05882ef00a6098c49686d901fe0a9411780d9084a031c0ef40e584c62b8204dc0650eb222c427384e9124e212a047cae5091e11ec2488aad0562022c04f82451099019602e8ae30136019427381a9036206cc45889550aca1b644a688f114d229dc575406580ba2b8c047876501ca0174571808f0eca22c4273864d04de0194311864280cb2b7c247806501ea01f42558ae481eb2b7c022805d15c6050415886ab059a2b7c02e8ae3011e1d9440488b108de11ec24884e716b621843e5882115862364276864305e22b9c1e0805306ae1174572832301f604c43db40e5900a2b8206ccae115ce12ac325832281371f8c37b406580ba2b8c0478765101211bc23d84910116027c35587cb0fba0194119408f924e017415c8ae2808b0004458805d15c611bc23d849109ce136c2708b5b011e294404d82ab01a60394575804515ce140c5718aeb144e19ec06981cd0d562bac5358a7115c6289c1558001047e2b7c50780d90fb21f04235864281b31f2c57a865f0bda17ac570803f13720584572884d0ad207dc489404594f21d942ed80b50bce17ac56f8ae10eae283c3e8826f15ca23642c889a50086244c1d480450456182c4e3409b802e00542478b5b15ce192c3fb8aec811f0174571808f002e00542478b5b0a71023e281856d144e2baa02ec05d15d501de52e89e280e3023c238405d80e2026c247846f0922139c08e824d01b201740c88adf04d6021c46c841d15ce0bc4143814100ee222c15e80f502d106463888ae082d32c244a5813b025e271a03ac315048d017627381af092211bc04d807109ce0474573824d02d20b3c576844b05e21d6c241843b174622fc27b83c109b613840c884e7023a2b9c576844b05e2026c0b482cf1c2e36240388d490da222fc0a58c8b01e21b2c0e88d550da613c4248846f049a062c6398ef91e1e2e8c27b83c10bb62d6c23d848f01b239ac434886709d23cbc7168ea909b61384044808511da18a40458cff134623a45728d5f0b7201744e582b11d2a39fc326855713ee2a4c68889eb00a61f6c3f48a450a3a1b9425c830710ae387c28f812d08a638d437781d3057a28b4541825902323a2c73986ff00e9064653681910562014c25c8307025a0c6c57241af8e222b820c8c07105f22b920c5c087083a059a0b4c4e7049a047457380710136123c237847b0922136c2708b5b0aca0b440b4818b02ce2ab4572418b8e222b820b4cba302d222c427b4169831629c4535893302962b8443488670aca1c3c178816915d9062e4998d490bb621a443384e90abe33fc1a481d11aaa31cc1e189a30b721b443698d8915260f9c38780d91cd63cbc7168ae705e23aa453482a70296239c5468ae119163c3c5728d5f00ba3a5473f864d13ee34443ed87e9148a17cc42b863f0fe217243728e3907e2147c422882d0dde28b47398e8b1d0e3a8474e85c713160fd426386ff1e2e14bc23e86a30d42385c34f416995ce112c1e082d109d21bdc3af8ae5139609bc3ed846b05b2) (ReplayFast.packedGroup 6 0x496577844b0249154e57782eb0aa50496175842c81ab049406a456395e213041ad4561958a2bc2155c2ab05510a8e1518ae286df3a4c1b78e948abf25d415a45598cea13122a3cae71c5a27ac3724541928e2ea44a244f395e222c427945398c4a2b8202ec05d1d2914de51386790fd9149e45c877e8a4314f432f4517944e1952287cae30fba1ff213ecae7057a09f416285768a1739fc3168e871d423a7427fc5c71316101e1fa85b2821b0434203840d11ad13ee33c841089e712c457644ed9e2e1c0428744e3971a198a264c3db0ac1126e1218aec89332bbc325842c82db079425e411f80ae052408f816c89231cdc41181d282db05cc0b6448f8c9e000c11e446788ce2bc2245c70f0dd111de3ff805a85032bc4455828088df2bc444e828088cf1c3c53c835682f70bd40bd446587c61192230caf1114a0a02229c9551075111e57782eb13cd08de04b823688871ab447c443994de08ca215c98b084b2b1c74f441d89ce0bac1ff4417810e081450a84af0ca51056578849b093d104657187570cbd0ffe19584be87ef09fc02c81bc84c7130413143f1836606ac07389b915d507c60158af083df07bc0f8864a811f0f0c04743ef90a61504571427384e62bb21efc55715c90f7615d854f0eed0df61be8d2303a20d2467f8cfd1676349215bc2b715d1038e0718ae8813b0274573426384c62bc2048c01501210eae57489630d0903ae0758ae880cf019c570424387aa090a1d4c3dd0a410e9e5768ae502ae213406787b6817b018c05e40fb87ba03ea1c6c78b15c502fe05f8ae68713162c570406580ca2b8204fc7dd013d0dd617584148533173c14c4275875609d21b5c4ff15e10a2e1458ae886d3282c574436187be07bc443435b95e2145c24c435795e219645d5862e868f299c578407d866201f2193c44315d108be1e0822e85db0bb439e432383c62ab2143c2ef050d0c5644f8800847b08f4749430f946e268a17fc01d0032074a17cc8bf0b010b8601f80d685bb2ad457442d98622010418342c18af61042156caef085a2ce421b42a787e63a7474f862d1cd61a8a151c7e302d10a86577862f15da0f6c2a3426595de18bc57683db04c9099e13382c8852f26841f9429585aa193a047ca05011d098e3d381db175e195a01ac03515e10956573830f162e0c42127c67d0cd61e7a126c2b1006e0732033c3bb00cd092e7918f591411091e5768401166e0ff2121c045098225c211ece9506f20b8211ccae10a9e178c2d5422982fa2b8a105c6e30db907e6337828d0dc619820e2cae705d611440e241eb89be13ea0f4c2ab0e8d077e57484b306ea236a063c0c715d907760f387450b262b920d7cae30fc61aac29b416995c61aac4cf4129847a2b92087c70f15e1034e53b84e280fb01f425540c7858a2702042c08514d9030e4ab8ea281370f041dd88b112f1023e6888ae319fa134453d408b8c96154a03bc9d907ed01b6222844911ad017648a891d15f9012e57684c11221011e78784c71e2e0e32022c04500ee2b82022c46f0922012c3a28ae50136011400780170116023c023404580962b943a287590eba2b9c02e8ae30d5622c4247846f08f612442738b5b155a192c02280b50282166400084e900da02944c185650a66031c094826f0f9a2bac51384f28137012c3ac875d1162139c56f85db0c39011e2d886a8808b0114573844b15d9011657384910096123c5728aad0c961d643ae8a5b116211bc04d85ed0bb6179c49380010562014c0228ae700020ac4029864b018605a2022c49100961d142478ae5155a1d643ae8a5b116211bc0618ae9010e01141728245008d026e573849100961d142478ae5155a192c3ac875d00ba2b8c355846f08f6139c2cc80d315ca2b9c2a4809b0cb9034e052862702d1030e496899d0db1012e573805d15c61aac247846f08f6124426d84e116b611c411f8adf01a6012c16785eb0836142c57281af0116192c061805d15c61aac11f847115be034c02585eb08362b9457382cf092211ec23781af0116192c02685490cba05040e68aec818702940ee81410562014c0f48053084a111c0ef854901fe043c0618a8883d3008c573854903d604b404e41dd95ce0aa4584844b15d90736573844b058e0c1a069c05d15c61aac273823f15be2b9c458848f08de11ec2488b5b059a17b4215850b15ca06bc556808b0562192c03680a5018f2b9c0268adf109621a42a48ae90dce021c127835f01a60e9a036c2a90556212c574404b80ba2b8c23d8491018e01b44bb804a80db008400f801900ba2b8c355823f15be11bc23d849100d9031e0638ae4835f008400f801900db2b94354806f03d201b20c8c3ef08fa0bfc08ec62d1cd5031e02e8ae30d5608fc56f84711162123c2378491155a2bac387811d010e0114073866f0cf2081c15d8243018d0476575870f15d229dc53482b914160aec4758752814b2b942b482bd097a029442640478486011c2b440fb8a42291207acae912aa2bac53b8a27141629040ee40f3807e01aa068c70f15d50326044808711d9030674f898a813f09bc410820480ef139c458814a808b01dc56f808700ee2b7c02288b100ba2b8c247846f0922139c35580c115ca12ac1228aeb144e03245718a270d561d143ee82dd0e16106c53c809f08561bf433088070bd61b8c4dc8867106a))))) (q (q (q (ReplayFast.packedGroup 6 0x16e4549849f1aa2134468887e318ea17243a785d7005e00a435c84710812388435087ad1b121f8c3ee84d108e21024710834b15be2b840888c8b18ea35247ac8e2d105a38d473986c11d1a1bd42038e2d15ce09bc3f187dd08e22b841d78adf0222322c63a8d4909a23624410870901862c3470b810b07462a4475485c707ea3d6473f8f0f15ca357c37f8557079a1a8c067898b008e11f40c88e930f8a3a52203cae91e5e2b946af8e7f0aae28ec31686a3019e3a8420347ef8f861f8c56f8821161a257c1d189648a173a8c74e840787d20fcc203434b8fc62b7c2388ae1022236243ee84d10812322c63a8d491eb239a47358821161a385c55e8f2f07460d2c3068ea91d261b045728d5f1cfe1bc42ab83cd1d1639d428543af95be04241d747ed8bce28f23f4c7dd031d122e2458af08fc3008400f801904de1f743f1806f15bd0e0e178895f070625123eccaef08a20ab234fce1f0d3d1f5656f8ae1022231d46458d8915c6134467e84fd1abd1f3e5718359059214ec1d04665928a0bc44f38ae68a2f145c57544cf95c61f7426744259c421832067c6650849032e06780ca8f9328e43e2c91f0d251f063478a63022e13ba3d8cae5146a04a23d7c9eb15cd1eb63c586b08f4f173c40287688f430f0c2d28cfe8f3f13445658a62810b091404246d99a221b62248c49114c51e66362878b9c5a38d216fc2df16960c223c0cae107761972221c5690252025c221452595c2025402c845d015e14923bfc5e713251c9657488ad0e4917d6532881d0c31005e0d581b10eba05ba00acae7002e00543d785f48ef7079c40487c885af053416b43c387862a3c51489bf0b911dce41387488edb26ac4d6867e8ea3077c57d474f8d3a1ce434d874b8aae1c2a3a4c98b091e3a723a3ca8f0f7a03c239eca630f7a1a3a39bc3d7058e206a123caed0896091a186c0f1061a322a298c5650cd50cce4858531066513ee5718a2709f51cce210872c87d70fac571407580ea0c7c2b4431b9526185a03ac07506350f1e34b85b885af0f1c0a482d68b472b9c32585a305610b6e16d891b122e0b22398c6b714791cb626081e50c6d1c7e2e48a6289f714cc27d471390822554442470d8baa269a385cd5d14c51bf6226845e8ddb359c0fe46df9b122b8c67e84d10692167c1a740f181e22a3c51489bf15951b663428d191452169467f8aca8b6b16d457446cb8c3229942688cfe8b6b210454385b5140d127e368849e869f1a4434b86d30b720d3a0c1c68503051b167288a2c8d83394455046b19ca21bb2357ce4f1541175e3f885d68d431fc471d451d8a3a175a34fc51d1c750f166bf83c48d3735fc522437d86fa355234cc37d1aad002e1be800a83a307446aa469783a2355a348c1d100150fbe1f786968d1f0fbc34c461987de354a1e1c3c30c3110de1e186ca81e303c430c43fb8ffe0fec21b458b8b160aea249c49315e10fc60d383f08117022c57743dd8bbe0f72048c01901210ea61d486b08b6716cc57040d381a62bc22baca770ae914265428508850306c4140458f913e273a05dc0bb0b1d0d9e1b38af088931124578424f9332093a345c951029513ee57187dd09f5127e369849e869f2a4c1a7449f893e0d3a343cae51abe155c36a468581e21b2a14ccc8b053231d2340cae51abe155c2c4467d8212020c07043a187422b8a114c007045119ce35a84948cd725742ed85408b1f0cb42c7466793c22b8a08dc11b0d0d185608b81190c2a170a035c06b0579199635289a08cc712bc574883915d5198640487648cb71d7c362465992ea253230fc61f15e1109673586a50849088e56f853d044519566918d2505fe1cc451f431795ce0c5c18840418082015c07f464991762bc231bc4af089201141ea84a488ab28bc716869e880b0efc22a84048c4b111c57644e395da0b1c4e043a189c61992136c32d066a18cc57441eb896a09b41d081ea8b2709ac2c9441195c606a40ca8a270a661042311c24915c9187e1ea85628c2f175c70b851c89db028c2764613867a3a4a187c30f0fc633fa2fec5690be70c5c03a430f95ce17cc1878af10bfa139c5774603821600f407045fd8be60c3c3f18ae315e2111c576446987b611a22facae7077615aa1bdc86906f50c3e18783c318e617f42fa886710d2182427485e08beb17d4458860312ea253a096c10913b900e657381c505d60eec02c812d00711826274853e8be718244588af1115e2bbc18783c318e6180c2fa85f3100a1d7c4bf81e709262b942608aec8c1706641fb460992ea0c3c1e18c730bea180c4a445f392ea22cc4a445a59a2213442cf449f8b722a4a23dc27308f6195a072c0e50b49124e44c88b515d212bc224c49f16b6124a222c44508922bea2f8c4e90531023e047869888ff0f6c139847f068d17a63ed87e915f9178e16c82bc852b0a5411e405d80ba3a4a2ebc6df1c5a38e22e4c3c30be516ce02c83bb01f916c638b83f6831b063452245ab913226022cfcd19151d0e761dd8ae6849f069c0d581b30eb2093a0d0c0e703420e722ccc08912c1164640482348b1b05fc158458b908e20c434645899ad636022c0cd231a4a1cb43998afc8a37146c5754491843612422bdcd490aae172a2bcc7e9111915d62d78a0f06bd146e073851b175e19ea0e1c04f038606f22b5cae7058e270a290c52115c5) (q (ReplayFast.packedGroup 6 0x28c38044ad81463c62255ce8d1d45124e74586f289073a2c75144678da21b52232c6910da5002e00586d288733d64383442f9eb21b22206cf590d8d0fbe7ad870687c73d6c36443d19eb61b1a149c94305262512044c0890c510cce4838332862b17d457742f98baa0be2140c19509f501d62f98074812322c4249400d801a024213ac4db04e90996453870c846310e457241eb8e6e2bb20c4c42f15dd061e09283ee830710f40f5417b83520a02092c3c30c3101e603c8aee818f060c54740c58a3e1bc203cc0c715ca03142738af10e8a29e41ab83db13322b9c092817b00f20c541594079818e03141cc8ae7018e03142738af10e8a29e41ab83db024a2ba403c8ae502f626644cb85df030e1cac37d89750711061e03c80c7074603142738af10e8a29e41ab8999132e2b941ed8ae7024a05ec2ef8aed089a05f421a843b02be137c27281c3100a12543c583d104ee1bec45c85390c7a12c404386cd04e621e415e829d024f10340934079818e0e8c57280c509ce2bc43a28a7906ae2b9c092817d15da057c2268997133202cc1fb803907a201e20bdcae1016609fc0bd83bb1255049657180c7018a139c578874514f20d5c4cb8999124e106a062c125030e0f6c0638ae710822a1c1758451045210c42b68671018a2b8418a85650461061e0638ae9024a2bb41ea851909e5049609280c70bea2b9a0c2c8b104c504965718125000e2b9a092cae9018e2bb42268ae3018a2b84572812515e206141758ae6830b1acc57b412595da0cac39640c5824a03140c280c705d62b9a0bdc17d15da113421a843d08760ef4256878e818b031c0c3817b15ca09fc059818907c20f8c2328587012a12ac1328ae7077601640628ad084cb0bac5734189830e06243ec8ae68313031c1758ae6830f0494571800715cd0616578889d0e8a2a1c0c48264824b2bb40638ae90a32061c2798185018e05f40928ae6830f031c574832b0d5a2b9a0c2cae9018e2b8c3ee8187065a0ca40c283d90bba02f20c2cae9018e06140928ae6830f2ba406386ad15cd06160638187030a108c3568ae6837f33fc07883c3191631d4265865a818f2bbc06341598e621a2a063c0c70bce052c45788b30c71031e2338ae715ca031c5728ae104fe2b9c02c846715da057c2268af10e8a29e44588357096212844cc86fd124e024c2a480fc818f2bb4226815f02fa2b841fb81bf04fe016414383d51382031c27186fd0a4a1cec049816701fa056418084828a47179c05a85228cb3255432c446795c61f7433c841115ce1aac33387230dd6119c3558aef000e2ba457287c50fda2b82233caf108ce1d142f587748f8b2bb41ea84e302be114403e806307ed119e578874508cd1e660db829489f301147ac8f2f09f11e3e1de817d089a0a7421a843d02191a1e00586868f171d7c24a474f98ea107a248c49113f9001678f8f210f72104c0024275887a09d2219c57d08651d263c586c08e8f06dc51c46239aea188c6b94709804600843d741b7836a06dc4e241cb8392072c4e246f58032006c3d7418995de2bc453c8745031218bc2508999124d12c65768af10c7a12c4139896e8c1b385c55e860d0d8114264ad85088ddb11340be81bc8cc3198457146599132196233bc953129908c654388410462255444c87890f1e19da356c2eb097d1a7634e80308c17115473943d39a321d1a0acc1590c160f4a320c74515e1011e6af804715c905960b282bc8ac32bc41ea84e70ac117f60f482b08beb0bac3ec45c59cd62b222dbca830d81145656a80e886ef3a4c1bb8e94880f387c203404794ca011a285ca650d3913fe6a886ec89db0b543d744078d421e621f9c5151e5e17121d7c95f074625321a5cae50ad21ab212dcae500322aba129c5b70b0623bc46f423f9a221b6430885f4845f2b946af85570c8107e63a48f0081df2b2c4028c8a81d320dc36240cf8aae25ea061c4d114ca36245728d5f008f359c018c5570e7100be6a4874e8053033c4c540118faa2b92007caeb030e1ae402384c315c2003c3e8802f005a2b9c1668031030234446c48ae315ca357c11f87cb0faa33f41a485a50d2e16e4549834f1916134463a8adf022203ec2eb8e210d421eb44168e2d1c6a1b0400883bb15da112c404852304d21e0415e82531cfe3a2c37a8f0f0bd63d642308467152239ac6a48ef91ce628ec797834a802339fc74586f515e222c456f8cfd19162b8c2688c7515c2044407d882d0bd63d64754802915d60044578402985762bac40182811a9239ac2ab8e731476030c0678f2f09fd00465718a2703f1003e35c803100520604016802f15e2011c0f382cd09d22bac57388bd15c6130c008800f001a219c3a98aed054a2b94570844b0a0208bc2d183bb077e026c3e9894d15be233412d810b01de03a4294845704e217f20aacae3144e267c1ac815505910d2e35280cf1d460fcc1e784ec808f2bc40c08cfd15c6061c6c4802f00520b343ee87e3008e13a445e87ef1cd22ba41a485a50d2e35242dc8a93093e35442688d1118ea17243a785d715e22b942ab8d5f14c627f471086a10f5a1d643ae862d0aae352463a85c914c627f47108e2d105a38d473986c11d1a1bc4316855718ea2b7c5788f5905662b846458111147639fc35286a31e5e142a023cd89030233f41a48ae3030e169434b87dd1a92) (ReplayFast.packedGroup 6 0x1d740fa88890a5e201c27a8a8d13e10cae1f48118849729c4511857882333c04258869108723c3c125411795ce33fc57185c90796344408b811908a2016401c827f02c90afe05d815f04fe1f9c05e805103361bb2142c4391df21462033c44b07760bac02c80390ad6057c033845e83f30a942d141f3944e20d42de4169975e18f20a3ce6b03e639cc7168ae71c2e387c0b48e35028d07ce743835b091209642e38a030e0607e42ef41d395d229dc31a41a3824a359a0b4ce6b1c3e101c71a835b0a4a120a08ec98d023a10aa045c3610115051e78f8f210f7207cc54140c9836e193a046cae702d20324046814715c502360b480c9011a2b7c0d181d315d9068e2ed88c914621d0c0d141d395de0696273844682d305a40648adf0bb62b7c4ae854110d2219c518418d9ace06320b4cadf0bb603243ef879b15d22bbc57284e7065611e457641058a6e2b8a064cae71cfe06946af8105050a2bbc6c480c909ce2b7c3d48c8b1c2e2b942ab8d4918e6196c6a88d670e7213b42ed841907822b8433582f109c2136c0b48e731cd2074c57641a598e610dc6a485d91c2e0a145778d8909e207443408a930a3a03242738e2d13d22b942ab8d5f020a196c6a88d670e721acc3168e1f15be1ea464584ed0e921bc45758ea9008a3cbc3ce85c707ea3a1c0d28f0e83a712bc5728085089613040bf89cb0e5a0cc41a2809d00ea29b20d2c98d15361c0c1f783a507a217fc77c81f8820b0a1457780c909ce2b7c3d48ae10cd60bc42ed841915ca138426d84510bde09fc03a886b15d9032663984371a92176470b828515de362427881d10d022a4c28e8ae50aae357c56f84e70bb63aa427084db16b601140b48aeb15d239ac28f8e7f0cd638b420a89e91592124c0d28d110cb635446b387391c3e38d45418e730912171c1fa80c915ca0a145778ae909ce01142578b5b029622d415f8aec81932b846458f0f15da0bc47168aef15ca12bc04285571abe3aa47978d4908961cb4260817f116a0cbc19884211396190c3ad80530782041477c82690192074c15e8cff023212aa0d2c28515de2b7c2738ae515d2138426d85db0cd60bc42288aed0e5a13040af88b50296190c57085a90bdd068e0d988a31305032606481a3034a0812215c6a5085512ae70b8a030d220fbc1d283d10bfe3c9c0fc8f1f1e421ee435388270e5d12264ab84aa882b12bc7208e430e121bd4438807510da18121adce7f09250b9e536836316220d7a142caed050a05a42238ae6855f2b5c2fa8a8a8547014c0cf8032850b2bb456f85db12ba05a41428ae911321992142caef15da05a456f895d0bb60a1430f8ae4850b22c4332425d800e33fa111c71b0cea1aac26241ff8e3615620b4caef15d60a142738ae3144e2b7c29e895d0bb609743f18223091206bc0b482c9107a017c0ff864c80bf2b8c3f1895d144e14f402f8818850b2b7c57187e315de0a14575895d0bb623b411182af15d22bb425783d5082a0d6c45a827312ba2b8c3f18a270a7a0a8c0d784d709a60b2433787f90a1a15940fa88fc855f2b7c57187e304c22b8c5138adf0a7a0abc17384d6850b2bac5718a2715be14f43f185c315d22274420896314ee290443d82850d5605522e1caef0b862b941218aec8b871754571444388862b9205fce2d1c2e188c70f8e351916352463980bf0b86045c34746ad83ce12522e1cd4918e60f0c6a88d671c2e2b9c56f86ad15061a3c0e585c2830f352467e81870e720f7a364c6f50f311b1e4ba88b105691ab6716869b0f7602fa311cd49191603c46a88d670e72188a184c12f061117a65728d5f0aae1ab455145d983a211922d4c0751099010657080410b51175656f85db0d56009c00b85d4832b069c0ca85d90c3917562988ade89db387c27642af95be175415744ed9c5a38d427645c38b861a4a235c96d12e6176c23585e90ff61f3235fc5830f0d170e0dd85c28d5b344435644ed9a9231cc56f8a83017e072c04785c3022e13b2359c82f0f5915c62b882c8878b07f43a583c48d5b2b8c67e84d10e3d14be2ed87708757118c1d543139e060c4a051cf27014513ee27d8f0f15350a363ce85c707ea1a8c23e8e87131a0a32189cf0f0e063c4c794842f074a0c4c206428d9e0612c478786910a5d082e57285571abe35246398adf045e27f43d5868f0f8207242e1416f8fc61aac29e8a2712fe05bc146866f04151a7678184b089f7131c27d467195ca19c434e881d030d1a463818f0e8beb17d414a467180622b92192c3590649196e21b87a089432bc445e84a089c71a642dc424b9e260e9479484e28147028c12540c181823c047898f29085e0e94206860f1e46132c56c8a908c732b846458111030d149612c8e730dfe2a0c21c86f5036e0e9414a85248bbf10e42ef45dd8bba0f0a30cc8110c85051640881448beb1d1c35141f99e1e2bb47938f291e3e3c843dc8f13082607e203cc07915d517ce57080b30f01120e73f848289f710e427d45df89c60e9227cc4930d460f3c54586ff14063c9c27c43c989261a8c1e78a8b079117763de859e8adb0f441d240c781e21ef406345258f2e1032256cf010959120e2498e8704b2120c37f85c70872146650184fb874a3c9c27143c98dfe280c21c8f270792138e2ff840c87d33a741f444cb8d7e3c92263c4c70e0112c62638f188147))) (q (q (ReplayFast.packedGroup 6 0xed211acf031e25089671086a084473cbc1f7420b9e5e10e2101cf2f0d2907fe56d849283f31ac424941c78a3e124a0e1cadb0ddd066e35886ee832b1ac43784125824a1d520c6ca650ea9062622a86c082e7115473a416f950639d20b4c2e115bd0396072867080e301c4574402f81ca00ba0a3c7e30445046639e808e822f0b7c573411583520a02006c0210019039602086ca818f057c22c81c2810b15c4574407f95d22b8c0d787e30d5607fc1d5407180fe078c173406795e222dc4cb834680bf1164282405d847e0632020c0c70cb5005656f85db002a1f7c02f81e70c9900be01781c7030d00565728adf12ba31cc21b8d490bb20744575805f03ce385c0f285571b122bc4278824b11621bdc6af8681017e38b43f187db15262a5454689e919fe147431f83c315b635446b387391c3e38d454186af06b6045c43480f91e5e39ac739848900e22b7c02f81e515e22b9c57581e715da045c577844b10d203e417886f70fc62b8c4588263017e02140f185db0306019c1ca8385071e0e6427280150d721d6c21487a70ef60b1c15581eb09462b8402089c713b608940b982bd0202044c08a8750802b2b7c02f81e703ca2bc437b87e319fe31cc57585db03c62cfc0f08aed15c6045c4338aef1272019c02e8ae7002a2b84072849480bb34442e48399071e385c6c484371a9207443408a931c5a27a42ec84f10a3a092c3ed88b1017e2a54546863f15b6155c6af83c31aa2359c39c8e1f1c6a2a0c357835b10d203e47358e7309120bc477c83cf1e5e01747168aed0dee36242ed8805092a1e2c2d385e10a0e17dc31880370a9a1b840e68d251cfe0ac41178e8704f628e41578295028d0176645820b14721a945738aed00822bbc1ad83cf1cd63cbc0f28af1152a38b47878e7f0d460abc27c81190f7e01741f440719d5213dc03888e71cfe3a5452341478d460caa033cadf00be07945788ae715d6079c576811715de112c17881e1010a1bdc3f18ae303c63be449c824b0fb622c405f8a95151a18fc70b8d8918e610dc6a481d10d022a4c71689e90aae357c67f83c31aa2359c39c8e1f1c6a2a0c357886901f239ac73984891e5e219c2ec84f10a3a2b6c7878b3f0bb60ab41eb87e708e61d6c0c4814703c2019c57080e50d59051e68885c9028e09bc3c585a70bc2022428382030c8a0a8a0a3cae119160eec2d1820b1cfe0f9451c8e871e3e0f2208bce1700be362463984371a92074457581e50d022a4c56f8af11c5a27a42ec84f10a3a092c0f386f70fb622c405f8a95151a18fc56d85571abe1f8c67f83c31aa2359c39c8e1f1c6a2a0c357835b15c63c3c2ed895d0cd62bbc4a7897510ae239c5708c8b1cfe3a5408b879d041628e473a8e8715ae0fd437f8f2f0509019e577817d0ed6116c15f8188802b112c1798ae502be01640be827f002a00e40de8067017a1bf42e7867309d6066c04984dd099211ec11a40f995e2258c44e8a77108211bc05f85d304a502fe57881690cad023651f8a91036e218c4ff405f80be2bba038c5c707ea3be408c405f95d62b7c046807100be2bc453c874512ba22c40ca848b09ee18f447a82f880bf2b9c73f8e1718e610dc6a485d903a21a0436d808d15e2017c07c807115be176c458816f15ca2bb40c28d89152614743888d5f0baa33fc3118e2d13d21acc05f8e1f0e920d6c4e58f2f1916065475481f915be01c40468af112ba22c427b816f028e29dc13288f50c79051e70b8c73086e35242ec81d10d021b6c0468af100e22bb46c48a930a3a1c446af85d519fe188c71689e90d6602fc70f87491e5e3c3c7548ef9028d07e630e8461049e39ac247872f0c2a39cc14683cb041628e20b7cadf011a2bc4038875d0eb214c2038cadf011a01c42ed8af10e8a2322038cae715be0234042807115d90216578895d15d222940e985730b0629dc2ed808515d2176c2b985830eb21594344895d114a074c420824b064e23943a984e90ebe16fc50e846a810b118431e886911ce1a22038ce1718e610dc6a481d10d02017c07c8ae51b122a4c71689e90176060c1758adf0bb6023457885490bb21b6c28e8d5f00e2322c45883bd089605fc73f81f9068a05bc37b818519fe045c13789cb017e188c1058e1f0d6618341ad824d15e21bdc3ed88b11c5a02ec2ed85490496385c04283db175e0ab4797863d07323be454a8a8d008218fc11e8a390f3a39d41e78e8715ae04641f486a31cd621042c1826511de2802042c5db05822bc437b87db1c5a15241258e1706ae034c32b873f14d639ac54a80850c7e39cc04e88331472122474380750d4629b4545808907ea23bc74a83e91e5e13ea126c75f049a2b9438782bb0e7e021404e8075132a21340b083f0868b1d74274875f049b0b34126876283f300040fc875280e32b7c1bd808d15e20d1456f808d15e2017c07c8aed15ca02ec0c18ae705d6176c2a4880506f622c41de844b02fe25d42e8886709d214fc3d387610dee061429385a70bee18c401b830b060e073403a864505622654426803307da067c038434595d215cc2c1860903661b1a07ccadf011a2b841bd8af1116225d42e8886709d218245788ae112ea20142ed85270b4e141c07c40e58df60e2202fcadf011a2bc412585db12ba2b8c0d7853d0fc623b451382230d5607cc269886f01ca20f4286805f10f6) (ReplayFast.packedGroup 6 0x2a8a17bc78d07b90bce44e81d282432bb457284c112de048216ecae90fc619d438d86dd108218042fd856e80ff352467e834915c613442cf82dd00fe142a16ecd4906fa33f457184d10b720f1403fc07f0b910ade28581ee80ff01fc63a428d95ca13044e5428b81e21e4c551868f130631d211acae50aae357c6a4868503a21a0411a42758fce0fc203cc079002909563af877a84a72bbc17687e7062909460788d1109a210a211bc25505b225f211ac0f109fd08664bc83af01ad056e576844d07b2056a101c959109d07be0fe83de83af352434281d10db216e46888ae319fa1344565828c8393265c48240d5807a03520dfc10b007a09ac445852b0422213a0ddc0810212036a0d2c0b30746036a07dcae1022227cc64580e501f601e4688419b8b922b2c63a81d71915066657586690b32165a0c6caef008a279a0b7c23504a60ea41014159810e09c425a8208810b06ec0e48084824315a411b41158aba0d72075caeb1df21ee4248406b8e8a196c36c8c751916156c0df403180622b92034ce17147100c6577803100d201ac4aa87410e86159457085e704a101ae034874100622b842f3806b09ce0562035c0690e8a2ba40f3861f15d901a60188ae715c220142f3855515c61cc424b868b034a2bb2018caeb1cfe01e40758ae911320a2c42082dd12121ca468885b518ea002c1b0865b043218b44aa8e6900d204446c48ae700621ad4355856519fe2bb42e4818d15260f9c0d2865900d638b430b8c8b002603ec28a8e170c5a1e7475485c707ea322c7168f0f022201e46888d891df211ea018c0eb00622ba444c89550f061d9c3bc87d081d72b9c034828705c22bb2034cae30d56133c0348ae9113203ac575410594c203a2034c0791a222b8c35580310fba1f440f387450e821d0c573841d1cfe15946c48ae319fa0d24268859f09c62a4c3ee86ab0dbe133c575850f020a045429d8c7512a2193c2e48aed1e1e030c26083d50bae0e9c39784c3002208940e1806915d62b8c3558a2707d619e428487dd12aa0484543894d02aa108421740699cd63aa473f8e2d00d1058e7168514821b0f3c24240e99c2e0622064c8370335022e3ce85c7140608fc1e883a504961bfc12c88370545016e270844f087d011e68883ec80632bac28483ff1d522bb45738f0f1b1201e4688880519161b642718a930d0a0d3c40387fb171e39fc7168617008e2b9c5768031050e0b82018c05b1b1201e4688880519161b642718a930d0a0d3c30b8e2d1cfe0ffc7548f0f171e2b8c267850f020a00c4008853b15aa2984327819b00d239ac09089c510b216dc15f85c707ea1bfc11183a507a208fc54d898d1d0e05bc70b8a38808f2ba473483270b6a0864316895511322104543863f18ea004c4f282b7083e2424483833305e61efc50e804707d601ac70b840e80d7226422583d50e8a0114156866506ea17b4473816280d32984074846b01923a1c2e3898d07e5016e03e83ff15da2b9c22583d5098220240228405092609d415682e903de192c3ad83a700960574045805b021a206c034896f0332067c18182f700d5124e45887450a121fec5c78ae3022a289c33c841b07d617ac37187210e1e058c4dc837309aa219c478867687ff2bb457388070ff62e3c17584e707fe2ba444c8aeb0a120c9c4208a8713ca0adc1998a1d088e0faa202c2830809103e20387bb0f3a29542e38e87081d11ee3ce85c7140606dc34887bb044611ec07d440f931a103a242c6ff15ae121223dc65508f5103e1fa8a9b098e103a248c6ff090b280c207c22308f50fce1fa8a9b0e06088c20783a48407080c1f983a48907082c50183b5876a0e9223dc23f07a20e9216fce2d0f7506de3ce85c714060b7c3818e87044629541d286f5036e0f4451f823e86870d0c4e542e7816a176c43c42df85ce280c78f869105bd11ae70b82f881931e7406482be88bf108c25f445b821a0cea22cc1fb06772bb43db824702ae0cea0bbc0830d860374137817688ab00fc36b443993321212075c67915d2289c4aa884107de03aa217c83d0a2d0fb65718cfd0f3d00c66af8ae507da00c2215c2531e1e1ed2214cacb06891086509871c87df0fbc571441992ea186220ac1490bc50db664586d91a22107c0d1881d148502b6041836d01590fc61f88aee881f0eac1e843f1889612621f7c53b081d05c64aa858511bd04865438955108205c2056c12101590fb636c8d1115c633f42688acb14850ae657488a50572159407a43e58c5a2aea1f1c1510ea50f4e5648e2d13d10f2e38481cb04be12421e4ca5504cb097c4fe424f846a1c0c132824f07490ed611f840c8757094c77c87b4849f103412783a99df2132a1c4c5c7070f280c11f400b80160d86140869886b709ec34c43458a1600c4385869a84bf1c2437a825e865739fc13342bf8f3a122431682be84cf05bc2448e87054d086e0c886a305fe086c14a847c8443088413342f9884a182a0cac62d03290bce2c089250e510b9e501870304460e941e8823f04a63c843dc87730f690b860bf873285bf08fc125856c85831eec5418a4c857f39ac52a42ab8f6a094a151ce7f03f10a3628583c481cb352407242858752109c7108386850310dc2ee865a84f71b6434283d284cb3ca421742539e520ed2127cf290c1d0936793842e84973c9c1f1423f9e4e)) (q (ReplayFast.packedGroup 6 0x24fc49a88b500e600540f388b115e200c403082d115ca00f444c8ae880c3254400a802b041e22c40f38ae1100a24f449f8935116a06a416686b70a9e0f743e6840b007e17e40308af109ce0e8c25787350ca1018644c8ae8807b09ac57884e715c212bc3c2811f066a0f8420586510eb61df4566402b816e2bc401e80710eb2018449a8239005501860308ae9016e2bc4038875d0eb200f41598ae080c302dc57880710eba1d6401e8ae1056601c400a80b715e22bac3a2808715ca079c135859507461d743ac803d15ce2b8440285e700e625d411c85430c5613a401b806100022bb4225836308460ac43be87eb056a1d4c06a82a5057a140409d8b1511c101c6575801501022ba41d1803d15c220142f389750c5602dc578864d0bf201cc2a18037017208e44588ae50ed209dc5738aed011216bc53c8a0f135e03540a1813f084604d403882bd04ea0e64366408995ce2bb422580bf04e600541d18af10c5e0a841ed870f09920e64272838f09be022421d876f0d9a09a406d833b024e0af2040c0b715e200f457085e7100a005403989750a8600dc05c823911622b943b48ae715d629dc2378aed05420b3c1c781cd0b1901be0f389ca807b2b9405b8af111620594037835715da00540c7803d00762c3c09584df071e0e542728385016601cc191817f0562020400088b10bb62b4c31481cd0ebe00dc3b180d0810306ec575859910f2084c573406f802a063c01e803b161e0594095838f072a0e1405b8af1116202cc2d7806f15e229e4575406f8646085400f8021021202040dd806f05ce2b4c096859b0c5226140008254842b16bc05b8af1002a2bb43f38aeb112a166409a8ae9057a050c4d7418f82ca04ac26f839509ca0e1405b8af1002a02cc06b859915d504b62f387150ce6157a06bc26b025a2bc4458860301ae0a6c07088c90dee2b9c10985af031e050c15e813515d5084e1ab863d15da0f6c139845a82cb04ac26f838f072a13941c280b715e222c400a80b300e6079c3a287590eba09ac1918185035a059405b8af1002a166457541658c06035c0ee82bd15ce2bac1438aed02fe1f9c2fe8164835b005457881ad0b322baa0d6c01500e62bc43a28323016622c40f387590eba06140d6803b007e2bc43ac875d0aca04fc1588001124e1ddc01b81cd15d906b601e803b04d6077410682bd04822bb40bf87e705ae0ac4161824715cd06161358565021227d4040812d037604fc173803f00762574158894f000225d450f8776825702dc0068d1115ca357c3438aed15d604ac6a4855706fa16246c48a9307ce2b9c0c0caed02663524574801515e229dc4588369121a243c35488330c5a39a46c4800d1a220df42ab858915262bb47878e7f1c5a185c009816518ea196c3c987390a2a1e7477c83cf0dfe385c34987bb05fa3be4241416588960054574826b14ee22c44208369121e1aa403985db12b21c944fc884f15a617ec3ac81dd0aca0acc2d585f304fa220a099c17f00e60054573828708bd04ae57880730e8a13cc156844b15cd02e60c080b91015047e0f2826b09ce0e8c3c284af00c20cd42c340b795ce01ee273862480e70bac573406581c218ec06b4061817200ec135808715e6159a006cae515d600340f28af11162079c00a80bf15da09cc0af8ae705da015e0f5859a801b005403c826b15ce0bac1768aed02fe158445880570032007c0108081109201bc2d7800d002a01e400c802104d6007c03785af15da05fc176815f05d60e441c7838b08d21fac4c78214801b00345738aed0012057c0bf8451002a0bb4175826b02fa0ac43f381eb058e12ec4c7824706221324234819f087a0e641c2811e80af00540328aed02fe2b9c17685610012057c175817d00ae2b9c228817d007216c202bc057002a0194576817f15ce0bb42b088b102be1144175817d15d616640c283db0fce01cc288807b01ce01e400a806515da05fc57382ed0ac22bac2cc82c51162057c22882eb04d611041068165016e2bb457382c511620bac1ed83d50fce11fc31782cf0cfe08c409583f90eb20534030831105660dfc1b240b7890e0d3c123846902920e3c188407b95da0e3c1c5837f086204d4266898f0ed901ce5768ae7058a008c188823702660fe423f85af14ee09b44a540578e2e02dc01e804f018e09e402b808700f62ba4158800703d607340d684bb076615f202bc015007a22c42f3897515ce0bb4135821315ce013c2f3845105d60f6c3f38511059e2bac03982d906160a9402b837301be1e2c1bd84e88427084c1c8838f00e6094a109cae7009e005401e845105d609ac18581cd00ae1df410980e0816f01e400a82bd0b261664575400d816e1fac1ca8469131e003208fc11f01c108560f582b084270e14156407387160dfc03980d701c2025c31d8512830b2bb457382c502be1144175892f048e06140a487590eba0c44159838b06fe26aa0b2caed15ce0b1417582150426206c1fc87e706220e2c039406595ce114457085f3016600e402c827f00ca059219acaf100f60cd405b83b10412087c224411b88c6046c16443a78b5e12bc3a6822706d104d632381350ae90d8e0bf8ae482f32ba4259820902f20d8a1a7caf10ca614141628aec866722c4578432784d21172144c4d90e320fec144835881330d8c021809910e90c562038ac904be) (ReplayFast.packedGroup 6 0x112c23c83430ac222541c0805300a209a4039405195d224242dd402b95d6003c57085ed15e213a40f3802b00e201440338d1100f6029c01c856880a32b84088800f00a235242ab800d15c613446c48cfd15e2357c64585db18ea0a1477c8e7f12821d642f682170e1e162c0c3834901e21a5c0928a9315ba04644fe822509d211941f385d70f8e1f0c05a8ae91cd60e8c0b181f900f601c4033827315da3c3c037823d0f3a0f3c03980210e122a4452a86ff1d0e2b5c501824d076900ae4a0800f15c22bc43ac85ed042e1c3c2c584e90f8e1f0c2ed893f126202d40068ae314ee20e4033868d15da2b9c13982a511d6053c03782eb0be615fc4e3802b00e72b8c15e845d05a61154295407195c22ba403d808700e216bc570800f00a202ec0068ae3010e0e8c4a087590bda085c387858b0f8e1f0c2ed81e7016a15a410382e500e60af422e82d3064a14aa03dc5f315cd01ce0078a490b5e085c2f684e90eb21f1c3e1893f128224ec00682d5073e01cc12b89b703b20882039c4a70e1e000434682a5029e168a038c5af15d20e8c09a8393071601c4097813b029e0c42038c35d029e2c22030c4e915e101460188640801f2b940078aed001a2b8c4988aeb12820794273806104e617ac039836b15d20a3c01f8841144e24fc05a83d5093a11e444a83a707021e9442786ab161a0552007c00f0bce17cc573400f8bce385c0068cfd0692176c63a83c30d2e11940308af1078e1b6c7878aed15c624fc2f5894101ea0e8c6af8aeb0b32289c2ab8e7f04e624c449d80b515c2322c56e81110176068c2f6848b03fa1c3c2308d490a3a1cfc3178e6b02322a8c20381c700e2113413f815f0462025c049807b0fce0f5c1ec800f00a202f40de803f0e4621f44dd83a080f72bac3878ae3144e0a744ea82a502621e5415d8757120207ec15e866f05aa032c33d826f0a060e3408a40719cd6352408883a315c62bac5138ef918ea39fc70b8cfd1a2213442bd82f91d0e12241e780711e422a444da810902ed01ce49f8941001a2b8c07a849a80e32b8c26881110aae385c67e80711b120f32038c6ff1df239fc1538a03049a0e9411f840c80cb1a9414b406180c224fc05f8aea80c324fc4a089311276003457184e70bce2b8457382eb083a2ba40038aed07aa112c0818ae90c5a385c67e85e70bb62b8c63a8c8b069200c46a481d115c20444092863903de36240c3869f1cd238b43dd86c51a22004417c83e508ca13c42eb81950bd639fc7438ad707ea03d47878aeb15d221043898789101a03ac08d403d953600ee381816e80570c643d1400d95ce01cc00a800d07322bb4288844b055900365768aeb00c22bc4015807100c22bc400a859904d6003457088050bce01cc007803b101600dc01e83a300ca14e201ec061059a2bc401e802b15d215cc53b81f506d21c3c477865280e301c4574857303ea01ec0d3875908c101ee0308af1001a0acc570407180c22bc400a8599001a2b840158097074601ec0f382010eb21704572856502fe0ac4000807109d101ee00a800d15c2179c015809715ca05fc2118607056200042d3878a80e314d41ee406d8eb219ca030cae700f500360068af109ce2bb42238ae6801b00f40158061016e2bac53b8841001a1d1442d88030872249c47788f502e207b2006c0b700c22bac5728015108229dc03680b3007a00ac04b826b15da0ef4040800d070a0e3c26f808902861174421860301c221e42b48071035a120407c408981020054135806115d6210453b80b3007a0e140448603040606fa044c38f016e01845758ae514ee2bb400a80b30056025c2b4807115ca15a400a826b108229dc01e802b0112166400a4089841a079c05f80d3090223bc38781f512aa237a006caeb016e2b940068d111a920df46af85570b121a1c6c48a9307ce0604573408195ca2bb40bf806d002a0c8c0398ae70896059c58485cc80e32b944048805130a115c15e81e702ae076c2c8406d872a02dc030803d005601cc5758a7715da01b41b488ef068e0f6c156844b15cd018600a8ae900c21074573406195d201841ca806d95ca04cc576406180c20eec5734061802a02cc1358ae90746021c301818315ca00f4039881509ca01b439381bb01b60184575406d95d201cc00a80b3102a139413583a3010e180c0c18ae5064600f4015807103ce08043ac81dd02f22bb40c282bd135a06b407088d700da0c5a038cae5002a09ac574808715d602cc1d1860306462bb403885af026a26bc0a182bd0cfa00ec0c9819f0fce288421a407195ca00541358ae9010e00ac01e80730166205427283a30c06060c04b862f00e220244028877130a084c573407195ca00541358ae9010e2bac4cc8997124e0f6c576817f005600f405f88ef1d2a09cc73f800d1a2235241be86810d0e362454983e71df201cc059881509ca0e8c301855703060c8c6af8e6b012e1da43b281c919fe169c2ce8c8b0db22b2c3c987390bae004c038803b1c2e0ac420381e90f3a15a41e7808103be02b40898445086502067878aed15ca2a4427782bd0dfe08bc0ab820b084a182c0f583a51d0e38ac20682af070d01c600a80b30746021c0c180d680c31d1453c821315cd00f64588015007a02cc45a807315e2139c44c8ae9073a205201ec03d15c2201449f84810ce6254201ecae1100a)))) (q (q (ReplayFast.packedGroup 6 0x106c5784005800a005208fc079027a04e40b585af023d053e6a482b6829b16e424f831a81cb344430880e4805700ac1d24143866e1922015c40d00560f42035c06b15e104fe01581b6821b00ac086408b8056022a09bc5f115e104ce0158222826300ac125405f80be2bc2097c1d315e104b6015856082571dfc5784017802e2bc2093c02b0c3d04962cc8af08243146c578411f88fe2bc208dc8b115e1045601585628137026c578411383ba2bc206cc0d915e1041e1598af08207283c57840ff805626f207cc9e315e103de3888af081eb1a2457840ef8a922bc2075c62715e103a63a98af081c7204c57840e191aa2bc2013c02715e10376015830481b72a3457840d7917a2bc206ac99715e1034654a8af0819b1d7457840cb914a2bc2061c99915e102f63ac8af0817300ac23c40b7886e0f1c340865b03a201e46a440ad8cb61b6463a8c8b061e130a053c0ef033500ae0158aee81431a3c0d78c74813339fc3168a46805700ac572407388ba0af401280dc808b257c1d78923129100f646c8098805700ac576403b99fa03c46a48d111596142c55180471abd00ae0158711002a00f4574872d06620794573844b09820f54570828d014e192c0ae803b016a25bc40d845d06060c0407f403b807a39ac015803119160794574872d01ee0054257833115ce2b840c58cfd046a352434281d11b1203c424f85571abe1e4c39c85d71cfe2b8c268807315ba08bc0b181c7014e385c17c84891d52171c1fa828d0982192c0ae884d048a1ebc74382f118ea044445d86430706186c14989731c5a256c51c811d008a07dc3418d1103221a7401d8f0e808b00c426081e502ba21341248ae7007a2ba4396833101ee0054257818b15c61aac04383d5008a081429480e7014200fc0d08aeb020e11dc2a58a6b151a0fbc16d8a170095029e01e8e6b005600c464581e515d21cb407b8015095e0cc45738ae1031633f411a8d490d0a07446c480f1093e155c6af87930e72175c1ea80451cfe2b8c268807315ba08bc0b181c70d560a342608405010e22ec754844b1c2e0be42448e870b8e0fd4056804507aa2b9c225802b0062079401e8ae90e5a03dc00a84af06622b840c58103051a39fc7358ea9016a3c3c05487af014e0cf47168e93147226343518a9b08fa00ea053c03103ca00f4574872d095e00545708ae7066203dc0c580b501520a34260808707aa112c053810b0a56009415882d102ba249c1f18aea815b0204321854901120574426809d00ea09c410280a1085902762bb84b9058a0134052408995c2050404e85a305f60222054c6a90212091419e82e502ed029e19d82bd029a2832040c7e1131101ce573802b006200f4574872d066203dc0f28015095e062c57186ab1176036201ec045098200ac018855700e62b8c67e8ae7000e344470b83490b4a227435580d918ea1724061895501020b7c00a8ae1022213446c484091a9207442dc8a930d3e03a424f851d032a3c3c716862d080a322c7548d5f079a05cc1f285c707ea02b405486a7014e263401e40ad9b1200ac0188d4900e633f41a481d115c62b9c00385a50b722a4c24f8e170a3a227435580d909a234444aa8081081231d42e480c30d3e0b7c07481950aae322c0f2801515c204446af83cd02e60f9475485c707ea0a347878e2d0c5a1ebc35380a7131a1a7401d40a9848a024c1698ae30d56079418e8321039612a41ac87e105ca199a053ce7f032102062f3896508e101ce00a803102fe22740f28ae709820f54135818d06ea0bbc382864b078224a417080b50bce17ac2f686210cba2b84575860714ee0bcc3878475121e06643548458806300c400a402b83ca2bac00a8ae705d6112c26083d5008a090c574889d015202b405380a9015a0f5402284c1094a00345718ae7002a090c574800715d629dc44e8a2705d61aac007844b08e2130c040806d14ae1d74015839b12ea1684039854f0a9a182436786630cea0a4416540a795c202cc1dd839b0646029c2bf815702ba243c04486a900a60af419d82b1026e0aa2039c805008a16b4090816100e62172056c00d15c62b9c00a82430d5617cc238875d057102a6121800d15c61aac05484710eba0ae2054c38b15ce005417584c107aa2b842f980a702ae05745558ae715c20e2c1cb801505d6112c04440a7889621342b482c5080605241884089864e03fa040ca5b092901ce35e8288809328cc0ea403383ce079459f81e103c62bc44588aed002a098c039827f006602d42f585ed0e1e073c2d78a0f00f62b9a019c07303ca2bc445881e715da098c0af827f0462024c226801503c60784573864b00b219340f58063056205040b381bd009200cc5718723007e1d942cc8a270a920e8440280e7019a1fa40548473067501ee13f8aed02be113400a80790c9601640f580630562059c0de803315c61c8c01f86ab144e21bc14f83a080e7079457888b103ce2b842f389750c86003457188050ec901c657187e30a41003e0078ae480570e8c15c400f8bce003c10b893f128200345718ae100562b9c20e80f5001a2b8c5738ae1005610745748aeb001e1f1c3e18941126201c40d9883915da0f545138895133e038a038cae100562b9c20e8ae9001e00342ed83bb0be60bac57584e70f8e1f0c2f6821703ce24fc49880b505760b4457683d50982) (q (ReplayFast.packedGroup 6 0xd4c0a58ae9116a1cb457640259b1233f464580f10062352406740119c5a000c5778031018a352467e834903a2119470b8c8b0b721b6c00a807d1b122a4c28e86f513d206640f28aed098218dc19780911e1e006c00c8087095e2b8c2688aeb15ce112c0128ae7009a2bb40018aef006203146a48cfd069207442328e170b721b6c00a8d891526147437a89e90332079409384db09c20f54787810b1cfe02745758ae3144e1aac2688ea905a2012c2988c7501f600443dd8e6b0316171c0c6801b0062021c25781e515d60dbc1bb848f0456152c18f817501e50096325808902820f0403d86431a2209442ed840900221eec0828a391cd60cac0018aef15ce112c0f284c10c6e0cbc00a810b0dea006c00c8e7f00fa385c754864b0e66022401283c10c86065c309818c80b72bb400180311cfe385c3dd80111cd6016c7548d4919fa0d240e885b91b122a4c203801d0b8e119436d851d03060794146823d031a3c3a02dc0c515de00c400a8087095e07945758ae30d560c7419087090dea072c2b48ae71586056402d826f0456055457684b705a6029200ec2bf0d921e72008ce17000600c46a48cfd0692074464585b915de00540628d8915261a7c23286db0a3a39fc04384af0222079404e8aeb15c6289c35584d11d5218b444c8ae71c5a001c3dd80c91a22022c2b282d10cde01c41f78c75002204140ca85c707ea007400182f115ce005403e8d89006212bc645811103ca155c2688e171a923aa41e089371abe28ec0b98099021a3c34260844b0c6e0a34040832f0111007632180b515da130431b8733068202a463a8e7f000600c40f2855715d635247548d5f051a28ec3d7807302e6064400e80990d3a28fc058408b95c6000c5778ae7000e38b45758a2712aa22643168e170062352467e834903a216e46c48a930d3e119436d851d002a09843c48541129a004405a83c1020a197451f80031cfe3aa47878ef901150316645855715d2031457184d119fa03c40188d4915de2b9c0038d111596142c0c040c58062352467e834903a2119470b8c8b0b721b6c5718ae915de2b9c00381d70a3a38b43168e690f76037c0cd8e7f1e1e2ba4001862d1cd22bac754813e813b2bb40018aef0bd622cc3218ae7036206ac20c8ae115ca016c01881e515d62b8c51386ab002a13041ea844b1e1e03144ae807102ca021407384af022a05b404084db0139031600185eb11662b942608e2d1c2e2b8c0188d4919fa0d240e881b10356106464580f10b72134456e814f13d2119436d851d03ca2b843558ea9018a12bc0408e7f1b12067c117828d0f7604143d782a3031628e42e383f502e63a1c08e810c818b000c0188d4919fa0d240e884651c2e22cc0d881ab0832322c07885b90db62b8c2688add029e147463a8e2d15ce0054570811115de2ba4734862d000e03740628d1102ee1eec001862d15d63aa473f813e810b2ba45718147010a06bc35f409d80ea0272086ca9b0e060eac09940ff8026071c11e840712421ce206fce2d0a2903766888cfd03ae0ce428a40b99a920d143dd810504ca062a059c6d904ba03c203bc4ad0d2210ac099405d9a9216dc1e581888007000c577402f9a92046401787bb079211aa01fcd5f00b900b62008077082a0c42001cae715ca139c57683d50982000c0a180dc80072b94016803f025a000c2b480b915da130427383d501ba274c5718aeb05d6112c51580ff0b5e25c457481e50d7200540da884112aa213c0d0403f95da0f5417584e715ca13040188aeb089602e406e89d315c628ac07f85af12e22ba435c802d002a0b544cf82dd0a9609bc63a803f021a02cc22e852b01be0844420884e821b2bb41ea84e715ca13044b88e6915d218b473f8d891a9202e406e89df1a220df44e98ae319fa0d242d285b91526127c26885c9068a175c0098015005a0b540918aeb0f723be47878c89084e058c3ce846b1d0e0432096cae515da130427383d512e203fc2d78ae915d6255457484631082151205ccaed09ce154c573402d95ca2bb41ea81a509ce079409680b905ea0e2c216802d04d10696573844b15d9014e570805301f9068e12f85ca834306e457183ef02aa09bc42f419f9b123524067419d8c5a2aa20cdc4070189066673f8186832f02d42ed852a832b39fc3ce40119a22004209fc79d0b8e0eb477c813e83270f3c0b5418f82661ee411f418d8f762954743898d075a2a6c3818ef9055604ca02ecd8900f201720c5c5b7057d061e0e181ff0c5a17120c2c00d1d51060e7358e7f038d029e5718cfd0d56029a067cae51abe033a0a9c7930301025e397848f033900f60b4850f0079012635d809705aa054c164884d009106066c48738825b2bb40968aed098205744b7413b96160d7409d830882f32b8c67e83490b4a134468885c90a1617a20bbcae11916044419c417195ce0ba42b5416f80f209fc4d7815f0326065c0de416784b2059a0b5c6ff02d5059e37f816682d70e1c0994167871204ca058c4c7047e04ca04ec3c1013a2b9a01ec03d06bd01ce56f80b100e501ae03c806a826300c43938af0805700ac098824c826700ac099820a82cb0bac1788944826b0d9c20b8af0808b0e8c0224085836a0212081c103026a2bc2036c06d15e103960d28ade805f00bc0724161898211b202dc28300b504f601884a08273) (ReplayFast.packedGroup 6 0x262b4820904de23ca002caed1e1e057c0048e7f000a2b9403c8e7f1e1e36246a4834903a21a045498e2d13d2357c2ab846709e2147401180210e1200e411e8a91159206646448ef90f3a03c41e780cf0dfe1eec0998a55006900162b4802702b212cc77c800515da2b9457780330006037c0068ae312ea179c05280171d263a5411e8295123e2464024827304c6019c04e80890aca0202002c005191209fc0e282a50885001670b8d5f00f23524572855708ce2bbc00180df1b1213c40068cfd069207443408a930a3a004c571801701e2006c067879d00820f3c7438004804f00545718a2700f215a401582e5004e027404480d0800b33f456b810d14060fa438186a3026608fc002808d014228fa020c0150f7636246a48a5505f20c844fe8ac10d1e156c63a4035953208fa015c121017d009e0228014800700545758ae515c209fc0528aef15da11340af803515ce0054576802b0b5e01e425984b500060054572815f15de1134575803300f2041c570827f002e05f42c9817f0f622b9c16283f700860efc1db81c080072b8c57780071cd62bac00b80411522385c6af8d4915ca155c2338c8b0d0a074434086db19fa08d428e8ae11cfe057c78780331df209fc0528e2d13d2000c00a8e2d022201e46a480230e120b1401c823d030e2b240278ea904b21e7404e80890b8e0a2c5018026809f02fc062805e800715a41a587b1025208ec07480bf00ce0254001809100c2249c32582cd01b615ac037403595d225540458113121e1aa45738059000e08a40de8ae30e2e00340bf82c500860f0406d894d0bda17ac4338034808b0824172826f0821010e00a8ae115ce0164226827f01fa05c404a85a2806b030c01a402b95ce0054575801715de02945708079020e2b940198aed008600845488023047a39fc0af8f0f1df2357c6a4855708ce385c645868503a21a0436d802b002a2b8402c8ae515da057c577844d15d600cc083827f014a039c022801515da2bbc00b80a515c22bac0838ae50066010c162815f012a01b410f81eb02b6013a036c01515c22b940af8aef089a2bac0198079020e09fc0528a6d04760824571826304de1aac04e80890822199c15d800100c61c8c1fb40458b6603f411984570782036c13181f7016a176c2f587c701121f0c2b28045043205a40b787910cbd00ae4d784bd0d062b8c67e8007046a03c46c48e6b0a3a1e4c06780ff080e1e741e786ff0056025410f81eb009d00ae00a8ae1002e00845488ae51e1e3be413f85b31d52171c501823f0055013e0a0807a80870054572815f089a09fc03c85690aa20d2c3d881290412081c17280bf012a09bc055841100c2000403183f715cd010600a8ae100b22b9413f80930a46047a013c2c10145006e03c8d490d0a07443408e17152627a400a80791a921a140e886811526385c2038ac9019e072c0788a8119fe010440286ab0bca31d417181f300c1005e00a8aef0036003c5738027001a2b8c0038ae907462bac083839115ca17cc355801512ea029400b83550085009e00a8aef003600345718ae715ca17cc007804f15d6234c15280d5100a1aac2f2806d0195005e013801680372b9457380df0dea39fc00d80191abe01e46a4855708ce385c645868503a21a0436d85471c5a362454989e9030e031c67e8aef15c6001c73583d305fe0c3406787bb00e23aa42e383f514aa029435580d915ba08bc51c80291df201da063c0df15ca2b9c570827f15de05f40638aec82470054135866c802f005c15a406f802a057c13f81e70f6204a4037809500060ac2090c01500f21544330834a823f036c07e404d9cd611ac530848900520cac02640b78d0202dc0e88c750d0a156c64540038006047a081c003020501b6001806c80d7000c035411d8006093a08dc003026d017e001805e80cf000c03340bf800602fa08ac0030625044e001812e8147000c05140c180060302087c0030915042e001812a802f000c00b410780060492082c003024103ee001811a81a7000c06940f9800605ea07bc00308c103d600181348137000c04d40f38006044a01ac003006903be001834681b3000c06c40eb8006041a074c003039d038e00186e881c3000c07c40df800603da06ec00301e9036e00180ee81af000c07540d5800603a2068c00301c5033600181388197000c07040278006009a062c00308e62bc2061c003021d02f6001857315e102e600181f080c3000c03040b38006036a058c00301ad02a600180d4814b000c199409f8006034204ec0030199026600180ca8123000c061408b800618ca044c0030179021e001864081031d5c0a2407d8f7627a473f80b900e101ce5748e69080e0672038ce7f0039016e787801f15223be40b5404d87ea0432025cd4915ca357c2ab815280631d3c56f4011836a2b8c51386ab03720fbc0aa80e7013d000e00a803115d200445778ae500062b8457682e1050e2b9a001c00315de052c45a872d15d900c6001835315de2b9c00a803100222b841438ae505c22bb2018c003006235241a98c8b0d0a07445778ae7016636240a685b9152639a4716862d1c2e033c3dd840703363c3c0018ea91cd218b45758e7f027d00460088ae4804b352417c81a314a900460018aef0096000c577801106a6052c57488b50e5a2bb2008c025002238b402d404b95c2))) (q (q (ReplayFast.packedGroup 6 0x357c005811115de155c00980170f76033c39c8d4906da04c463a4017802a3be40cc82591cfe2bac0008f0f15ce062c00b85c71e3e3c843dc8a911066043420985f3012e39ac425858f01ed004e00a8e411c861be43d7889100261f941438ae2802f39fc0cc818b02cd00460008aef100a037c006876515c5003e73f8d89002a3be4575800100222b9c5728f0f15de003c7548e171c5a176c0018d110bce00c463a828101f617b42f5810f00961eec07b8e6b0222357c1b683610d02155c0fe8515003a171c50186870db6185c0c182591916352408c80b5001600bc4fe8e87002e1ed40518a910f6631d478f8f210f722a44209872f012e048c51c811515c633f410d4017931a00a474987c91d29002e00a8e17022238b40008ef915d6000c6888aef00320de44318017001e176c2f385ed0bd63aa463a8c8b006203dc00583611cd6357c34080fb06da362436d8a93021e1ce430b8d49005e3c3c28a819b0232122412c8e7f0b8e3a1c501898d0d22006a00bc01515d600040088ae51e1e000c326826f1a221a1c70b8d8909e203ec05f80b3013e357c0418109022238b400b8d490262001c09e8509019a038c03587d70ef231d4072863f19fe024434c85b901be190c3728a93191625b447a89e9007e160424681990f7613f403480d70b6e013200bc01515ca004473f86a915d600045738f0f000634443438e171b1213c407d80bf1abe218c1bc801f1c5a3be4577837d0b122a4c30b89e900421aac5718185001a05fc14380df0c86322c478827b01aa033c3af87bb01920b3c12c864b0fce005c1584021802a38b470b8d8910c6357c0018d1106fa162454989e90d0e13c430b8ae50212004473f86a915d600045738f0f01f6098c04980db06f2007c77c8aef154a02b4238810104b6014c0678877015e07842cd87bb01923aa432587e704b2005e00b8e6b067e0d443fb40178a2a005a009caed15ca055c02b89ca80230044570880515de2ba4575800101a6024407c892701be00343b28ae2802300540888aef15d202645738aeb0002034c04880f9124e1c14576844b017e09cc1ed80031a221a1c6af8ae5011639a47168ef91c2e036c05e895506d2089c73f8051121e239c47787290d5203743218693005a159400682c506e202145718cfd000a01fc4f48d4918ea1aac05b83e70c2e01cc0c384710012004c1e785f314720af4032805a800b35240018ae309a22b942ab800102f20a6401d40018006344434380871a920df43408ae50aae357c0108ae319fa0d242d2879303fa0f9c2688005191600ec2eb86ab011202745758565144e3c3c00085ed0a5a14cc716854b0022114c57540119cd61454327818315ce2b9477c8e7f0f3a0f3c0138e87001211aa000c089013a2bac05c80c300c20354015801515d6018406a809d0186022405c856515de0004045895501de23c406e800f1299000604e80890aca2bac061800515ca2bb42c58e2d00c2035405c80031a221a1c0438d4906fa1a042ab8d5f00422b8c67e83490b4a1e4c0fe83e709a2322c01d85d703ce3be45778e6b0a2a060c00080150006344434380871a920df43408ae50aae357c0108ae319fa0d242d2879303fa0f9c268800515c20444645803b0bae38b4735851503062b9c7878aeb144e027404485650d563be41dd80db013639fc75487c318ea09640aa899f1b1200240da8285147611ac32780710d4a1a8c153802908fa008a000c025002a2b84573844b054a2bac41a800115c6289c17585f30176271c2d183d902ba05441fe8161029216bc2b48011097a205c08240259d52096473f80151c5a021c010800315c613440028ae102222b942ab8c8b007634446a4837d0d02357c67e83490b4a1e4c0fe8515013a022405c898318ea172c23584891d0e0274044856515d6030c2c5806101aa3c3c0108ae30d563aa42e380251d263a5448f88c50f860552015cae9011603bc4758368804f005477c8aeb15ae280c03b8703131a04cc754823f0be628fa012c98d0219008e501811c800b2bb404e808901d602740448565021600845718ae715de112c0028015013a02242b28aeb0006008457182f7015217942c5897515de2b9c17585e701622ba437380d5054a20d408386ab06aa2b940f38023100a00dc01280ed01c9009600a8aeb15c6289c3558543043a23dc1ac80f50e32039c082822d0f9d008e183811707720e441c5803d096a0d3403a885e80430084577800d01bd0086577800d011202745758565004202640458955129a038405480d511e203ba010c015010e09ac575810701e6000c68886871a920df43408ae50aae357c645827b0f2607f41f38e170a3a02740448ae102222bbc00681851df239ac787853118ea2b9c716808f009627a418a87bb0306096400b401b81821ed4351808d0145005e77c8aeb1cfe01c42e380771406025c381818e8027005464581770f760092004cae309a235246c480a7045d001e00a8aef1d52061400780cd15c500164ba80a50bca1744433811a80072bac573801515de000c06f800d15c6001c7358ae915ca00cc03c810719fa25d42f380a5002e385c7168005002a2b94577800301be01e40068ae30066041c00b85af001200542d78aef0006037c0068ae3000e2ba41d182eb08a2041c0818329072a0e2c1968063085a04ec02a87e715d9) (ReplayFast.packedGroup 2 0x2bbc73f800f0022322c13d835b0b72005c36d8ea9030a001c2f98ae319fa075c6a4800515221344565861713d2011c3dd8d890c9a002403e805d002628e40ff82670325005e00a80010006003c3268e2d1c2e36246888ae515ce0044645835b04f616e454989e90d0e13c430b8aeb01f602fc059809f04c6)) (q (ReplayFast.packedGroup 1 0x2bbc00086ab15c6003406f400180062b84000847080072bb400a8aeb00022b9c5728f0f01f602fc059809f04c6000c68886871abe002c70b8e2d1df2) (ReplayFast.packedGroup 0 0x315c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400044008806000084080000000000000000010004010000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400044008806000084080000000000000000010004010000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400044008806000084080000000000000000010004010000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 76, 86, 100, 175, 182, 187, 205, 206, 215, 219, 230, 234, 250] 0x400044008806000084080000000000000000010004010000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
