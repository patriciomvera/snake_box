import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19a32462845)) (.fork (leaf 0xd219c31827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f21e434859) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622bc5588f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1e234464851)) (.fork (leaf 0xfe1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18a29444885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1b63346584b)) (.fork (leaf 0xde1ac3184b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c230450899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23a43c869)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c236464899)) (.fork (leaf 0x1ea1f43a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc3)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc58871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1131c7)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xa213424845)) (.fork (leaf 0x1822c454891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x129822))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1d22a4538a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19226444887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xb7d68236)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x15a29451885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1fe3dc5f8b7)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x9211404805)) (.fork (leaf 0x1622b45588d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc357f2fc)) (leaf 0x1822f450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e4748d9)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c237450861)) (.fork (leaf 0xfe1f43d85b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x15229c14827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc36869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16e2a453827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1d232454889)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc057923a)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1d21c434849) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17626c4581b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10817b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1aa34c2a853)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1e43a855) (leaf 0x12a824))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x42004)) (.fork (leaf 0x1622a452829) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11c888)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1c43786b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x12622c42883) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc788ef)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xf21dc3a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126645274))) (.fork (.fork (leaf 0xda19431825) (leaf 0xc6d8630a)) (leaf 0x400608be1782c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1aa33462885)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc74879)) (.fork (leaf 0x16e25c43817) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc21741081d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1b634c49853)) (.fork (leaf 0x10416f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15229c51827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3105208c11021441004) (leaf 0x134838))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11a884)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba334658c5)) (.fork (leaf 0xd618c2582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x105603262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x19231444885)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f236464899)) (.fork (leaf 0x108175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422805) (leaf 0xf3)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xbe57523a)) (leaf 0x1822fc5e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1d2364688c9)) (.fork (leaf 0xf21c434849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1da394718c5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf21a42c849)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d22a453889) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b2d4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1e23a454869)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1a2334648c5)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x9a11406805)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a25449885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc4581300)) (leaf 0x20230458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1ae32463847)) (.fork (leaf 0x1d21e434867) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b22844c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16e29c51827) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18e25c47887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb6d662ca)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1822f4588ad)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x109145) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762ac5182b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c4b893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11e88c)) (leaf 0x2023045f841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1181fb)) (.fork (leaf 0x1be2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d43685d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ca38c32863)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1e43a835) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x5b036)) (.fork (leaf 0x1d22c454829) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbbd702de)) (leaf 0x1fe3045f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14621441803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0559232)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b859) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15e23c1780f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x400608be1782e0580a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca32462885)) (.fork (leaf 0xde19c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2644b817) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x116a2b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1fc3886f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb355f2bc)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1d63346584b)) (.fork (leaf 0xf61ac3184b) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13225444885)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23846c859)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6604c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b474871)) (.fork (leaf 0x19a23445885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11d80a)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1d2324638c5)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc216428849)) (leaf 0x1e230458891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444885) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb85692d0)) (leaf 0x1fa3045e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1c43682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3745e87d)) (.fork (leaf 0x16a29451885) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23c474869)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x1fa3ec5e8bb)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3a05406805)) (.fork (leaf 0x1622b45582d) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225449885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc3d802fe)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x20238450861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da2b43682d)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc34851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x18e23c43883) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb5d642c6)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023f46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1622b4548a5)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x103145) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62b45582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a625449883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc157b2f4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fa1f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1b634c2d853)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21d432835) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4e01c)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13623c4688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xbb56f238)) (leaf 0x1822fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2a452885) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1161e9)) (.fork (leaf 0x11621441803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x119802)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f21e43b875) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12223c0880f)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc7d8830e)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x19a31442845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xccd92242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d474879)) (.fork (leaf 0x114197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c50861)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1c228430821)) (.fork (leaf 0x17e2bc5388f) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ba354698c5)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1c43686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62ac538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x19a31446885)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1e43b857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7f07e)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422444788d) (leaf 0x11e635468))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xbf57723a)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1d21e438869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718a5)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc21742884d)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x2023e4788c1)) (.fork (leaf 0x1622a452889) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1922a44c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xba56d2d8)) (leaf 0x1822fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a2a452825) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f23a464869)) (.fork (leaf 0x12621c42883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3b46e8cd)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x106a0b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd212414809)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc5d84306)) (leaf 0x400608bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x19231c43847)) (.fork (leaf 0xf21c434865) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x820fc1e83b)) (.fork (leaf 0x1822c456891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1b235c69897)) (.fork (leaf 0x1e21c436851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10113f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13222443885) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11b886)) (leaf 0x1fa2f45d83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x15229451885) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23a472869)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc257d23c)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 5 2 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844f899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1de39c718c7)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1d638c35863)) (leaf 0x16e2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x60040)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23bc74871)) (.fork (leaf 0x15626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b452885) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f63bc758e3)) (.fork (leaf 0x113183) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb155b2b4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f21e43a869) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3a06c0a813)) (.fork (leaf 0x1da2b45282d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1161f7)) (.fork (leaf 0x16e2644b887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc958b240)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1aa32462885)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e2644b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1c43782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3105209411822042804) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d63346588b)) (.fork (leaf 0xde1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1822844c821) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fe3bc3f86f)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23846c899)) (.fork (leaf 0xea1942a835) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422805) (leaf 0x64048)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a23445885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbdd742e6)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1151c7)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d2394718c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231c24847)) (leaf 0x1e2304588a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1be35c69897)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15226444885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb8569236)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1c43684d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x15a29451825) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1822fc5e8bb)) (leaf 0x1ee2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11221404805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc3d8023c)) (leaf 0x2023045e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x19e32463847)) (.fork (leaf 0xe21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644b895) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c234450861)) (.fork (leaf 0xfe1f43d83b) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc36851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ce2a453827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xb55632c4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23c4748e5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1c236450899)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x102145) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc0d7a2f2)) (leaf 0x1822fc58841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21a424829) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ae34c2b853)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1e43a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x4c018)) (.fork (leaf 0x1d22a452829) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xbad6e238)) (leaf 0x1fe3045f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2a452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1101e9)) (.fork (leaf 0x14622c42883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc7c8f7)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3846e85d)) (.fork (leaf 0xf21dc3a859) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc758730c)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ca33462885)) (.fork (leaf 0xce18c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23d4748d9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1c237c6c861)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x18228420821)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10616f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb3d60234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004804) (leaf 0x1da344668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x15a29446885)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1e43b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x7c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234458871)) (.fork (leaf 0x19e23c4580f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xbed7623a)) (leaf 0x1822fc5e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [16, 32, 80, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [2, 8, 12, 20, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 4 2 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21c434829) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1da394718a5)) (.fork (leaf 0x10117b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a32c2684b)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x2023f4708c1)) (.fork (leaf 0x1d22a453829) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x15226448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb9d6c2d6)) (leaf 0x1fe3045f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f23a46c8c9)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x105177) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x19216424809) (leaf 0x11e21c07807)) (.fork (leaf 0x17a2b45582d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc4d82302)) (leaf 0x20230450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1ce32463887)) (.fork (leaf 0xd219c24829) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b22844c889) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e21c436869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x18e29c47887) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fa3b45e8ad)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12c828))) (.fork (.fork (leaf 0x10c145) (leaf 0x1201c02803)) (.fork (leaf 0x1762ac4582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc1d7c23c)) (leaf 0x1822f4588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 1 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19e3346584b)) (.fork (leaf 0xf61b435863) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ce38c33863)) (leaf 0x16e2cc51893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5d03a)) (.fork (leaf 0x1d22a444829) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xbc571238)) (leaf 0x1fe3045f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1c234466851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16a2b452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3043085109211421841802) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21d434859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2944682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1141f7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x120890)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19231442845)) (.fork (leaf 0xde19c31827) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x820f41081d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ae34c49853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c658ab)) (.fork (leaf 0x3105209411021441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11a804)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19a32c4584b)) (.fork (leaf 0xf61ac3182b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x15229444885)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c23644c859)) (.fork (leaf 0x102175) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x73)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23a4688b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x11d88a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1d2364648c5)) (.fork (leaf 0xd219424829) (leaf 0xd259d244))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe21a428849)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1622a453829) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13222442809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb8d6a2d2)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023f4608bd)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5a09406805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2644a893) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc458123c)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 5 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a433829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c897) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e2304588af) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c437851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e29c51887) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e25c47887) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb65652c8)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1e23a4588a9)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1e43b867) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x107145) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11e80c)) (leaf 0x1822fc50841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a424829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d239c718c7)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23643c859)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x54028)) (.fork (leaf 0x1622a444829) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15623c4688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xbbd70238)) (leaf 0x1fe3045f8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2384688cd)) (.fork (leaf 0x1de1c43786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2b452885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14624c42883) (leaf 0x10c611420))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x119882)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1fa3746685d)) (.fork (leaf 0xf21dc34859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c49817) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc8589310)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46c879)) (.fork (leaf 0x1422644b895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237468861)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1c628c31823)) (.fork (leaf 0x1de2bc5388f) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a16f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12e23c44887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb45612c0)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1b23244c889)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1e43b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a22844888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xbfd7823a)) (leaf 0x1822fc588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 4 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21a424829) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe21b42884d)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1e43a865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11c808)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1f43682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2a452885) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a454869)) (.fork (leaf 0x14621c42883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023e4788e9)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x10c177) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e22c0780b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225442815) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc6585308)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1e2304588ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x15226444887) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xb7567236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1c43682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1d2394648a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fa3d45e8b5)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xf35df258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5209404805)) (.fork (leaf 0x1622b4558a5) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 2 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1b63346588b)) (.fork (leaf 0xf61bc35863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844c891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf21d434865)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2384688c9)) (.fork (leaf 0x1de1c437867) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x15a29442825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x115183) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6a0cc0a813)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1181f7)) (.fork (leaf 0x13225c43817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xc9d8c240)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66400a433b83320cee19d8be0833306641b6c33f179906660cc836d803e0db61b4836d976e0db65dc836d975e0db65d8836d97420db65c6836d970e0db65718b88802b00541b6c33b06db0dac1b6c02b06db0dbc1b6c34106db31a41b6cc4506db313c1b6cc6706db314c1b6cbe106db2fcc1b6cc0306db304c1b6cc2906db30fc1b6cc2306db30941b6cc1906db30441b6cc0106db2fc41b6cbdf06db2f5c1b6c0c5156900ae015836d86de3052015c02b06db0d04602402b86d600ae0158bf486d70cec1b5c37317c90cee19d836b867e2f3a19dc19906770dc45de4199803e06661b68ba2803f2e6c00fc33b1739005600a801f988a314200ac015003f0dcc00fc02b003f0dbc00fc341003f0cfc00fc36d003f310400fcc43003f30bc00fcc31003f066400fcbcf003f2f9400fcbf5003f301400fcc15003f309c00fcc29003f306c00fcc13003f300c00fcbf3003f2f8400fcbcd003f007c1b5cba306d72edc1b5cbb106d71844559401f9736007e00f8b9c83330dc40ccc36d03332eec0cccbbd03332ec40cccba3033306645ce401586d600561b7801586820056015801586e6005619f801586e200561b6801586d200566158015985a005660c8015982a0056602801597ea00565f1801597ca00565eb8015979e00565dd8015977a00565d78015974a005600a8375970e2e321b9c33f06e70dd45e8433f978a0cfe19f8bc686d70dbc1b5c36b182d0dbe604836f8006302a1b5c34106d70dac603434197f20d061a08bfa86d700ac1b5c36b17ed00ae1bd802b86ea00ae5f3802b97d200ae5eb802b97a200ae5e2802b80562f1a1b5c36b06df0dec5f5436b86de0dae1b58bd486df0dcc1b7c36f17850dce1bc837386e62eb21bcc37f06f30de45cc437f9e3e0dfe78e8b8486f70dac1bdc37517a50dae1b7836b86d62f021b7c37306df0dbc5d5437386f20dce1b98b9686f33c741bccf1b17050dd61b5837586e22efa1b5c36f06d70dac5d4436f86e60dbe1b78b9486e73c6c1b9cf1917010dc61b5837186da2e9a1b5c36f06d70dac5c9436f9e320dbe78b8b7e86db0dac1b6c36917210dae78b836b9e2a2df21b4cf1506d33c4c5bd43679dd20d9e5638ee68017002c6f243658016378a1afc00b1bc10d5e0058dde869f3774005cabf1bb50026004800b967a002a1a6c009069b2cec00540078012001e59c800a800b0014003cb35000d0d2e002834b9666001a1a4c00506932cc4003434780120d1e587800a80070014001cb01000d0006000800395f6000a1a2c001068b2be4001434380020d0e57b8002868300041a0caf500050cfe000833f95de000a19dc00106772bac001433995920ce65608ad8866f2b1c19bcabf15ad0cd6560833595922b52199cabf06672b1c5694331930e002a197c98500150cb64c1800a86572604005432992fe002a193c97d00150c864bd800a863725e4005430b92ee002a184c94500150c1e4a1800a860b25040054303927e002a17fc93b00150bde49c800a85eb24dc00542ed926a002a174c93300150b9e495800a85b3249400542d59246002a169c00b05a7247400442d180160b4648d80088597002c165c91900110ac64718006853f2384003429d91be001a14dc8db000d0a5e46c80068523235c003428d91aa001a126c8d3000d08f64688006847322a4003422b914e001a114c8a5000d086e4508006842b227400342099122001a103c88d000d07ce445800683e31c2400141ef8cae002a0f3c65500150796329800a83c7193c00541e18c9a002a0efc64b00150766324800a83a7191c00541bf8c8a002a0dec5e3000d06ee2f080068373177400341b78bb6001a0dac5d5000d068e2e880068343000c0d0c5cb0001067e2cc8002833b1654001419b8b22000a0ccc58f0005064e22480088323111c0044187888600220bac441001105ce21f800882d310f40044165887600220b1c43900110586205800882bf1024004415d880e00220a2c405001104de2018008826b1004004413387fa0022098c3fb001104be1f98008825b0fbc004412b87da0022094c3e70011049e1f28008824b0024092c3e10015048e004812387be002a090c00902430f74005411f8012047e1ed800a823b002408ec3d90015046e1ba800482330dcc002411786e2001208ac36f0009044e1b4800482230d3c002410f86960012086c349000904261a38004820f0d0c002410586820012081c33f0009040619c800481ff0cdc00240fd866a001207dc333000903e6198800481d30014074c32f000d039e00280e7865a001a072c00501cb0cac00340e3800a038e194800681c30014070c327000d037e185800081bb0c2400040b9860e0002057c3050001024e1818000812306fc000408f837a0002046c1bb0001022e0dc8000811306dc0004087836a0002042c1070011020e082800881030404004407f81fe002203ec0e9000101ee073800080f30394000406181c6000202fc0e10001017606f800080b702440024059811a001202bc08b0009014604480048097021c002403d810a001201cc083000900de03f8000806b01f4000403380f60002018c079000100be0308000805b017c000402b80b60002014c0590001009602b8000804700dc000401f806a000200ec0330001006e0178000802700b4000400f80560002006c0290001) (ReplayFast.packedGroup 6 0x460248011808e004601f8011956600462a38011854e00462a180118c82004611f801180fe00461b08011863a00460ac8011894600461e6801182b6004606f8011830e0046008848b8916121a2a3c0f31569150e15385438c82150e55a85438176150e05b85438166150e24b8543863a150e56785438946150e06f83cc8a7b2b3429ecab90a7b279429ec4fb156510d65668435957210d64f284358ee610d634784358d3a05ba10acacd042b2a4410acab9042b279410ac47d042b1ca410ac507042b1dc410ac527042b05bc10ac435042b10cc10aca1f042b2b0c10ac2150a7b22e419a45158a3e145656685159522145655c851593ca145654585158a2a14f6562853d8a7a150e19c854388fa150e283854382de150e21a85438866150e50f85439586150e4648ab28a7b26bc29ec9b70a7b10ac294c4a90a532cbc25145159522145655c851593ca145629485158ee614563948515867214564d78515936e14562158515895214564d4851588be1452294cab90a532794294c3030a530ce4294c47d0a53141c294c42b02dd149e2fa8ab28a4b068c19a451f959a147e548851f9572147e4f2851f9442147e545851f935a147e185851f936a147e215851f8952147e22f851594de14563d08505956a141607882a6886f2b3421bca91086f2ae421bc9e5086f286421bca1b086f141421bcacd086f2a4421bcab9086f279421bca8b086f2dac21bcac3086f10dc28acab70a2b25bc28ac50b0a0510de5b58437958610de55c843793ca10de21b85158a2a147e28585028a3b23e419a451596d614565618515886e14561748515957214564f285158a16145619c85158a0e05ba285c9ad0a1726d4284c31d0945141e55c85078e52141e34c87728a0b2ae4282c9e50a0b2a44282ca190a0b288c282c4fb1565140e23e8503929e0ce227dcab909f722f427dc8b309f70cd427dc72b09f717d43b844f78d1e0ce2279c33509e723e4278ca23151113be4a784ef92b60ce2276c27109db0a2c1ec44eb88be1282274c58b156113964f784e593ce139655c84e589ca2b32216c42b085b10b4274cab709cf16b435e44e387062ad2270c67909c3197c19c44dd896629ba26dc381079d135e28a84d794662b32269c1af09a305e4268c181066d13160a884c5882e05ba116c0c5045b08b40d844c19576130651684c18c661e2a25ccab5097323cc25cc8f10973034c24fc0751589126e2b38acc89331b7424cc17d09330ce424cc34d066d125e1ad849786aa0cca024cab30093010c024c049092f2ac4244c5eb0c3911fe2b28acc88fb2ae423ec68708fb1ca43b942e185c20bca23bcabd08ef0f6c3f6447581e211d607a846f8fda2af2225caad089703c455e4449943211265b78a1685e70bcc56144479e223c82000c0011c9511160008e48888700047234441800239121bcc3791a6510fe1bc8d30887b0de4697443b86f234b221cc3791a55005600a8cc086e70dcc656442386e632aa20cc373195110561b98ca688170dcc652437186e23222204c371190d101e1b88c84880b0dc4641440386e23202015c02b18f10dae1b58c6086770cec61c4401867630da1bdc37b183d0ffe1bd8c1c86df0dbc60743fd86de30321a0c34117fd0fee1a08bfc833306645f7437586ea2f721fbc37517b50cfe19f8bca87eb0cfc5e4401f803e2e821f9c01f173d0da61b48b8e87e30da45c643ef9e262de21f6cac914690fae56489f887d32b0440f43e7958215ea1f2cac70a510f8e5638526859f2afc16742cd957e0b320edcac703b50f8656683e188f20f8626e856687bf2a041efc47907bf13842b343dd89260f762a883d487b7190c55943d98fea2af2013c02715610f1e1108ab8878b0c741e2c45f094105c60b88ab687832b1c26243bf813a0efe04c83bf8c3a0efe2d28ab0876f279450a43b387960ece08183ce87631a241d8c69306710e1e55c838795860e1e0a2838782ba0e1e23d838788fa0e1e1778387843a0e1e0078ace86ff11dc1bfc47f066d000672080018002390a1bccd2506f30d14693436d9a860db60e78d4480570dac015cc65005700ac1b6436b86760dae1b5837880570dac015c02b187d0cee1bd833b867630821b5c33b06d70dac612437b98320dee60d809d956a027604e837b95620dee2f78ab286f330ec1bccc4518990cee19d837986de304219dc33b06f30d04600433b83320cee19d8bf083330dd40ccc19917bd0dd65eb837597b201de03b8ab4802b0dcc00ac015195d0dce6508373868e328a00ac01506e700ac1b9c36b06e732741b9cc8f06e731141b9c37306eb313c1bacc3d06eb30fc1bacc3106eb308c1bacc1b06eb183c559437386e20dce00a837383320dce19d837386820dce1b5837386de0dce64e8373988a0dce64f837399120dce635837398f20dce631837386e60dd65ef837597e20dd61ba837998020de66088c2486eb06641bac33b06eb0d041bac36f06eb32341bacc6306eb31941bacc5306eb31341bacc3b06eb0dcc1bacbdf06eb2fc41bacc0106eb30441bacc2106eb30641bac0c115690dce6298373991a0dce5eb837381862ad200ac371002b0054645437198fa0dc61a18c7e802b00541b8cc6b18f50db66228c4e80570dac015c02b18510dae1b5836d86de304a1b5c36b06db0d04601436b86760dae1b58bf2802b)) (q (ReplayFast.packedGroup 6 0x1a8e0a486a382760cda350cabd0d430f6c3f9469f838607fa34dc8390d37210c568469785161a5e3d68aba8d2b187434ac0490d2b16c456142958706186a142c285052b0a5434acabd0d271ed455c468f80ea033a346ca250d1b2a44537468b91621a2e45d83348d132af4344c0f10d13096c153468595521a164ce8a668993093c10042d785ae132624684c88d070504341c147159d19fe3c9867b8f561fca339cabb0ce7094c121466d956219b62c6866d96921612110cab90443075c11042f985f22b12335c157066d198e55986638b5a198e464861c8cb32ad432cc06f0cb30e0c0674657873a2b3a291ca270a47148c566465592c619562728a1a8ca716b435f42fb85f62b12328c4e50ca3133c50d40d981b22ad2313c6271565193e55c864f843e193e399864f83ae2aea326c87d1589087e10f8ab88c97199c55b46499572192602586498072087a323c7270c8f1cb4322c243157518ee38f81a68c731c7c3fc4637959a18de54e863793ca18de3d98a8a8c6b2b1431ac3130c630adc17c462b834e18ae0d8862b80fe18ae0b483368c4b2584509461b819e2ad230bc461034d18465628611931e1846196885a8c131994304c72f0eb5181e13e860784e2181e13f8607959a181e55d8607944a2a2a125c24b0c0f09dc15945fb935e17ee4d68338843b087455c45ef936a17be4db833889ef1a1c27b45e3957a178e55785e18e3e1fb22efc7ff0b05177613b82ac8bb70c5425045d98b3e12a22ebcaa51425175613085d588be069a2e9cac30ba71ffc2e9c5a90ba725ac2e9c86f1055172e2e58e6c8b8f171c75d45d18b9639ba2e7c5cb1ce117362e38ebc8b9739a42e5c34b1cd5171e75b85c7869a3ae2284c6d10a1115b62b68e808b8315b474145bf8ada3a122dec3b90b7b156c25245bb9d2216ee1cf8e928b733b5c2dcc4851db116de39181708b6b12842dac4a50b6b04a42cf435189ca0d464f2835186a22b322d9c4ab0b67167c2d5c00707f1167e23c859f88e20cda2cec7ab0fe9166e3c58aba8447088c55c4599896607da1a8c34b06a1152656685498ac215262a4859988f20cda0b5c16b156d0d461c983508b2f0c5c1e742f185e22b0a2cac4490b2b284c2cac2ed0b2b254c19c45938f3e164e28985938a46164e4d38593954e29ba2c8cabd0b232a742b2c7b30fe9041e56681078206041e08385648b1f2a9c50941db9576076e55c81db8e72076a0aac69102ab055455c457f830215fe22a81a88af706c42bdc233040115d6474857591de0cd22b8c1c3040115b673e856d800a39fa2b3cab70acf168c2b3c65d0d89156632087ec8aaf1e5c2abc1811575126636c84988aab09f4159454d82c615360c381ae82cb05942a6c191035d15262b0854982e615922a1c8f10a7b269c5334527956e149e09d81708a3f23d444b451595122b32284c6cb0671141646184368a070274281c5eb0a07033c279c06f156111f650b847d96e6284a21bc8c9086f233c21bcac3086b0c741e5427580d209d60318ace81ff00e407fc27301ff03fc1e54215800e08564cb8274802309dc008cacd002309c4008cab900232794008cb1d002309e4008ca910023004410ac215086b254c21ac95d086b256421ac95b086b2b0c21acab7086b0c7421ac435086f286421bc361086f10dc23ec47d09e70a9c279cab309e72ad4279c48b09e70124279c64109e70f2c279c38502b5122e55b816688fb03c455a446382ba0cda21bc7a10a0910d610a843592b210d65618435863a10d65668435952210d655c843593ca10d61b18435956a10d60788435956610d6461843589f610d621a83cc842b085421bc0f1156908565668215957208564f282159522085650d8215943e085659b8215854e08563d08215842a10de1748437886e118e27d8ab2886f2b3421bca23086f10dc231ca8908c723fc1e64437959a10de5118437951210de47f8437847a10de1e8843794e610de596843793462b1221aca23086b23fc54442e991560ba213ac80b126109ce1e68273879609ce087827382260cca10acab9042b1cac10ac5270ee1004613c801184e2004613b8011959a00465488011957200464f28011963a004613a801184e6004621b80118022085655b8215842a10d65a0843592d610d62818435958610d651084358a162a2a10acacd042b2ae410ac9e5042b2adc10ac47d042b2a4410aca1f042b085421ac339086b2b3421aca91086b2ae421ac9e5086b288421aca8b086b26b421ac9b5086b0bdc21acac3086b23245594215959a08565488215957208564f28215943e085610a8435935e10d64db843585ee10d6561843591922aca17bc4290a110ba656682e995220ba645a84f2842b2ae410acacd042b279410aca91042b287c10aca85042b2a2c10ac29b042b13ec559415b863a056e250815b8796056e29f815b94ce05664d4815988c62b12008c42b0023147c008cacd00231454008ca2300230854008c33900232a44008cab900232794008c01102b31db40acc2f702b3287c0acc4fb1565004655c8011959a004628a80119446004628f8011842a004619c8011886a00463968011869a0046548801193ca00463af80118a7a004650f8011929a00464a78011928e00461748011958600460b78011959a00465138011944a00460088166808f05a4023c1870951) (q (ReplayFast.packedGroup 6 0x25b456140f7844e03de3f080f781ee1dbe55d876f84aa0a9a3b5cae501a51d96562876590aa1d965b488528ec30ddc3b0c37d0665160e2c18ab08ebf27943ab475992c62ada113c321044f0cbc113cab5044f089c375435d867e0dd2113cab5044f03d4113cabb044f0954113c22706bb09841aec3d306bb0d743acc0750eb31d0c3acc3970eb30c5c1e743d3956a0f4e037871c86bb2af41aec26106bb2aec1aec25506bb089c1aecab506bb03d41aec7a306bb1c241aec32106bb0cc41aec3d306bb2b0c1aecac506bb09541aec75906bb0f3c1aec3b306bb0e441aec74306bb0cac1aec07706b91d6655a8759864a1d663a581b087a72aec1e9c25507a70f4c113475795162b323aac36107950f4e55d83d3956a0f4e07a83d384c20f4a3a8c8090a3d0f4e1e987518e861d4603b8751863a1d46562875186ba1d423a9c1c309911d46195875187220f3a3a6cacf0e9b00fc0b642e59bce0b964068de885bf37d416fcdf705bf0b7c172c2e5159d0f4e18e83d28e972b143a5c0770e9701bc2c5c8570b171ffc558435d95620d761a4835d879e0d761e5835d873e0d761ae858b86b2162e566858b9566162e561858b91fe162e480858b8b4a162e3ff858b866a162e2f2858b8c42162e0db858a8e7b2ad439ecabb0e7b1ac439ec32b0e7b146c11f43d3872e0f4e1a983d28e67070c100432b956a0cae358832a8e0b2ad4382c3590e0b1c3c195c3330657025c06a42279576089e1958227865e089e1138705957a1c1607b87058e0a0ab2375c3830dd70e1453843f986a60f32165c3cf05970f2c165c3590d9d089e13082278f96089e55a822781ea089e11382cb865e0b2e19582cb8e060b2e19082cb86620b2e38482cb8dd60b2e16583f98f420fe61fc87338e6606c2385c70b0e0d1cce55a873395761cce399873d870a1cf63a6873d8ea21cf6062873d95721cf60e1824687f32ad41fcc73d07f32aec1fcc52107f30c941fcc3f90e970f3c3a5c3cb0e971b3c3a5c7450e9703ec3a5c0d50e9708dc0fc43f98e7a0fe61c083f9870a0fe61be83f9958a0fe61fc874b879a1d2e199874b86a61d2e561874b96d21d2e429874b80ee06c239ecabb0e7b073439ec0b3048d0fe655d83f987260fe636783f98d620fe60e6824685972aec165cab50597089c165c70905970904165c0bb05971aa4165c24505970cbc165c32b05971c0c165c2cb07f3072c1fcc1c307f32ae41fcc75307f30c941fcc74b07f30df41fcc3cf07f30f2c1fcc73d07f303ec1fcc49707f30d741fcc0f907f32b0c1fcc74107f328641fcca1307f313941fcc96d07f3126c1fcc59f07f3116c1fc474b95761d2e122874b83861d2e55c874b84821d2e381874b8e961d563588755879a1d560838740844f0cbc113c32b044f1c0c113cabb044f0a24113cab9044f089c3a9c32f0ea70cac3a9c7030ea72ad43a9cabb0ea70c843a9c3310ea71e8c3a9c7090ea71d443a9c3850ea71ccc0d84751956a1d463a68751813a1d4604c87518e8a1d46559875195621d461e7875187a21d462cb8751863a1d46562875195861d463ff8751919a1d462d2875190b61d46310875191ea1d46475826c8e9b2ad43a6c0cf0e9b03543a6c0770e9b01d43a6c06f0e9b2b143a6cab10e9b215c3a6c7ff0e9b2b0c3a4c31d0e931c3c1e542278656089e1908227865e089e19882278e12089e3758227864a089e55d82278e06089e58f8227956a089e113874987021d261c2874986ee1d261be8749958a1d263a58749879a1d263a4874d86a61d36561874d96d21d36429874d80ee06c23a4cabb0e931ac43a4c74906651d2e55d874b87261d2e367874b8d621d260e6823e844f2aec113cb1f044f2ad4113c3cf044f0f2c113c3b3044f1cf4113cac3044f1d0c113c077044f01d4113c06f044f2b14113cab1044f2da4113c745044f0354113c2270e931ac43a4c0fb0e932acc3a4c5a50e9307e43a4c74b0e931d3c2c14745812e1d1604f86ce8e872ad43a1c61b0e87034c3a1c09f0d611cf655a873d95761cf61ac873d8e1e1cf6367873d81aa1cf657f823e84db17d4136c6010669098655a826184c209b6197826d922209b648a826d864209b6535826d922609b6198826d84da1cf639e874395761d0e36887438dba1d0e39981b08e832794547473d84c21cf6197873d92221cf648a873d86421cf6535873d84da1cf6586873d921a1cf6195873d8e7a1d063208ab28e7b2af439ec70505551cce03b873380ea1c1a390c0710e3b026430d470f86a61c3e1ac86b08e1b278c50c426184c21c363208ab28e172b14385cb4d10b51c2636e870983062aea130cabd04c30984384cabd0e132c34153470790aa2b12382c2770e0b09e4381ca8715991c0630d86f381322ac2376c96d09d51a5e55a8697812e1a5e05a80d48c3f187c55946938d2e1a4a372cab70dcb19a4372c5a90d791b8625286e189421b860b986e182620cda36fc4b314d90c06562830185fa0c0657483008db725bc36dc96309511b5e3d586d78f661b5e55d86d783862ae2367c38d0d9f0e4c19946c98ee62ae2363c06f034d03ce3fa80f38ff203ce07982b28d7713f423e46b3956e1ace2d686b392d61af2216c429085b10b456143db87b61ace1c180d48d6302cc358c0bb06651aae46186ab89ca2862354cabb0d530904354c05b0489) (ReplayFast.packedGroup 6 0x34ea45ccd891b1522c66c48d8c8f7f1efc6d748af8f7e36c213cc2791b7922b613c8dbe903f207c731481d903a3a2a40dc81b1d65205e40b8ec29027204c76548a99a6a34f2453cd351a7d22966c48d8e914736246c848a19b12364a44fc7bf1b6522763df8db491371efc6db489984f2370244ac2791b85224e40f8e649123207c733488f903a3a32446c81d1d1d222e40d8eb49113205c762488790263b32442cd351a81220e13c8dc49007200c780402b805632fa440ceed1ddd1d7e3af8ef4802b005466c46d58e3e1282273c4e7156d1b3636a86cd8d9a0ce243fc41710ff05240b7487d9346127a43dc17f10f701940d8487991862862439c07710e701d4439c06f10e72b14439cab110e71ffc439c8f110a121ae4cf886b933621ae24f81a68ae701bc315456f8ae615be2b78ad090cf01d4433c46d034d090e358824290cb12cc50948638b32284a430c66f10c3199c430cab110c301bc0d3485f813e07f242ec68110bb199419c485b956e216e35f885b837e1af242ac8cd1565214e55b885392c6214e39186bc8e032ad4380c0770e031724380484f8b462ac2181c3030671213655b8166908f09c4157484392c6210e4b784a09077266c562443581e210d241ccacd1073144c55d4835812e0cca2c3c587156109fe13f88358f822ae239dcab90e770ce439dc4f70e771cec3b948318cce07da414c1131053045c06b48278b46209e2d38827956e059a34bc9630d2f259434bc167156d0fc656183f1956a0fc61e983f180ea0fc655883f1958a0fc63ff83f18b4a20ca1bacab506eb1a5c1bac0d5017f02fc19943738b462aca1b8c1c306e3073c1b8cab906e327941b8c4f70ee50da63678acc867f31146254015802a00ae1b9802b80560cfe19d833f86f60cfe1b7833f86820cfe0cc833f86ea0cfe19f8369803e0da65da836997620da61b48371956e0dc61b883f195620fc60228bae86e300ac1b8c33b06e30dec1b8c36f06e30d041b8c19906e30dd41b8c33f06e3007c1b8cbb506e32ec41b8cab306e3169c5d7436980560da619d836986f60da61b7836986820da60cc836986ea0da619f8369803e0da65da836997620da65d783698b5e2aca015c02b06d30dac1b4cc45189500ae015836999360da6204836998d631da00fc01f06d30da41b8c3ef06e32ddc1b8cb7506e30fc41b8cb8706e32b745c4402b86e200ae635802a8f7f1efc413cabb104f36ac413c79d1b591efe6d587bf84aa36b213cc7bf04f32aec13cc82904f32af413ccdbb04f309e46dc47bf904e1efe56687bf9b761efe3df8db8905336ec414c6931b71209e6dd8827850a36e240fce5f103f0d24730481d956a2076744881d870a3a1a40dceaf1037001c75848179d82205e1138ebe90273b1c409c0091d91200e77e88039dfe200e4018811945e2aea401ceff1007148c77e47f5838607f2372cab70dcb25ac372458b8706162e1c28a6a86630cdc198c59f0663104c25142618bca0cd207ac59f0935039e07a8ab4819f033c073c46101cd03d63fa80d281cf0c84073c33101cf2ad4073c43101cf1c24073c2650355033e19080cf8662033e55a80cf8862033e07a80cf9562033e07480cf84c2033e38580cf870a033e13280cf81ce033e2c580cf81fa033a400c1b706691fd606787f595fa03f61e580fd879e03f61d980fd81fa1fd608b83328fe300ec56747ed89ca1fb64f2847e8fc72adc3f1c7190d651f660a687d982862b3a3ebc5e706691ebe6f387af900237a238ecdf50e3b37dc38ec81d0e3b204c56844e393da286207bc7af156903a618e80e9862e03a619280e981d203de55a80f781ea03de1c280f784ca03de07b84e387a62ac207bcab501ef099407bcac301ef2b1407bc32101ef0cc407bc7ff01ef1f4c07bc85701ef01dc07bc709036103a618b80e9864a03a607b80e9864203a619880e9865e03a638380e98e1603a653580e980ee03a655880e984ce03a627180e9956a03a607a871c81cf0c84073c33101cf2ad4073c0f501cf0e14073c09701cf10c4073c265019d038e55a80e381d2038e07380e381c61f5e128832a8fab2ae43eac10f0fab043410c47af86421ebe19887af8e121eba325c64b08591dc63b88ab88c5b2aec316c62d0fab1cc42cd47d3958a1f4e3ff87d38b92215a3e8c3330fa3043428646218b4a18823ddcabb0f771e9c3dd47af84de1eba3e6c00506691cb6115833483af1cb40ebc1d71571162e55a858b958a162e069858b81aa162e03b858b95ca162a3e5cf091e151ef605a87bd817e125a3ddc7270b351d7e778875f89ca3bca155cacd055718dc155c75f05572af4155c7c1055509161228aba8f73016c199413d8c422aca09cc13d027304e456747b5956e1ed60b387b582de1ed601f87b58d461ed655c87b58c6e1ed61ce87b5959e1ed60a187b582720cda171c2e3159d1ec655b87b1897a1936351816e827f04fc326c151066d0c6618c864c8f5f117c3d7c3250f5f0c743d7c1ab0f5f10c456142698eaa09a61b18a1281ef03dc134c2690f5f1e5c55e47a583ee1e9610087a5897e1e960e3833284d32ad4134c0f504d309a43d2c7e1054d1e2e22f81ae8ebf1d7c566478580de06c23c1cc2f0f07180c61847798a9e2b323b7c00306691d2e252874b82621282348ccc30d231a44662443180ea1d2a113c431044f)))) (q (q (ReplayFast.packedGroup 6 0x22c620988b182ba12a2457c1af115f06cc457c67709e522b618e87549153027409e48a78d4605ba452c0431561228e2d2882a912b21c441548479572211e1c188478d92211e4f28847812e211e04f8847959a211e28887be90472adc411c5b710472bb40b74045808a208e46b8ab0904306f419a409b812a026e04d83328f8f22cc19a47bf8d9e173e24b83d08b9b10bc0b345cb808e172e22881ae8afb2acc2bec5ad0c3d14be6f58df8869f37ac6fe427984f20d3a296cd5d0f7d0d061a08d48886f173c6a4433f867e33ea211cce119f5102665b8cc886f732dc667436f86de0dea1a0c40906810e1e0988386881315f419fc52f067f14b419fc423067f0cfc2044401918610da19fc33f080106664238abc803f007c0cc435d803e0d7219dc01f0675171e00f88948683007c1a0457d803e1732297c01f0b9514b600f85c68847007c2114409803e1022200c01f08010cfe00f833e8a571f1c51c448d920a208a1d5c9b910410ea64dc857c85470a8c1d542db85460b6a029c3a900a50636246818c83bb14bc0ee418b8a5e062a1b5c52d0a550cee19d836a912b0cec62e435d86ba22520ccc19918b122560cc8c5e867f066419f480390063c121b3cedd06cd223e76e888e8adb15b476a488d911a3b5221ec43d1129228621e8e9a800338b4000488b9c5a222a44fce2b111522767038e18910b381c70d400b801637ca40ec8851be5102e40e840a9037206c205489b9aaa35b244ccd571add0de668583788f3b342c3ce4015802a33ca203c01519e10dae1b584068333066462448919e0e3c2a1f7cb8707dd16fe5c385be887f10fc769443b8876224244ac43b1d39224e21d8e96887310e474a489188723a620ccc19918690cee0cc833a90073bec40143679dca0d9a447cee306cd15b6754856c911b3a9c2b6443d9cae10f2000ce3f0001222e71e8000888b38ec22248899c721112221ce370885221e71a8442888338cc220400b9bb2002a442cdd700150d966ea83649107374c1b2435f9ba20d7a440cdcf06bd0d5e6e58356869f37241a7440b9b4e102a201cda308050ffe6d083fe903f367c1ff43fd9b360ff213ccd9904f120766c388a09037361445048179b02228a409cd7d114920466bc88b08f7f35d445c43799a420de23cecd2306f10fee68f83fa8ebf34741fd43f79a360fda2e8cd1907ed0fd668b83f487e734541fa434186820fca2e7cd1107e50d066898341868233e22e6ccfd06830d0466f45cb99c60d061a08cc68b8f332c1a0c3411969108e1a08cb8883332642114415992e1062204c40908290dee649841486830d041bd440986823252203cc7708111016639840688031004202436f98de10121a0c34106dd100663883418682315a19fc34118b50cee19d833e86bb100419f4341988e0d061a08c32803f007c1ae44479e1a111a2e0cf0f088d0fbe5ba83ee8b7f2ddc1f743678ebe0d9e1b388808adb15b4443443f887e204a2b6c56d111110fe21f88168adb15b42e6443f887e171a2b6cead111510fe755881a887b10f4446443b8876223a21cc439103910f621e85be887710ec2e04439887215b221ec43d1cf510ee21d8e78887310e473b443d887a173a21dc43b0ba110e621c85ca887b3974448443b9cb6224a21cce59103d102e44d88828807227444a43ff913e22621fec8af115909e63df827886f30de444243fb887e229a1fbc43d11510fd621d88c487e710e4463437b9922102a1b7cc6d080506660cc837a86830d041ff419983320dba1a0c3f307f906660cc834087e70fec1f9cbed07e70fdc1f9cbb307e90fbe1f983ef87de2e2a382c52310210d8e1b1870590aa2b0a12ac2550e0b1e7455d4387826e0e1a079c0f3055d03f61a98704807b00f407e46598c86196214ac64305290f6e1ed8ab48d2b1a54559422d960a08b243fc87f156d211e124884690d7267443547518b5a2aca376c9610dd919fe33f8abc8d77089c35d434986921d42350c0f10d411a163d186848ab3156455e43df850a0f7a28fc3490a3d13162628ab6905320a455a4247848e2aea120c2411575042e1a3810a8433086455c45618ac22b323c7c78f15751fce3f98abc8e230d1438847f78fee2af23f7c7ef15791e1e3c38aba8f131e2455d42ef85de2b0a46fca85159905be0b78ab682db05b455b416782ce2ada3b6c76d15711e363c68aba8eeb1dd455c47738ee62ae242cc859158920be0048988868720bc56140eb868603aa2b1c563159908fe11f8aba8abf157c56645698ad22b3242bc8571589237600389308b0b161455843eb89ca0faa154c2a915790abe1578abc8d871b0c55b42a7854e2af2156c2ad15791afe35f8ab68d8b1b1455b46bd8d7a2ada360c6c1156d16362c68ab08b13162455840d381a62ad230ec61d1565035606a8ab481af035c55a42fd85fa2b1219ec349067903460688ab48c47188c559402180422ac2419c833158520b64168ac2905720ac5614499830a126239cc1c90e731ce455c48db9576236e0f088db83c61e3212cc259034d236618b84a091af169c55948d592a6286a428c8511589135e29184d789ae2aea44bc349112d234e13888d384fa234e55d88d3944a2b32468cab711a310ac0b3440d869a10320e0c3450381233618b83ca91971b44465c9930dfd007e00f8bb4918f34d469c48c59a6a) (ReplayFast.packedGroup 6 0x6360c68530831f19040c7c643031f2ad40c7c383031f00340c7c867031f2b140c7c499031f11a40c7c1a7031f01bc0c7cab1031f22540c7c19b031f04540c7c665031f22bc0c7caad031f001c0c7c4d7031f144c0c7c23b031f08bc0c7cacd031f0f6c0c7c5fb031f18dc0c7419b87a2066e59283ce831f2ad40c7c383031f14140c7c31d031f28640c7c3cb031f0ecc0c7c4e5031f0d640c7c6490665047618e83ca81ef2ad407bc38301ef190c07bc76b07b5003624c800d800e003655b800d88ae0036210800d801a03de46c80f7894203de25480f7958a03de08e80f780a603de33b80f7956203de55a80f7870603de32183d280a72adc029c49900a71084029c45700a71284029c31d00a72b0c029c32500a70c8c029c4a900a72ad4029c38300a7190c029c50500a70484029c11f00a7001c029c1a700a70eac029c1af00a701bc029c06500a7022c029cab100a71994029c5a500a720ac029c94d00a70ce4029c0f700a722e4029c18900a72ae4029c18f00a7014c0cdc5cf02dd047618e811d95860476191811d8622047655a811d87060476321811d8a0a047655b811d8c7e047631e811d89ae0476289811d846e047605b811d84760476056811d84620476553811d959a04760d7811d94320476420811d8cee047632f811d89ca04764f0811d93ca04764f1811d956204762f7811d8672047655c811d81d20476417811d8d06047641e811d82da047610c811d80760476567811d868a047634d811d8b4204762f887d6801b2ad4006c383001b1264006c457001b190c006c505001b2adc006c421001b0484006c11f001b0474006c007001b18f4006c3db001b034c006c09d001b01dc006cae5001b2ac4006c665001b19dc006c3ab001b01ac006c8af001b13ac006c065001b12a4006c311001b0c74006c325001b022c006cac3001b1694006c8a9001b20cc006c82b001b13a4006c22b001b06dc006c19b001b0bd4006c339001b03dc006c487001b0624006c8b9001b063c006cab9001b014c006c5cf001b00340b644878116121e2898487845e121e5538487846a121e56684879432121e2f7848789ca121e4f28487890e123e55c848f891e17fe02985ff8b9e17fe0b685ff843217fe007804c8b9f2adc2e7c1470b9f01340b344998f6a126624c85cf8cee173e32c8ab0815701ec055c0ab0b9d126655b84998bfe12662158499956a12661c184998c8612663da849981aa126632c849988be126646b8499956212660d784999572126634084998476126645c849989322aea2ffc7b50bff17fc47cc67711f3196455848e1958623864b088e190e227322ffc8e10bff1ed42ffcab50bff0e0c2ffc6430bff03542ffc61b0bff00942ffc6590bff01ac2ffcab10bff19942ff4895958622564648895958622563ff889592c222562d288948fb304e43ecc7d9066d23ce02d88f380a208622ffcaad0bff2adc2ffc6410bff2ad42ffc3830bff190c2ffc5050bff117c2ffc1af0bff05942ffc6250bff284c2ffc5950bff08ec2ffcac30bff089c2ffc7090bff22e42ffc31d0bff2ae42ffc3cf0bff12b42ffc6a30bff01ec2ffc0df0bff022c3a6414d80d2053609c814d866e05360a685ff828609d22d0c5a10bff17fc09e48e58daa23961138a1291c3190c470cab511c30e0c470c50511c31ed4470c8e111cb2394479c67711e7196455848e5953a239655b88e588be23960b288e5835e239650988e591622396113816e91c32b34470caa711c31ed4470c65911c1238e022816c91c3143c470c64311c32ad4470c38311c31414470cab711c32ac4470c67711c3117c470c1af11c3284c470c8b111c3089c0b748b9957622e626b88b9907222e2436c8ff066921064c9884189c221064a68a128c1b2ad4306c3830c1b0c7407343a1822a0cca1cdc39b07430e84567460b9c3e182e4208e1c87cf38141f3ce0107cf227c470429f958a0a7e2fe829f84da0a7e568829f853e0f9e14883e790da1c1a1d5c1a70757219c1d5c06f07572b141d5cab107571ffc1d4cac303430c740d0c42f0941006e4f08a1e801b0134006c00f001b006c006c00d0343182c0d0c60d03430ea40d0c3ab03430f9c0d0c1a107d11ed632187b5956a1ed61c187b58f6a1412470ce1511c33844470ce2711c3388c470c8891143221c450ce551143394c450c8a111c3224c470cea31119235e22f88d7915e235e0c888a690731e9c41cc7b31071229e4538ab6908f143c423c5190f6f2b343dbc7ab15751ed655b87b58c821ed655a87b587061ed632187b588be1ed645787b583221ed63da87b788561ede45687b795861ede3db8847955a211e4b08847943e211e4538847956e211e55a88478c86211e32088479572211e4f28847959a211e28988479576211e39388478f4e211e42388d7827e05ba3dbcab70f6f10ac3dbc45f0f6f22c40b747b5956a1ed622f87b5915e1ed60c887b58c821ed61c187b58c861ed626b87b58f6e1ed655687b594261ed631287b5844e1ed64de87b595861ed618e87b5895a1ed607387b5879e1ed606f87b580d61ed603287b48f6f2ad43dbc45f0f6f22bc3dbc7b711af089c46bcaa71425231e25288c78a960f3a462c31701cd1ede55b87b788be1ede0c887b7916205ba37dc6fb034d1ea63db87a98f5220e245cc7270f1922c603f88b1866e)) (q (ReplayFast.packedGroup 6 0x8bc07bc71901ef2adc07bc50501ef284c07bca1901ef239407bc22701ef139407bc9e501ef0c7407bc31101ef0c8c07bc31701ef2ae407bcac301ef2b1407bc01901ef2ac407bc0f7046308dc118c0b7046308c417ac0ad05eb1a0c1e342c991d60b264d38a7280332ad400cc5eb0033169400cc5c900331ffc00cc5830033026400cc61b00330064426422f815608be3ed822f8c8208be55a822f870608be553822f8a3608be289822f800e08be321822f89ae08be281822f87a608be3ad822f956208be0e7822f859208be110822f831e08be561822f823608be0cd822f81fa08be035822f80ca08be03a822f835e08be1e5822f958a08be11d822f845e0bd618682f5823a0bd61ed82f585ea0d1604f8345868a0caa164cab10593146c164cab505930e0c164c50505930b24243ca13090f2b0c243c227090f1694243c8d9090f2b14243c11b090f1ffc233c0770b05106e558841b80de106a110c8c90c4902ae05582218f3e08863208221956a08861c182218a2608865668221954e088628d82218a32088600382218c860886282822194320886272822193ca088655c822189da0886110846787a62ac220dc09905290f8e25e83e38d460f1a1cac31d1585088655c8221956a08861c182218a0a08862f582218eb608860e182218592088656182218b4a0886372822184420e5632783958d460e5625e839584060e5604f8395827a0e56054832a85930c74164c0fd079502ae16480ab956202aa164c2c9072b190c1cac641072b2ad41cac383072b140c1cacaa7072b146c1cac513072b001c1cac4d7072b063c1cac11b072b01ac1cac065072b01d41cacac5072b22541cac11d072b066c1cac7a1072b1d6c1cac0fd072b073c1cac2f5072b0f2c1cacab9072b0c341cac4ed072b0d141cac32b072b12fc1cac09f04050d1655c8345872a0d1634187d485eb2b3417ac63705eb1ca42fd42c9956a0b261c182c9954e0b2632182c98a0a0b2650982c9844e0b2616482f5956202aa164c64305932ad4164c3830593140c164c0070593046c164c4eb059301dc164c06f059301d4164c31d05932b14164cac3058b16942ef4215920221b20d5c1110445063e55b818f8b46214a08fc427023f106c19b411d92a6085208dc0d3023708ec0d540b1866602c624b80b1872e0f42055c18f1569014e55b8053835e014e458816e800f1e84003c00700a719bc029cab100a72ad4029c64300a70e0c1e9400d91d60cd2003c053000f1264003cab7000f0034003c425000f12bc003c643000f1904003c11f000f19dc003c65f000f2ac4003c0f7000f001c055cac50157119c055c2c30b55001e55a80078706001e08d80078156001e55880078e3e001e5568007956e001e2128007895e001e00380b189ae02c64d080b1823a02c616280b1863202c617a80b1958602c64b080b1939a02c62fd80b188ae02c618880b1864602c656680b18b5602c616480b181621efa17ac38311590b1655682c5823a0b1608d82c587060b1626b82c58eaa0b161e582c5879e0b1656182c589f20b163de82c5892e0b164b082c590e20b163dd82c580a20b1602d82c5939a0b1610f82c58bf61de208fc499023f2ad408fc469023f047c162cab1058b01bc0d3411f8932047e55b811f801a047e212811f895e047e234811f8b56047e029811f8c82047e321811f85ea047e18c811f823e0b1656282c586260b16162834595860d164b083459192228a08fc00d023f047c02942f5956a0bd61c182f58eaa0bd607382f5912a127a0c7c0f7031f01bc0c7c23b0351047e320811f956a047e1c1811f8c86047e456889480a71264029cab700a70034029c42500a712bc029c64100a72ad4029c38300a7190c029c4d700a7115c029c5ab00a7014c08fc677023f2ac408fc0f7023f0b0c08fc2c9023f2b1408fc9a7023f2ad408fc11b023f02ac08fc677023f2ac408fcaa7023f29cc08fc8f5023f23ac08fc11f031f2aec0c7c4a1031f0c440c7c323031f02c40c7c7bf031f0ccc0c7cacd031f0d2c0c7c7ab031f18b419a40b1956e02c655a80b1812a02c6058818f816a063e30d818f8f76063e00b818f9572063e341816a823f046c08fc0b3023f1ac408fc497023f0f4408fc10d0a19014e32180538c82014e55a80538706014e28180538932014e22b8053956e014e0d3805380de014e03b80538756014e0068053915a014e56180539562014e2d2805389d2014e3328053884a014e46c8053958a014e2758053864a014e00380538c7e014e31e805389ae014e2828053954e014e41580539066014e5048053929a014e0ce80538672014e4c7805390ae014e19480538d36014e3d480538eae014e2898052801b2ad4006c00d023f047c0c7c677031f2ac40c7c06f031d0aee1ac8332823b0e0c08ec513023b2b3408ec5fb023b238408ec70f0239063e556818f8c82063e55a818f8706063e321818f81ce063e282818f863a063e3128ac2831b0aec19e411f8c86047e320811f956a047e1c1811f8932047e006811f955a047e55b811f88d2047e457811f834e047e014811f80de047e558811f8cca047e433811f958a047e44a811f884e047e0cd811f831e047e08a811f88d2047e090811f823e063626b818d8a0a063618e818d8b2a0636256818d8e1206362a5818d811606361f1818d8312) (q (ReplayFast.packedGroup 6 0x2b1420dc7ff07c716941f1c00707c72ad41f1c38307c7190c1f1c3d307c70f6c1f1c23707c702740fb43db956a0f6e14a83db834e0f6e04e83db8dee160a1d5c505075712941d5c4a107571d2c1d5c8c7075705cc1d5c227075710841d5c33707572b341d5c86507570edc1d5cab9068b07140ff42f5954e0bd632182f5956a0bd61c182f585ea0d16282834582360d1650c8345863a0d163218345956a0d161c183458a0a0d16192834595860d162d28345862e0d1656283458ffe0d160038345845e0d164158345929a0d164ac83458c360d1603b834583ee0d1625e834592d60d16113834589520d160b98345868a0e6e566839b93ca0e6e3d88ab8868b05cc1a2c317068b2b141a2c513068b167c1a2cabb068b0d1c1a2c339068b232c02942f5858a0bd632182f58c820bd655a82f587060bd628282f5800e0bd625282f5879e0bd607382f58a960bd656682f5953a0bd617a834595860d161a2839b8dda21921a2c5a5068b2ad41a2c4eb068b1bb41a2c237068b10841a2c3b7068b02741a2c6e1068b2ae41a2c1c503f10bd621784a0858b190c162cab5058b0e0c162c505058b2adc162c5a3058b0b1417ac7e505eb0bd41a2c325068b0c5c1a2c31d068b2b141a2cac3068b1ffc1a2c96b10550bd655b82f59086284a162cab7058b168c162c6b3058b1af4162cac3058b089c1e2411b8c86046e55a811b8706046e08d82c587a62ac208dc5370237298c08dc64302372ad408dc38302370b1408dc32502370c5c08dc31d02372b1408dcac302371ffc08d42ed83ce0ce2130c5ed04c108be3ff822f8b4a08be04e822f813208be2c1822f8b9208ba08dc7a302371e5c08dca6502372aec08dc851023701dc08d42c58fbe0b1632182c5956a0b161c182c58a0a0b1627582c5844e284a0c7c09f0fa100665618019929a006650a8019860a20b2003c45f000f2ad4003c383000f190c003c00700330f4c5584007831e001e00c8007800e0b1632182c58c820b1655a82c587060b1628182c5915a0b1656182c58b4a0b1611b82c581ce0b1618b82c5958a0b163ff82c5834e0b1637b82c587a6160a0c7cab5031f0e0c0c7c643031f063c162c3d31561063e0c782c58c820b1655a82c587060b1600c82c58f420b1600382c58c860b1628182c5858a0bb617682f595860bd62d282f5846e0bd607382f5862e0bd6562889485db12cc176c38305db0d84176c19b05db10cc176c11505db1d6c176cb1705db080c176c50d05db025c176c09f05db043419942c58c820b1655a82c587060b1632182c5857e0b164568ac2857f2adc15fc96709cd08de03b823780ea08de0378236831f190c0c7cab5031f0e0c0c7c18f057f0f4c558418f8c86063e320818f800e063e55a818f8706063e00c818f915a063e561818f8f42063e0c782bf885a0afe55a82bf87060afe15f82c591b20b160d982c5958a0b1658982c58b920b164d386fe831f2ad40c7c383031f140c0c7c3d3045d03de56280ab858a2ac200cc00700332ad400cc3830033190c00cc0ab00332aec00cc7930033063c00cc7e50033006407bc72301ef1c7c07bc22101ef2adc07bc0f705db2b0c176c50305db1d6c176c4bd05db1c9c176c16505db208c10dc6a31571006655a80198706006632180198032086e1e98ab080332ad400cc3830033063c00cc7e50033190c00cc5050033284c00cc2270033001c00cc21b00331c6400cc8e50033236400cc31d00332b1400cc0191585086e113821b8942086e18e821b9586086e15f81a6831f2ad40c7c41b031f02ac0c7cabb031f19040c7c007031f1e4c0c7c5eb031f086c0c7c609031f190c0c7caad031f063c176c22105db2b0c176cab505db0e0c176c50505db1834176c59505db01dc176c07505db232c562421b956a086e1c1821b8c86086e10d82ed87a62ac2118ca1304630bb450c421b8c86086e320821b956a086e1c1821b8a0a086e0c7821b800e086e10d8231958608c65538230857f01dc15fc5a5057f17ac15fcab5057f0f4c15fc075046f160c11bc7ff158908c655a8231870608c632182318a0a08c6509823192d608c61138231956a08c61c182318dda08c618b823180322b1210dc19b04370c7410dc4a50437152c10dcacd043711f410dc2270941063e320818f956a063e1c1818f8156063e55d818f8f26063e003818f8c86063e26b818f8a06063e1e9818f8eb6063e558818f8e72063e397818f8e62063e393818f8462063e556818f831e086e110821b9586086e0cd821b846e086e566821b8f56086e433821b834e086e0d7821b81e6086e562821b80d6086e032821b8112086e08e821b8bf6086e381821b8eae086e10d82bf91fe0afe1cd82bf866a0afe01f82bf917a0afe34b8a12846f2ae411bc50f046f1d1411bc54f046f151411bc3e3040508c63208231956a08c61c182318c8608c62828231845e08c65618231833608c618e8231878a08c62528231844e08c62a5823188fa2b32117cab1045f1acc117c5a5045f0eac117c467034d03de55a80f78e3e03de28180f7956e03de3c980f7844203de1e980f78eb603de56180f78e4e03de0d380f782ca03de55c80f780ee03de41180f78d4603de21380f78b5603de0b380f7857e03de02285828157001c055cab501570e0c055c6430157144c055caa701572b34055c0ab01ef) (ReplayFast.packedGroup 6 0x258c25d4561959a158614285608c5f0a14566462d99ee18b63668cf48bff01742ffc0a7159d044629984a880732ae401cc51b0073070c01cc69f0073080401cc4bd007312fc01cc6a30073088c01cc3c7007300e4088c111066517be21785ef863a13aa14fc5f9053f09b414fc62f053d177e2f585df89e62ad22e7cbaf0b9f01145d845a188be168618e874a8977089c25dc9610977059c25dc0491585052e662814b8296330a171c39905c70c341ea41c19562070603b81c180ea07062c181c1901a2b120a2c2dd028b05140e0418d8976063216ec2dd05c5161e2f585878b4a187228ec8fb0a3902a631180a38152028e051833282ab05543354157956e055e0ab8587826a161e0b085878d7e161e2d782ee8a9f0d1c2f7454582fe15160bc8545959e151619b854582ba15160a285458432151600782ee8a6304dc19b4499863a05ca1f1c96b07c70e544214073958a01ce03980ce85eb256c509423b813a08ee04c823b909e187208dcc55023702f462940cf8c622b12003c641000f190c003cab5000f0e0c003c007019f0f8c067c4b3019f08ec067c11b019f033c17ac1f705eb126417ac09905eb2ac417ac2f50a632254298c3171589143e04b850f813e1efa24cc3610933066c24cc433093304540c7423b8c8208ee067823b8c8608ee55a823b870608ee1f1823b800e08ee259823b956e08ee4b1823b8a0a08ea1f1c0cf07c72ab41f1c00707c719041f1c64307c70f8c24cc22109330c7456141d383b2074e0e9878c87c72ad41f1c38307c70f4c1f1cab107c70f8c24cc535023506fe0ec81bf837e1dca0efc1df09d1123e05b80d288cf078c3b6441b956a106e03a841b8626039a1f8c96307e3089c1f8c68302dd0f8e55a83e387960f8e1e783e387660f8e07383e3822a0f8e19983e380ea0f8e1ac83e3912a2b121d5cab10757161c1d5cb4d0b1907e64f2877081d313dc35f40cf81d2033e32080cf800e033e55a80cf8706033e32180cf8a0a033e06781f9896607e645681f9958607e60fb81f983f20eae04c83ab864a0eae18b83ab95620eae56283ab8b4a0eae3ff83ab845e0eae41983ab88be0eae243841a847722b411dcab504770f4c11dcab1047707e40b9c32502e70c5c0b941f985ea07e604b81f682e708bc56240cf8a6e033e32180cf8c82033e55a80cf8706033e07480cf800e033e0fc80cf87c6033e0b980cf8fb6033e3f280cf8f9e033e1d580cf864a033e18b80cf958a033e56180cf956a033e1c180cf8a0a033e26b80cf8de2033e1e980cf890e033e0d780cf834e033e55880cf87e2033e11780cf819e08ee20d823b81aa08ee11d84679576119e3c684678e720802067c1d3019f033c15d441b9562106e2d2841b88ce2b120cec201033b05bc0cec08108c505ce20d8173862e05ce5628173864a05ce321817383f205ce1f18173958605ce0748173956a05ce1c181738a0a05ce31f81738c7a05ce1e98173956205ce2d281738ffe05ce1178173906605ce113817392d605ce254817382e60676243819d891e067625e819d89320676374819d8dfa0676330819d8fa6067615d819d954e0676194819d907a0676558819d94320676114819d84c20676274819d833a143e34d850f8f52143e388850f827e05ba24cc4bd093312a424cc17300a5123e074848f800e123e243848f8c86123e1f1848f9586123e55a848f8706123e282848f958a123e1e9848f9562123e117848f8ffe123e2d2848f9066123e0fb8467813a119e45484678692119e1158466890f01dc37d4467958a119e55884678ffe119e274846783be119e0db84678576119e19a8467931e119e41e8856883707e420dc6410837001c20dcab508370e0c20dc64308370f3c20dc4a50837152c20dcacd08372a741d543e3863a0f8e21784a083f32adc0fcc1f907c7190c1f1cab507c70e0c1f1c50507c72b0c1f1c96b07c72a9c50941f98c8207e632181f9956a07e61c181f983fa07e600381f9812e07e606a81f980b607e618e81f98a0a07e60fc83e3878a0f8e35d83e3918e2b321edc7ff073503a622f80e8845f2b0c117c5a5045f1ffc41540e98c8203a632180e9956a03a61c180e981d208be456822f958608be003822f896608be08d822f85ea08be18b822f958a08be11783db956a0f6e1c183db8c860f6e1e983db95620f6e3ff83e2845f2ad4117c383045f0f4c117cab1045f08bc2cc42f587960bd61e782f5822a125a074c64301d32ad4074c38301d303a417ac3d315610aee4a682ba858b071410040e988be03a215dc959067107f60cd81fd863a07f608a81fd879607f61d982ba82372ad408dc0970237035408dc05b03f903a608d80e98c8603a632080e9956a03a61c180e98a0a03a600380e9858a03a617a80e98fca03a61d580e9864a03a618b80e9863a03a656280e9958603a63ff80e98b4a03a641580e9803203a611380e9895203a60748a18873702741cdc0990b0503a618e80e98c8603a655a80e9870603a628280e9864a03a656180e98b4a03a618b80e9958a03a63ff80e9906603a611480e9883603a625e80e982e603a641580e992d603a64ac80e9844e03a63e780e98fca03a61e980e987b603a611b80e9813a03a613080e981aa03a61cd80e989ae03a628980e98b3e03a655d80e9868e03a631980e9867203a607487888837))))) (q (q (q (ReplayFast.packedGroup 6 0x1194057c259015f2ac4057c927015f248c057cac3015f1694057c25b015f1cd4057c27f015f02bc0dfc1c9037f06bc0dfc42b037f011c0dfc1a7037f12840dfc077037f01d40dfc325037f2b140dfc98f037f1ffc0dfc22f037f28240dfc3e3037f0aec0dfc16f037f014c0dfc1bf04f7141c13dc4b504f70e6c0fb41c984b6072618581c988ca072655b81c987c6072605781c99572072655981c984b2072655881c9924e072649181c9958607262d281c984b6072615381c98e6a072613f81c9893e07263f381c985ce072613b81c98556228a057c465015f249c057c923015f1cd4057c259015f2ac4057cab3015f096c057c27b015f0724057c42b015f069c057c4a1015f12a4057c075015f01ac057c065015f02bc181c32506072b14181c683060708bc181c3e302dd072649381c988ca072612d81c9854e072655981c984b2072655881c99246072656181c98b4a072639a81c9956e07261f181c983920c0e43e81a683932adc0e4c8d3039309c40e4cabb03931e5c0e4c6df0393096c0e4c27f03932acc0e4c90d039308ec0e4c7e703931acc0e4c6bf039324940e4c30303930724190490d956e2436138890d957624363cb890d91a6243613f890d921e2436360890d860624364868a6c924f249c494c73512531194494c25b125324a4497c281125f0a0c497c1a7125f01ac497c065125f284c497c227125f0f8c497c4a1125f12a4497c167125f05bc496c0af1257004c5674929957224a6566892993ca2862493c735124f1194493c25b124f09ec493c929124f069c493c06b124f0194493c927142524a655b892987c6284a493c227124f0f8c493c4a1124f12a4493c16f124f02bc341473588ca1cd655987358e6a249e491892795862322466c3811199127e55b849f8d86127e27b849f834e127e4c7849e924b21840ff49238852248618e84a08e6b0d8c39acab30e6b096c39ac5050e6b230c39ac8c90e6b0e0c39acac30e6b0c7439ac91f0e6b128439ac3cd0e6b089c39ac55b0e6b248439acab90e6b1cd41534921959a24864f28a1a8e6b09c439ac8d30e6b2aec39ac79714d90c2e232830b90fa069a173cab305cf2adc173c23b05cf1194173c3e305cf0964173cab105cf168c173c25b05cf0a9c173cabb05cf2ae4173c79705cf0b9c185c90d06170c2c45142e7956e0b9e2d182e795760b9e55c82e78e6a0b9e1738921943e248653689218d8224864f68921945a24863b4892184c218a248fc4a5123f2c9c254432186421e320ddc789037706ec3c6491d84da04f248dcab11237098448dc34912370eac48dc577066924661a3859e922b245455d41b380ea06ca48ac5090f19244e34c87729223286c488cb6b14311a3e33087788af326942bcc9910af31a3c2bc490f90c207da347c27f0d1f2644181430b84b60c2e4d1830b8d1e2b12155c30b05570c6c155490d931e2436562890d8712243213fc28504fd1cd655d873595721cd655b873594da1cd618d873589ee1cd6451873594121cd639a84ee91472adc451c4f71147287c451c6c1114727ac45147358e6a1dca2d4c5a91055243603a861a8d1f0e2434748f9884a23e2485c225040124260bc81b0920f1d2c483c4a5120f107446b4531894214c6251853188b614c62288530901719d4405c80b11b9241616e82f29207256c4814315862a241623084a08607234c181c2710605153e727854f864a39321bfc54f06fd240e4f28a1e920337dc480cb231be9236e6f388db858e37a2303c17f159d0e96296827887470e941d1c3a306650c0e181860791b6181e30388fd860e0ce247dce1f11f72cac70e480d9bce20364038de8859b2b14166cab1059b203416648f9882e0cda26cc4d9043d23de4a588f792ae0ce22dfc0770b7f21b430d457989ee2ae21f7c5bf07df15e41f748e181262b3a46bc187066d231e43688c791e2231e3478ac488f728ac23dca2108f522e613b8acc8607236c181484190e22102458c9e50ee522be32d875a9147197419c48a194ce22865b28a7090db23dc436cab510830e045624809944a2026510880986e22aea12cc06f04b105561d88155801205523efc34f0fbf384c3efce290fbf22243efc52f0fbf383c3efce2511411f5e0f783388fab251c2edc9eb143501b621785da80cf019c036c06d159d1f463cd87d1944a29ba3ddc8d30f7709c43ddca6f0f771e6c55d47b58a121ed639a878c8f530c5c562477993221de64d283388d3b278450e427f84fe2b3234cc69d0d311dae086821e8eab2b343aacab90eab27943aaca190eab286c3aac2e90eab24243aac94f0eab256c3aac5150e77288439d46998d320ce239bc7ff10a11c464788ac488f72b3423dc277157511ce23d847388e60cda361cab70d871b0c388cb470d7d1c2655d870983961c260bc82448dfb118456246fb8eda1bee0dc87728573379c15cc2b91bd11ba667b86e9830633d236eca2b0dbb263c537439592d60e5200cca1500330c1400ccac30033006436ecb6906851b6655a86d98d620352281c50315691b3655c86cd84da1b3619a86cd8e6e1dd234dc7ab0d371b5c34dcabb0d370a2c1e346378b3e18de1bf86368cd7027430e42b5856a16aa32cc6dd0cb31b6419c464f8b46193e2d6864f9562193e5618073958a01ce18a80728c9323b4319c809112d18c621784ac8977) (ReplayFast.packedGroup 6 0x2b1215cc8db05730ae455847eb9d461faa4b7c9eb143d17de2fb821e900f2adc403c04511a1068e30e81a38346187a34ec94d0d391366403839a8147028c26c43a1812e0e8604f83a092db1da430f496994462b324b2cee112cb16e4447495f92be237240ccdf7103320646fa46058bee18124aec271056525560d284a092a32ad44a8c38512a32ad44a8c3cb12a30f3c4a8c35b12a31d144a8c6cf12a303544a8c05b0401252e100894980b603524a2c06f128b2ac44a2c66f046d250e04e89438a06250e2ef890d921a03624a0c35512830e4c1e6493f957624fe39384c0927b156c251493b8702039a49cc24b159924de1c0861a921b0df435848d38966299a3e6ca2304d9181630287cd8f9a028a449c7a7157522364b5888d9192284a41fc385079520ee3d3883b8f5620ee55c883b899e2b323efcab90fbf0714100445989461166250845988b2167a3b2c7f90ecb09fc15946a982b212822e2cac50b8b17f42e2c5f90b8b09b42e2cad10b8b23ac2e2c5c50d5320fc3b2446380fe118a303c7b30c0f20e4303c7a70c0f2b34303cabb0c0f0e74303c3990c0f1b3c303c6a90c0f05dc303445d88ba23623cec2270f3b13f4509427d850a09f613e87f28ea31c643a8c42b156d173e0d885cf8ea2069a2d7c38d07a1161e2c38ab286330c642d7c877079510ee2e7843b921a1f7a1f3c5cf07cf24341f34379921a10ea00ac01506f1106600a879c803f16bc00f435d8b5e0d721bdccb106f50cee19d84188b8f16bc2e3443d921a10f22b6c5cf0ad9102665884088fd7173c446443f8b9e10fa3f4c90d112510e64868438867f16bc19fccb1067d0d062d7834199620d023ccccb119751cd66588cbc805700ac66b42ad8f320ab63d082ad95760ab600882ac8a030e04280c83b0709096639a825984be096620e8259881e096628082599562096627e8259813209663c2825984b21fa6101875182d21d4604183368e6b096c39ac7350ea310ac55b473581e21cd627e873591a61cd62838735844e1cd6214873588561cd656187358ea21af2280c50115650e161c287358706299a280c0f10a03096c280c7350a03089c280c7e90a0313f4280c42b0a032adc280c5a30a031af4280c66f0a0307dc280c09d0a0307fc280c6750a030acc280c27f0a031a24280c5010fd710a43f5cac30fd723243f5c6630fd705cc3f5c6410fd71f843f5c7eb126f0f2c49bc3cd126f119449bc58b126f1d1449bc80915991fa607887e984b61fa634487e988561fa655b87e98e6a1fa628087e9844e1fa639187e98fba1fa63f48937855624de2148937958624de464893782e624de49b8939958a24e62e98939879624e61c289398706299a49bc0750c2d1cd612d873581e21cd6113873588561cd655b873591a61cd2483c907094124d60e78935838624d636b8935957224d64f2893384da1dc2498c99d1263267c0d3492f850a24be566892f8f6624be3d5892f957224be2768aba8b532b0c2d4c7ff0b5124a60d38929835e24a6014892981122b3a43ac87110eb21d425045cd956e173602185cc924f22cc493c9ed08911bf618b86fc871301c41c4c3890c352496272892593ca126a41bc83f106f20dc56848df959a237e4f288de88c7061c231490f8b3e247a44bc479112f104c25448459c3e21164228e1c89132acc244c5a309111ce63fd88968dfb10ac2504407945a29aa039c6fd00e5073e0e784078e722aea00ac02b002b101c00accdd002b336c00ac015121f330c487cb1119890cee2d7833b98d60cea47dce2f11f723ec718490d9ce624361b18e748b9f3b442e7c1591d9d00ae0158cb08b5f2acc2d7cbb10b5f2ebc2d7c5cf0b5f16bc55b401599aa005215cc2b9121b203456148fd8cbe080246bc6611561234e38c82a691470824451c2070b050aae23282ab934e0aae56282ab8556228e11388a382b2228e18b84a090fb01dc30d48318b5a187239acab70e6b168c39a42ab88ca0aae4d382ab958a0aae05782ab84b60aae55982ab90620aae0ac82ab854e0aae15982ab855621f6215887d862e1282418c86d1063100450947358cd21af20efc09d03bf077c1cd417182de05c657681708de7216c379c6bf0de723f450d46df8f561fe2359c9e510f11196057846584b6119623286b396da1ace56286b380ea069a329c8c30ca7233c1174579985e15e60518c30819f033c56245078cd2141e37988308583379c160c2c11bd1090e1218aba814b2d6c53640a1814202960528332819f01c406740258c36009601280d4884f1e9c3fc40f581ea2b3215ac4270569127e04c81f6860701d4181c5ad06072b0c181c5a306050c86028821e8617232450a430395620c0e04c83038b5e0c0e2d182fb95620bee15b802085cf0bec173cb2105f906d62c481b5836a160a057c0af05cf096c435422f862608be1c083ca815f02bc117cab3045f096c117c9ab045f269c117cac5045f08bc173c2a705cf0acc173c2ab05cf10ac173c31709410aae4d382ab958a0aae4d582ab96b60aae55b82ab8e320aae2bc82ab862e0aae49182ab89420aae56182ab844e194a117cab3045f02bc117c9ab045f269c117cac5045f08bc155c31705571284155c227142509ee1b188cc845f230c117c8cf119902be12d80af815e0aca0e4c383080106fe3a581bf91ae1292057cab3015f)) (q (ReplayFast.packedGroup 6 0x2fe55d80bf80da02fe46480bf8c8202fe55a80bf8c8602fe55380bf934e02fe0cb80bf958a02fe1c080bf817e06ee33081bb956205d61288720817f269c05fcac5017f0c5c05fcab5017f0e0405fc9ab017f2aec05fc251017f02fc0bac07701cd02fe55d80bf958a02fe05f8175956205d655a817584a205d62d2817580ea05d655a81758c3605d626c82f8817f2ad405fc099017f01c44cb40bd80da02f646480bd8c8202f655a80bd8c8602f655380bd8f4602f651280bd8f5602f653780bd94da02f64d280bd933a02f64d580bd932202f64d380bd90da02f656280bd862e02f60cb80bd85a602f636580bd817a02fe0e980bf8f6a02fe4c280bf837602fe3c480bf8fc602fe55c80bf83de02fe14880bf855602fe1ec80bf8e3202fe37a80bf8dfa02fe50980bf932a02fe11380bf866a02fe25380bf840e02fe10480bf8b0a02fe18080bf80e202fe0b780bf82ea02fe17c80bf85861a8a05ec7a3017b2a9c05eca25017b29bc05ec7ab017b2ad405ec0bd017f10f41ec40bd954e02f63d180bd944a02f653680bd90da02f653780bd919202f60cb80bd934e02f656280bd956a02f612880bd8e4202f655880bd8b4a02f63d580bd8dc602f637780bd8dea02f605e80bf914602fa05ecab5017b1cbc05ec75b017b1e4405ec09d017b02f406a41979322065e3bc801b8576006a05fc7a3017f2a9c05fca25017f29bc05fc99d017f269c05fcac5017f0c5c05fc9ab017f232405fc0bf032f1e7425040bf954e02fe3d180bf944a02fe53780bf956a02fe12880bf934a02fa067c227019f1d4450a40bf8e3e02fe4d380bf958a02fe18b80bf8dc602fe4d580bf8e3202fe55b80bf8f5602fe51280bf954e02fe3d180bf8daa02fe25280bf89b602fe21080bf8aba02fe1bf80bf8e0602fe4c480bf842a02fe47f80bf90be02fe49a81ba80db190c036c22f00db233c036cac300db0d84036c35300db0d64036c06d017f2b3405fc0cf017f2ad405fcaa7017f1e8c05fc385017f29bc05fca19017f227c05fc705017f279405fcabb017f2ae405fc6b1017f1d0c05fc1c3017f094405fc197047d02d605a80be876329bc1d8ca751431033e11780cf9586033e4ce80cf9356033e4d380cf958a033e32180cf86a6033e03680cf959a033e55a80cf8702033e4aa80cf8f46033e55380cf956a033e4d380cf958a033e15580cf87b2033e3d580cf9576033e03a874280db2b0c036c64100db08bc036cb2500db2ad4036c64300db235c036c9a500db2674036c9ab00db2644036c9a700db2b14036c38100db165c036c2cb00db033c036cab100db2554036c06d07632ad41d8c09707632adc1d8c5a3076319a41d8c6c5076312941d8c07507630ec4479c4f711e71544479c55b11e723cc06b49558e3225560368ab691af2ad446bcaa711af1e8c46bc38511af190446bc64311af08bc46bc8cf11af2b0c46bc36111af2c9446bc9b111af2a9c46bc7a311af29bc46bc23111af284c46bc22711af255446bca2b11af0ce446bc50911af2c9446bcab511af1e8c46bc9b511af01dc46bc9b711af1bfc46bc06f11ad26de0d286d4936b2c944dacab5136b09940734955844e255655a895592a625564aa89b584ca039a4d9cab5136725544d9c3d91367096c07348fb888a23ee3f588fb9ca6110e4438443888623ee47d8e2093632ad44d8caa713631e8c4d8c38513632b0c4d8cabb1363038c16549af956a26be13283d2845f2b0c117c641045f190c117c22f135f2b144cc4933957224ce20389338f0224ca4d6ca2b067126a638c89a9894626862178ab6933f2ae44cfc7a7133f09b43ba440791d6101a30ac60f0c2b18542c64999934e266655a8999954e26663d18999870a266618e83ca932f035c4cbcb050c3526564f18995916628624c9cb130dfd2636136876c83f707fc0fdcb0303f508be561822f8c8208be55a822f8c8608ba4c4c397131107e60fc8ab893130e444c4c2151313000c1994743956a1d0e1288742930b2aec4c2ca250f191f363e68514837b1d6c0dec58d037b26140dec1bd131307bc4c4ca1313131de44c4c8bd131329bc4c3ca23066926162c189858b1a261616a898583de260a390c72115690ade55882b780e20ade02182b7856e261604c80208ed7043c3b549838ef2260e19c8983944229ba4c0c2510d3d178655685e092ff1184250405180a20cca4bec77312fb08e43ba497b82be25ee0ae849a9293230c55948db864a0f2a2ccc1f70b3312dc2ccc59911b7080446dc54311b725243df489f952e1f42155c99d0557236c155456d90da0f4a21ec99d05550de644f83799c4e0de644483799caa0de67118379910e0de67298379887a0de6710837988820de6728837986f215b62b6897b9d4a25ee2dd8438887f3a8421fc43f1db524ee20a87988f6b1ed455d46d3956a1b4e12d86d381e224ea2eeccf70bbb1b4c67a4249849217723f5ce550fd710f43f5c7e90fd5236e55388db8d122ad23dac7b506710aa64d382a9958a0aa64ce82a993560aa646d82a992ea0aa655282a995220aa655382a9894a0aa656682a9956a0aa607882a989b60aa62ad82a892f322ac4bcc8b5066925de4648ab292e32ae44b8c47112e12576124895c92eb26744bacab512eb03c41554973808a19aa4b8c59f12e31a8c4b8c1c5078d236e4d388db862e) (q (ReplayFast.packedGroup 6 0x29b4025c17500971de4025c86d00972b14025c23100970794025c0710097012c0f0c05b01ad075632f81d5800a075655381d58f46075614681d5945a075651481d594ce075655d81d589c2075615d81d5934e075611881d5943e075656281d593d607560f281d583aa2ae20ecc00503b3006c0eccacd03b301b40ecc8c903b319040eccab503b3190c0eccaa703b31e8c0ecc1d903c32ae40f0c7a703c32aec0f0c25103c307840f3c1cd03cf081c0f3c28d03cf299c0f3c9a703cd081e0028207956a081e55382078f46081e537820782ea079e56281e78376079e0f281e79562079e118868e83c32aec0f0cab503c32a9c0f0c7a303c307840f3c20703f5078655d81e184a2078614281e1954e07863d181e18e0a078614681e18c8a078653381e183c207ea0eccacd03b30a140eccab503b32a9c0ecc7a303b3079c0ecc1d904132aec104c25104132604104c20704131c14104c28d04131914104ca6703c302cc0f0c9a703c32b140f0c8cd03c30c5c0f0c1e109b5081e55a820794da081e0ba820790da081e562820781c6081e46682078b2e078607d86ce83b31e8c0eccaa703b3079c0ecc00503b32ad40ecca2d03b329bc0ecca6d03b305d40ecc99103b31b9c0ecc86d03b30a440eccac503b323340ecc31703b30ecc0ecc1d903c309440f0c98103c303ec19541d9919207660f081d98f0e076627f81d983b2081e15d8a1283cf073c0f3c1c303cf2aec0f3ca2d03cf29bc0f3ca6d03cf1b9c0f3c2910f0d079624b88cc83c32ad40fd41d392ca074e2a781d39ca61faa0ddcab503770e043904175934e05d64758a6a817f026405fcab1017f17241ed40bd889e1bf200dc0bd0037365c00dcabb003701b400dc8c90037190400dcab50037190c00dc63d003718fc00dcaa700371e8c00dc0bf003729bc00dc3850037299c00dc28d0037288400dc17500371f9c00dc71300371c7c00dc71900371f3c00dcdc70037006c0ddc1d303770aec0ddc251037706ec0f0cab903c327940f0ca1903c3201c0f0c1bd03c3183c0f0c26d03c323d40f0cac503c30c5c0f0c72103c3079407341bd957206f64f281bd88ce07e20ddcab503770e140ddca6f037728840ddc2bb037709440ddc36d037732340ddc33b03771cd40ddc02b037731ac0ddc11b0377171c0ddc405037710540ddc7990377334c0ddccef037733740ddcce9037734240ddc94d037725640ddc62d0377340c0ddc3fb0377089c0ddc4190377153c0ddcab703773b840ddca6703770a340ddc8c903773a7c0ddc5c103773c0c0ddc14b037733340ddcce5037733fc0ddc3f70377354c0ddc8990377353c0ddcd6b0377102c0ddc1e703772ac40ddc3ef037720340ddc5a5037720740ddc1bb037b07840dec91b037b09840decef7037b28640dec3b1037b38c40dec1e5037b27940deca7b037b29dc0deced9037b1d0c0dec61b037b35cc0dec891037b3a4c0dec0e1037b03940dec817037b200c0dec579037b31140dec403037b223c0dec33f037b0d040dec883037b0fd40decdf1037b35340dec207037b359c0decd63037b380c0dec813037b20440dec885037b207c0dec3fd037b22040dec357037b37bc0decded037b37fc0dece17037b222c0dec43b037b09e40dec52d037b35640dec6f70379081e6fb82078e3a081e41282078b860e6a0ddcab503770e140ddc34b037706ec4ca41e7956a079e1c289ae83772ad40ddc2510377201c0ddc1bb03cf1d0c0f3cab103cf07940f3c09d03cf17ac0f3c6d903cf12dc3fa41e5846e2ac20f0c8c903c3201c0f0c1bb03c3246c0f0cac503c30c5c4bf41d38e32074e46481d3954e074e50f81d39426074e4f181d393ca074e3a881d39572074e45681d39192074e55a81d384a2074e40381d38376074e55881d384c2074e0b981d381ce074e03b81d39146074e33681d3900204f20ddc1c303772ad40ddc25103772adc0ddc0990377186c0ddc025037703540ddc203037705bc0ddc069037702b40ddc4ff03771a0c0ddc3110795006e464801b956a006e553801b8f46006e00d81bb956206ee0dd81d3943e074e4f081d393ca074e27081d39572074e0e181d384a2074e04c820083772ad40ddc2bb037709440ddc09903771c840ddcac5037723d40ddc93511f9065e4588ab882eb1e8c0bacaa702eb02fc0baca6f02eb28840baca6702eb19040bacab502eb0e140bac0bd02eb2aec0bac06d02eb23240bac64302eb05d40cbcac5032f065c0ddc01b03772ac40ddc25107a5065e47a81979442065e14681978e0a065e55381978f46065e55a8197870a065e55d81979192065e3218197832e06ee50f81bb857606ee55d81bb956a06ee32181bb954e06ee3d181bb84a206ee49a81bb8e0206ee37f81bb932606ee0f081bb83ca06ee0f381bb935e06ee12281bb8c2a06ee49781bb89da1dd20cbc9e5032f29e40cbcab9032f25741ec4175954e05d63d1817594de05d655d8175919205d60ba8197832e06ee50f81bb93ca06ee53c81bb957206ee4ae83d8832f2aec0cbcab5032f09440cbc705032f2a9c0cbc7a3032f0e140cbc227032f25840cbc317032f26cc0cbc92f032f1b5c0cbc245032f264c0cbc07701cd05d63d18175954e05d65378175944205d655a8175870a05d64648175803605d60ba8ab08037198400dc67d0037006c4c140bf817a) (ReplayFast.packedGroup 6 0x12c01dc06d00772ad401dc64300772a9c01dc7a300770f6401dc25b007700ec034c32500d30c44034c31700d30c74034c32300d32b14034c06903e309640f8c22f03e323440f8c0f303e305bc0f8c01303e30a0c0f8c28103e32b3c0f8c29103e307c4169c67705a70e14169cab105a702640124291956a0a4627f8291870a0a462d782918a1e0092117c669045f199c117c507045f2ac4117c4ff045f0264117c385045f16bc2cc40698c8201a6321806980da01a600d8069809601a60718069807601a618b8069958a01a618e8069864a01a655a80698f4601a6553806987b201a612d8069959a01a6034822f911a08be1ec822f84b608be464822f8aaa08be079822f957208be13b822f957608be0f8822f8f3a08be533822f94de08be50c822f942608be0b7822f91ea08be23d822f93da08be4ac822f8d321b320f8c25b03e323240f8c49f03e307dc0f8cab103e302740f8c1f1045f1ffc28f403b956a00ee3d1803b954e00ee566803b870a00ee3d1803b954e00ee01d822f956a08be464822f879e08be1ec822f84b608be509822f844208be113822f927a03ca034cab500d32a9c034c7a300d319dc034c38500d30f4c558403b956a00ee1ec803b84b600ee12c803b820e00ee04b803b92a200ee33b803b8cce00ee1c2803b956200ee55b803b81e600ee0b7803b91a200ee1e7803b81ce00ee06a803b804a00ee034803b80f200ee046803b807608261cc8ace820f2504083c761020f0f2c083c3cf020f0e3424b4017802e16aa071c64101c7006c071c63d01c7190c071c06d01c7012c071c7cf01c7038c0834207873a03aa0f8c09d03e302640f8cab103e316940f8cb4b03e31ffc0f8c13d03e313a40f8c83303cf06dc39641e5868607965b4882c83c32ad40f0c38103c309940ea4107956a041e55381078f46041e537810784ca041a0ecc05b0641041e3828107954e041e3d18107956a041e1c28107959a041e14281079192041e08381d98f4e076651581d9957207661e981d99562076633081d98cee076615d81d99426076632881d988fe07660ea81d9871a07663a281d98b322b12083c705020f2a9c083c7a3020f2ad4083c385020f2b34083c285020f2324083cabb020f0f4c083cab1020f1984083c677020f1b94083c709020f0764083c2bb020f041c0f0ca1303c3287c0f0cab903c313940f0c69f03c312d407a41d98012076619681d983aa076656281d98fa6076619281d990e2076607381d9866207660d281d9884221d20eacab503ab01d446241078cc2041e33e81078576041e4b7833881c72b34071c28501c72ad4071caa701c71e8c071ca6701c729bc071c38501c71c14071c26501c705cc071c77f01c707c4071c32f01c72aec071c3ed01c7038c083c52b020f041c0eac7c50f8505ce55a8173870a05ce37f81738b7e05ce38081738e8a05ce2cb8ac4820f03e4083cab5020f2a9c083c7a3020f29bc083c385020f041c0b9c94d02e705d40b9cac502e705cc0ddc9af156105ce2d28173935e05ca0bacab502eb01d446241738e0205ce3ff81738dfe05ce2c48173865e0bb2083c7a3020f2a9c083ca6f020f1c14083cab5020f0e14083ca67020f2324083ca13020f287c083c7ed020f0e34083c1e5020f125c083c56d020f2b14083c3cb020f2664083c173156103e64ac80f991ba03e63fe80f9900a03e656280f983762ac205fc5ad100d025655880958b4a02fa025c01b009701b4025c64300971904025caa700971e8c025c04b012b025407cc17501f32ad407ccac501f30e0407ccacd01f3165c07ccab501f31d1407ccac501f30e0407cc07501f3099430d4095959a02561428095800a02565538095919202563d18095851a02565168095957602565338095956a025612880958e0a02565668095954e02564ce8095935602564d38095958a02564668095862e02561c08095820e02560718095865602560f2809581f6025607c80958462025650980958ef202561138095868e16ca025c06d0097012c04ac7e3012b232404acab5012b190c04acaa7012b1e8c04ac09503ab05d40eacac503ab07540ecc99d03b30c5c0ecc9ab03b32a9c0ecc7a303b310f40ecc3d903b31b540ecc6fd03b3089c2c741d58f4607565538a6e812b001404ac06d012b232404ac641012b2ad404ac643012b2a9c04ac7a3012b0a3404aca2d012b2aec04ac09503ab26ac0eac9a703ab2b140eac38103ab0c5c0eac0af03ab038c0eac3d903ab07944724095851a025655380958f46299a025c04b012b2a9c04ac7a3012b075404ac09503b31e8c0eccaa714dd075614681d594ce0256377809592ea0f62025c0050097006c025cacd009701b4025c8c900971904025cab50097190c025caa700971e8c025c1d9009719dc025c65f00972ac4025c04b012b02540eac28d03ab28b40eaca2903ab299c0eacabb03ab13840eac9a703ab08c40eacac503ab23340eac35503ab0d6c0eac38103ab01c40eac09b03ab1ac406b4095850a025600280959192025655a8095954e02563d1809594de0256536809582ea02564c880958ef202564368095958a025615d8095846202560f28095919a02560388095943e025627c8095812a075606b81d593d60c82025c67700972ac4025c65f00970014025cab500972a9c025c7a300970754025ca6f0097)))) (q (q (ReplayFast.packedGroup 6 0x4dc087c645021f043c233c7b308cf1fe4233c71908cf1754233c0c31569043e317810f88ce043e32a872080a3045c028c10f00a1119e5668467848a119e55d846782f2119a09bc3f5026f1fcc09bc36d026f1ecc09bcabb026f091409bc4d1026f1c8409bc45f026f04dc48f47af89661ebe3d787b592ee0d023d7c7af0f6b05bc3dac79d0f6b232455947af92ee1ebe25987af8f421ebe31787af82ae1ebe29a87af96321ebe0f687af897a1ebe50c87af924a1ebe23187af848a1ebe1b687af81e22ad2377c3c70ddf05bc377c4e50ddf089c50d462f8dc618be377862e8f332adc3ccc6a302e11e4e398875a8eb3284c3acc0490eb11e4602481668f130acc3f940a9943202a627280a88f0f230c3c3c36307a11de60ca823e8e730e4c1e84735818608fa396c9e50e5b2a7450c428b85161cb6142872d95721cb63e08acc81532ae4054c0a9043d1c4658c871183da1c4625e871194261c464b1871194321c4627287118f3a1c46388872d8f3e1cb63c9872d8e421cb64f2872d8e260f1a390cabb0e432b34390c5130e3b1c2407a47138f161c4e22f871388c612a2388c7110e2711d455a471188de1c4658c82b28a232adc288c0430a211bf643686fd87021bf61c186fd8a7a2b1237bc2270def13bc37bc91909551bd655986f591921a52377c2a50ddf055c377ca9d0ddf19fc377c6e30ddf2aec377c7c10ddf0a2c55c46e787062ad230ac615027d1b964598ab28dc7055c371c2a50fe50c86559832191860c820aac72302ab214c0aac96302ab19d40aac1550d851b364648ab28d8b2aac362c8f114d507960f28ac28d3717c439c4207815a081e07682068d33169c34cc5b10d332ac434cc04315851a3e38285628cdb169c336c5eb0c4d0b4616881f08cd301d430b46578b3e195e07a8657821a158a324c7230c932adc324c51f0c931a8c324c1490c93211c324c54d0c93114c324c4d30c932aec324c7ab0c932b34324c28509350b9e3d182e7933a29ba0c9cac5032705a40c9c19305cd190e1b086439586190e2d68ab28c7b116431ec59f0c7b2cbc254462d956618b613686228c2b002434c45f78d4617de09f87728bc31d440b3421b84da086a2e1caab08dd17060b785c192262ae22d9ca9f0b6719fc2d9cabb0b3313440d84191848e06460c886448b1321fc2c4c6a30b0b173c1e345799c1615e64808e088adf09b42b7cab90adf18142b7c6a3044515b638f856d80ea069a168cabb05a30b442aeca2b1229130626083348a9f1d843a1451b956e146e2d2851b8b4e146e56185118866059a0abc1571565065e28881978a361eda0a8c151032f05240cb425d84ba0a9a2a3c513122915160458544831f025c0c74269964a09a2015c02b19dd14be0158cec86770cec39a41578c86055e2a38abc829b05240ab414582c2051201cc5190071018e031814c8a57168c55942ad84aa0ab2292c7b30d35147e39188228a2f1c7c4aa424984922af2287c67112bd141e38f89a889f3178455e438987122ad226dc26b10cd077e04c81de838301bc0e044d9916a19221fbc67107ed05c60b88ab6814b0294538446788be243a227c5170a81075e0eb8244888b279450f43c5844e0f164b183c4887b1c1453842899c1a0a2670782898512382a21dc7ab05d510562b18415963615a21fac3f515790fde4d183f78ffa257a1fac72308dd0fbe15c83ef8f5e2b121f6c58715850ec635483b087b718ac1edc12b034d0f4e29a83d38e0a29ba1d8c4a1076314ec1d8c46107631c44533439b957a0e6e320836d957a0db63d387f2868325ac509433f89ca0cfe382833f94f20baa195cabd0657190423743218c821872176c43d08c90bae56682eb850a11fa148cabd05231ecc3f942379a8608de0e78d4482eb25f40bac5250ee905ce5378173851a299a079c9a701e723ac53340e3932e2ad2036c4e500db13e450c404b8576287a00dc6410037006c025c6430097269c025c1e1158900ee14986d48037012c00dc01b00772b3401dc06d0077232401dc64100772ad401dc643007718f401dc63f00772a9c01dc7a30077038c01dc03b01e71f8c079c0f302e71c4c0b9c71902e705cc0bacac502eb02540bac38502eb0a440bac29302eb059c0bac5b102eb05d411bcab5046f025411bc8c9046f099411bc6f7046f26bc11bc61b046f2ac411bc1a5046f08dc175c7ff05d70984175c87505d720ac175c83305d71624175c2bb05d7203c2b742d393d20cd2149c22705271d445094291885e0a464cc829185d6059a0bacab502eb29bc0bac38502eb28ac0bac32d02eb2aec0bac25102eb186c0bac1a502eb21d421841738c8205ce32181e0824304840b9c42108b103e623880f9889e1292079cab501e72a9c079c7a301e70f64079c25b01e71554079c0f301f309dc07ccabb01f303e40b9cac502e70e040ba40f9957203e655a80f987b203e612d80f981f205ce533817394de05ce0b9829191ea0a46284829193d624ca04ac099012900ee378803a85133824144c9010a5d074e71281d3888a074e22181d285031394140c26d050308e4140cab905030cd4140c1c305030a242fb406980d20a061888ace84b32b3412cc39d04b30a4c23f422f89861b3a0f8cab903e31a644cf4069894601a61e78069890601a624086568077190401dc01b00772b3401dc0e30077) (ReplayFast.packedGroup 6 0x279401acacd006b00d4034c7a700d30a14034c24500d32494034c46300d301a40bac8c9156501a63ce8069868205ba01ac269006b12cc01ac10d006b2b0c01ac911006b00d4034c53500d31e84034cb1900d307d4034c4bd00d3084c034c85500d3284c034c79d00d30d04034c95900d301a455941398b9604e622f805280d32adc034c85500d32794034cacd00d327ac034c13900d3059c034c16f00d3004c034c08d00d305d4034c64100d32ad4034c29500d30e0c034c03100d30354034c02500d301e40344139956e04e64f28139959a04e627281398f1204e623f8139924a04e607a8139890204e655a8139873a04e61d6813982720a52109c269042712cc109c10d04272b0c109c91104272794109cacd042727ac109c4e5042700d4109c53504271e84109cb19042707d4109c4bd04272acc109c88d04272324109cab70427284c109c79d04272564109c21305631e24158c47f05632494158c0f505631204158cab505630e74158c29505630e0c09cc167027305bc09cc0310273009409c4213956e084e0b3821382de084e0098213811a084e0ba82138c82084e55a8213852a084e1c182138062084e1e8821381aa084e012821380f608220bac21302eb18540bac7f302eb09dc0bac71302eb2aec0bac72702eb14240bac69502eb24540bac78f02eb17c40bac2b102e90bd62408ace84d30434134cac304d312cc134c2211565043e55a810f8706043e06a810f80a20f42086cab5021b043c086c4bd021b0434134cab704d305c4134c4630f210436087810d821a09a629a82698f4209a658c826983da09a625f8269897a09a613482f58f9e0bd63d982f58f4e0bd649782f595760bd632282f58d620bd61f084d0853f253c2ed4269821a09a601a8269896609a60fa8269897e09a658c82698f4209a60878269956609a63208269863a09a61c18269839209a606a82698e9209a61d9826986ea09a6118826985ea09a655d82698e4e09a632c878e821f0434087c035021f1e84087c4b3021f2c64087c1ed021f12fc087c1f5021f12f4087c10f04d32ad4134cab304d31904134c31d04d30e0c134c1c904d30354134c74904d30ecc134c73d04d30dd4134ca1304d31cb4134c72704d31e9c134c78f04d3166c134cacd04d30cbc134c269053f117c37b42698bde2ada0c2c7190f1504de55a8137863a04de1c1813787ae04de02880d4821f14d4087c7a1021f2c64087c1ed021f2ad4087c137021f043c0c2c18507b1043e086810f806a043e259810f9632043e0fa810f897a043e559810f8c82043a09bc10d026f2acc09bc13704d31904134c383086906163d38185925e091209bc035026f043409bc4b3026f2acc09bc1f5026f2c6409bc641026f2ad409bc383026f035409bc7a1026f07b409bc4bf026f0d8c09bc269026f0d4c09bc70f026f1e7409bc963026f1cf409bc375026f059c09bcab7026f1c9c09bc7a7026f1e3c09bc59b026f010c09bc32f026f2ac409bc595026f17ac304410f956a043e391810f8e3e043e55b810f82e2043e0d7810f8362043e229810f8a72043e0cd810f81aa043e012810f80f6043e035810f8fb2043e186810f8732043e1e5810f959a043e1b1872c821b2acc086c7a1021b043c086c1ed021b2c64086c535021b00d4086c10d026f04dc0c2c27f030b1fe40c2c78b030b1c640c2c467030b1b9c2004137848a04de3d38788821b043c086c035021b1e84086c4b3021b12f4086c10d026f118c09bc137030b05c40c2c719030b17540c2cab3030b177c0c2c185053f072455a41859426061650c81858d6a061635781858c5206163b1875a826f043c09bc035026f1e8409bcb19026f1fe409bc27f05650436087810d8a6a04363d0810d963204360f6810d897e043609b810d830a04363fc810d84fe04363d9810d8f4e0436322810d9576043624d810d8ac60436086829f8d622ad20c2c171030b1c8c30341378f4204de25e813783ea04de58c81378a6a04de01a8137821e04de09b81858ff2061615981858abe061630381858e46061639281858e2e061655b818588ce06164a48185956606160c2829f8a720a7e0ca861a830b22f40c2c363030b084c0c2c1a7030b01dc0c2c029030b1ebc0c2c787030b0f2c0c2c07d030b0c340c2c313030b0c7c0c2c011030b24a40c2c7d9030b2b140c2cabb030b053c0c2c185053f266c14fc727053f1dd414fc29f0f1d1ebe1c18ab48f2310bc3c8c31d0f23117c256460788be247a2afc31d0a0d04de13f81378f6604de3d38137957604de4bd84d0821f14d4087c7a1021f2c64087c1ed021f12f4087c7f3021f0db4087c7b3021f2aec087c28b021f0914087c137021f05c4087c97b09a100d629a80358f4200d658c803583da00d625f8035897a00d60ab80358c5e00d63d78035958600d60878035956e00d60b880358f2200d655d8035848a00d62318035885e00d60b38035806a157e01f855f89a2157e0af855f8f6a157e3f9855f8522157e303855e8f6b03c455a47918f421e463d387918d422ad2233cab708cf1e743c8410f8f5e043e561810f8966043e3d0810f8a6a043e58c810f83da043e25e810f82ae043e317810f826e043e08784678e4e119e3d384678ff2119e38c84678baa119e22f8467956a119e43084678eb6119e2ef8ab2821f055c087c62f021f)) (q (ReplayFast.packedGroup 6 0x7561c081d488731fa421cc439087f3a8c21f456b817615ae367856b866615ae266847e89cf2adc273c96709cf1c6c273c66709cd151e320854791820efa29cc09f106912b63cb8aba849f070c12744a7889a129e22b833688cf393c233c3251c99093e12781fe884f0a9c213c2b3084f1c64213c27f0ff10f863ce86a887af1e5421343ad839608021c4c66915890dd639187f8865f1bec19a431b94ce0c6e18d8a6c863f2af418fc7f3063f0db418fc7ad078d0c3e337830f8bd21e4a09aca6d026b2db4537403996c600e641c8039957600e61458038824f04d4093c1a7024f049c31542fb8b622aca16acdfb05ab221c16ace131c450ac61ed816e84d31eac31c4223957a088e54b867e842f2aac53342138e3e084e3cf87f8841f2ad4107c01d041f2af4107c0f1041d043e55e810f8332043e157810f9572043e13b810f821e2b32107c01d041f2c641534185914a0bea0bac4d70a8d043e54d86b2821b2acc086c8b3021b188c086c239089101a645f8ac280c32a9401ac8c314250076553801c8067001c559403186c600c61ea8031863a00c6561803191922aca00ec4b3003b01a400ec01d0063284c018c45f07c5007655b801d89660076034801d846200763ce801d9426007601a801d957200763d0801d963200760fa801d897a00760b3801d82de0076351801d8012007600e8031958600c62338031808600c65598031956200c634c80318bd600c642e80318eb600c655a8031852a00c603b80318b0600c62c6803185aa1f5a00ecab7003b00d400ecab9003b12f400ec4b3003b01a400ec79d003b05bc00ec167003b0074018ca190063284c018c7a100632c64018c1ed006312fc018c1f500632584018c03300631a8c018c44d00630524018cab300631a64018c03100c3161c030c6f500c309f4030c61f00c3068c030cab100c317c4030cacd00c308e4030c38900c32ad4030c33500c32b14030c57300bb288c1644031956a00c614a8031870600c6018805d89420176012805d81aa0176188805d80f21a0a019cab700672ae4019c16f00671a8c019c44d0067059c019c4e50067087c019cab3006700cc02ecab500bb0e0c02ec29500bb128402ec02500bb035402ec03100bb0c4402ec0610d050076259801d80d2007650c801d89ca00763ce801d806a007655c801d8f4200760f6801d897e00760ab801d8c5e007610f801d803a017655b805d88ce01760b3805d958600ce55980338dea00ce34c80338be200ce302861e803b07b400ec4b3003b01a400eca19003b139400ec035003b1e8400ec62f003b0f1c00ec21f003b0074019c05d00671e74019ca1300672c64019c4bd0067258c019c34100672b0c019c10d0067117c019c1af0067069c019c463006700a4019c087006700cc087c4a7021f0c3c567410d896604363d0810d8c5e04360ab810d80d2043638c871080d301a4086c035021b1e84086c4b3021b2c64086c1ed021b12fc086c1f5021b12f4086cab3021b05d4086c10d021f043c0c2c185041f1c8c107c4751569061611081859586061655c81858dde061610b8185956a0616350818588ea061638f8648821f2acc087c8c3021f0d8c0874175896605d60348175844205d65618175806a05d655c81758a6a05d63d08175963205d60f68175897a05d618e8175821a05d61118175843e05d627281758caa05d650d817591aa05d655b8175844e05d64a381758d4605d60048175889a05d619c81758b9a05d62568175956205d623181758bd605d63048244821b12cc086c069021b0884086cac3021b230c086c31d021b0d8c086c7a102e901a63d0806980d20436559810d919204361b1810d91860436561810d863a043608681758c5e05d63d783ca821b00d4086cab9021b12cc086c1ed021b12f4086c21f021b1394086ca1b021b089c086c921021b04340bac44d0f31043622f83e280d31e84034c069021b18bc086c10d156504de209816e821b2c64086c4bf021b07d4086c8c9021b0d8c086c137158501a601a8069957201a6259806983da01a6034810d89ca043610b810d94360436377810d88be0f8a034c1ed00d300d4034c3c700d301a4086cacd021b14d4086c7a1021b2c64086c4bf021b07d4086c4bd021b04340bac24502eb19140bac46302eb01440bacab302eb23240bac36302eb230c0bacac302eb0c740bac91f02eb14e41ea410d8f560436559810d842604363508ab480d300d4034cab900d314d4034c7a100d32c64034c1ed00d312fc034c1f500d312f4034c069021b04340bac175030b2acc0c2c20f030b09a40c2c8c9030b2b0c0c2c213030b055c0c2cab5030b11d40c2c0f1030b19fc0c2c49b030b11c40c2c463030b06143cc4269848a09a6322826988c609a6028856a8427230c109c363021d05d610f81758c5e05d6559817583922ad2086c035021b2ae4086c4b3021b1394086c651021b2444086c227021b2b0c086c175156501a601a8069957201a63d08069963201a60f68069897e01a60fa806980d20436561810d821a084e3288213844e084e559817586c605d64618175863a05d64908175894605d629c83dc821b2ae4086c3c7021b0874086c62f021b09f4086cab3021b0d8c086c641021d01a64648ab2806b14d401ac4b3006b2c6401ac1ed006b12f401ac10d006b2b0c01ac911006b) (q (ReplayFast.packedGroup 6 0x1a4c092c1250deb177c37acab70deb059c37ac5830deb180437ac6f51571160e0218583808a160e56185838d16187a092c1250b07116c0d341258e22049609285828ddf1d3c377c1350ddf1bac377c5e70ddf17c4377ca7f0ddf288c377c6a10ddf0cd4377c34b12851bae55e86eb8e9e1bae2f886eb8bce1bae56686eb952e1bae37586ee8def1bdc06c471189a206c237bcb0901a1177e04e85df8bbe1bde31c861a8deb2aec37ac1c30deb090c37ac4b704051bbe3a786ef8bce1bbe2f886ef957a1bbe56686ef952e1bbe09a86ef8bd61bbe55886ef944a1bbe55d86ef94461bbe19a86ef8dde1bd61c286f586961bd604e86f580de1bd628186f581a21bd635086f58d621bd636b86f5896e080a377c1590ddf269c377c06f034d1bae4ca86eb930e04d2373c1590dcf269c31dc06f034d119e516846791d629a2098c2650263119c098c1310c772aa431dc0f1054d119e098846781e2119e3a784678a061402098c13108cf2af4233c69308cf1d3c233caa908cf1b8c233c5030a01112e4f987708573258c0304131857204c61c181318262112e225850282631d3c098c13108cf0ae4233c38308cf17ac233cab108cf098c233c06f08cf140c233cabd08cf11dc233c5370c750ae609882b98e0a0ae64cd82b995460ae637582b994de0ae63d082b9957a0ae6078850285130ae414442e585ca24ea1bcc46706f10dbe172836e80170ae4005434f85720d3a21bc2b9103908de11b8436802b0054373c23711351abe11b8d4c8cfb0ae46f6466188ce3942015c02b1a0d0cee19d8cd28b6700ac6844579846e353a293c2371aa10cf615c8dee863f0ae46f8430b88ce394a158c4671ca90abe19d8cd08267006c27c4131856204c61318131855e04c655481318bbe04c62938131856204c615781318bd604c655881318be204c62f38131813a04c614a81318f4204c61fa813188de04c627c81318c7604c62348131836204c619e8131826204ce26881338ae604ce2e78133957604ce28f813382de04ce18f8133958604ce113813389ca0c2a098c97b026305bc098c131026704cc24d45278bbe149e15885278706149e15785278bd6149e5588527813a149e14a85278c36149e068852781de149e07685278e9e149e23a85278d42149e1fa85278e3e149e31d8527956e149e234852788a6149e0d88527805a149e2bc8527959a149e29385b3957616ce05d85b3816616ce0bc85b389a216ce2b585b3892e16ce47c85b3899616ce258850c8af30fd42bcc2910af316cc2bcc87f1571144639185118a3e14460938166867b2a7c19ec995067b0cd419ec8eb067b288c2bc42b185620cf607882b285630abc158c7a10563266c158caa9056317ac158cab1056317c4158c5e705630274158c661056321b4158c8eb05630cd4158c67d0563055c158c0ef056303b4158c47505631a84158c3f505631c7c158cab7056301bc158c0d105630cf4158c06f05632aa4158c7a105630fd4158cab7056306c4158c02d0563069c158c16905630d2c158c51105632b0c158c68b05630ac4357c5270d5f2aec357c1790d5f23e4357c9610d5f059c357ca1f0d5f0114357c2390c3d149e55b852786da149e41d85279572149e24d852788fe149e29386af81be1abe04587f08563069c158c1b1056305a4158caa905631e84158c3f505632adc158c67b05630a44158cabb05632ae4158c0bb056302cc158c6b1056305e4158c87f0563125c158c8f905630ac42d9467d8cc219f643685028cc31e84330caa914cd15ae566856b816615aa19ec8b3067b12ec50942b185620cf6096833c8bbb243430d4579933615e63d08a7287cf1e7c2f142d58cfa0b5633083388003119c000ce0500033804000ce170003389c000c8890003000416ac7eb05ab0f9c16ace5305ab15e416a40f9862e03e20d5c6a3035514be1a088be8a5b1a4c3f741ab83560f1a20cc8bf0c490ffe45e826c87f3099433443ef959a0d764b8849a84f30cec13cc2e504f308dc13cc2b904f3119c13cccd104f333a413ccd0304f3174413ccd4f04f3359413cc81304f30d7413cc40504f324ec13ccccd04f3339413cccff04f30fcc13ccd4d04f3358413cc81104f30ffc13cc88104f337bc13ccabb04f3365c13cc11b04f30ff413cc01f04f30d5c13cc36f04f337b413cc40904f3380413cc42304f3384413cc43704f338a413cc52d04f3000413cc27907df0d3c1f7ce0d07df389447d42cb95760b2e0e682c195760b0605986448297052c160c7610595052e1c983f8802b00ac00ac419002b052c00acabb002b0054160c5dd1a19052e015814b8dd21062015c33b005700ac0a5ccd102970b040a5cab9029714bc0a5c14b19b50b0619d82c180560b0666882c18a5e0b063488cdc85730fbc15ccac305730ae4160c2c11589106668384188d331b3c0cd452782ce149e29388f88cf72af433dc7970cf519fe35b867f808a059a324caa90c931c8c23a463981e218e655e86398f4618e638c847480972324025433b86760b9664782e582ae3232160c2e505830b0455845db8ec6188a2eac2270bab258c18a45b190da16c6478807283a738440e9cdfb03a738a40e9ce0d03a700040e94583899603d2194c32d06530ca43ab426384c6160e07885838706140a21fce05087f385421fce17087f382421fc9011bfd) (ReplayFast.packedGroup 6 0x16e4000c88f00033804000c00100bb074c02ec60b0669005e00b805d957a0176092805d8bd60176558805d852a0176037805d84de017622f81a6802f049400bc5eb002f2ac400bc3c3002f005c02ec06f00bb117c0d34017957a005e00b805d959a017654b805d8f4201762f8805d8bce0176059805d932a0172059cabd01671e84059c12501670e0c059c01701672b34059ca9701670f0c059c5df016704c4059c5eb01672ac4059c5f10167179c059c09d016702cc0dec4a1037b0c8c0dec311037b06f4111cabb0447088c13ac00704eb12cc2a041bd870606f655e81bd952e06f60de8275957209d6148827582ae09d600382758a8209d625882758ea21b620decab7037b05bc0dec141037b051c0dec1bd04eb03b413ac68304eb09d4193c0b70ded06f630d81bd81aa06f6056827481670f0c059c12501670e0c059cabd0167005c059cacd01672a5c059c7a1016717c4059c5e701670274059c45701671134059c8a701672ae4059c29101671ecc059c1570167183c059c64101670354059c0b3037b2aec0dec93f037b1c9c0dec44b066902ce1c180b3915a02ce56180b3957202ce56680b3817602ce05981bd892e06f61e881bd842a06f64f281bd837a0c9e46f83278a2a0c9e193804a878709ac0924017802e0f0e09283c38bd60f0e55883c3957a0f0e14a83c384de0f0e03783c388be069a14ac227052b192c14ac58f052b2a9c14ac1c9052b232414ac639052b2684561401d80fe00760408244802f049400bc5eb002f2ac400bc017003b09bc00ec45f003b01bc0d34017824a005e1c18017957a005e3a78017802e00762ef8aa6802f2af400bc7a1002f17ac00bcab1002f1d1c00bc017003b2a9c00ec01d052b1d3c14ac125052b04c414ac5f1052b179c14ac09d052b0a541e1c921078712841e1cac3078724441e1c3c3095f01bc3c343c3956e0f0e55e83c389ae0f0e00383c385920f0e19a83c38472160a14acabd052b1e8414acab7052b2a9c14acabb052b115c14ac44d052b0a541e1c15707870db41e1cab907871a8c0b74295954e0a5655d829587060a563d082958a0a0a5606a829594320a5614a83c395720f0e3d383c393da130214ac44d052b115c14acab7052b1a8c0b74017803a005e55d80178e8e005e3a78017824a005e1c180178262005e55e80178f42005e2f580179562005e04e80178eea005e25480178942005e23880178f16005e14a80178966005e55e80178a82005e003801786da005e55c8017914e005e00b8166852b0e0c14acabd052b0a541e1c61b07870db41e1c7f307870f0c257cab9095f20ec257c8a7095f12bc286477595761dd655b8775824a1dd655e87758f421dd622b8775889a1dd6453877595721dd63d387758f161dd61b687758c1e1dd63ba8793827e05ba3c5cabd154d0076092801d8a2600763a7801d8706007655e801d88be007600e85408f0f13943c3c3830f0f2af43c3c2950f0f186c3c3c7f30f0f0ee43b1ca8105d51d5e06186448ea30d2c02ec05d06691d3e13781248e9328b4164473d877a1aa238dc46111b11c4e440833c8deb0c5c4bf46ef91821bbe43789168b8719042e141d39586074e70481d39032074a092c26502491b1e38c86ae8b07160c0b346af957a1abe55386af803611ba33ec8f1042d0fce1f986ae8a072a5c281ca2502690496092850381e2140e1538503824a140e07885038e9e140e2f585039562140e2f885038bce140e281867d959a19f6373867d8aaa19f655c867d8cfa1b1e55d86c788ce1b1e3d386c78e4e1b1e19a86c784da1b1e3b889ec8cfb2b3433ec1250cfb03c433ec2770565140e092850381e2140e3a785038be2140e2f38503952e140e09a8503944a140e51185039576140e19a85038696250a092c74f024b17ac092cab1024b17c4092c5e7024b2af4092c1250a072a9c281c5030cfb089c33eca130cfb22cc33ec3350cfb05cc33ec0f30cfb05643634503824a140e3a78503957a140e55385038bce140e2f885038bd6140e55885038dce140e0b98503870a140e19a85039166140e50985039432140e11c85038a0619f60ab867d88ee19f630f867d8d6a19f655b867e899703d4265c4cb066d0d5e1ab867c8dd72c7c2b44125957a04960928aa68c9710ac325c7510c950fbe24083ef8622128a092c74f024b04d4092c12507df28941f7c70507df2af41f7c6eb07df1bf41f7c50307df177c1f7c15707df11d41f7c6a107df2adc1f7c36d07df1d441f7c69307df20ec1f7c47f07df0ed41f7c50d07df12d41f746eb813a1bae2f586eb95621bae03786eb8dee1bae3a786eb826a1bae09286eb944a1bae38286eb8dd61bbe55e86ef8dde1bd628186f582ae1bd607786f581da1bd635086f586da1bd634986f590761bd624d86f589021bd624186f588f21bd60d386f583621bd622d86f5805a1bd62cf86f588c61bd62e786f5959e1bd604286f584321bd600780268ddf01bc377c3850ddf05640d341258bd60496558812580de049655d81258e9e049609286ef88561bbe20786ef883a1bbe55b86ef8e221bbe37e85de824b0274092c5eb024b2ac4092c06f024b2aec092c6ef024b1d3c092c135024b1c14092c6eb024b179c092c5f1024b2af4092c6e7024b299c092c385024b23ac092c503024b0cd4092c157024b1a84092c34b024b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91e1298247816e091e0bf8246894b12f40fb4481866a12064bc870c887f099446340d781aa035e57880d6885b256c216c9a310151096037842581b2109611981b0882f099431d41138226105e08b80d4881309940fb4405957a10160ab840588ee10165b187ee874f09940fb43a3840a05c21bcc09d06f321b41bcc8f106f32b141bcc07506f315ec0684343856e2b0a172c40505c90aa63e882a9855219ea193c149026d0c2670683788603266c33e42c78f2e0b1e3a98aba85470a7419a41ad8e3e06b603781ad835a0a8e11986f6854306c4150c23301b50a661308ab0852b15ec06c4275959a09d60e68275844a09d61d1847e84472d1430f42158f3a059a0d6c06f03610616235818588aa1a8a0bec26510d5037620b80dd884a166205ccabd01731ecc3f94091934e1b12042c9e5122101a61138069885e01a6034858e80ff14a403fc4a900ff2b1403fc1590cf901e62ba8079895e0cd2033c48300cf1204033407386ee16ba02fc4d1048d009e3ec816e802f0dbc204400f813a003e2f5800f9562003e00b800f958a003e038800f801e009e12a8027804e017e2828abc804f1e84007c00f004f17ac013cab1004f005c013cac5004f01c4013c09d004f097c282400f813a003e00b800f958a003e2f5800f9562003e038800f80f2003e2c1800f804e003e007805f80be01ce1fa8073844201ce55b80739586061202fc00f00bf009c02fc09d00bf005c02fc5eb00bf2b1402fcab100bf01c402fc38100bf017c039cab700e70614039cac300e72324039c073142501e6013807980f201fe137807f801e01fe2f5807f956201fe00b807f958a01fe038807f8be201fe2f3807f813a01fe110807f958601fe03f8085958a02160388085870218d203fc15900ff05cc03fc18500ff0cd403fcab700ff22cc03fc963142501e60138079801e01e600b80798bd601e604e8079958a01e61c08079956201e6038807980be01e655b8079830a01e65618079919201e65098079844e1bd2039c22700e71bd4562405f911a017e0398ac2804f2af4553400f801e009e2f580279562009e00b8027958a009e0388027813a009e0138504805f055c017c641054d009e12d800f801e009e1938027957a009e34980278bd6009e00b80278f42009e3718027958a009e5588027870226ba007c00f004f2aa455e400f801e009e1938027957a009e34980278bd6009e5588027802e009e562802780e2009e2f880278bce009e04e80278f42009e3f980278dc6009e32080278702009e18b802781c6009e06b80278766009e1e7802780f2009e414802788c2009e55e80278d26009e1808027894a009e05c80278122009e2ad8027959a009e14c8027842a009e150802785460e9a007c5eb001f2ac4007c017001f2b14007c071001f003c013c2230c2d003e00b800f958a003e55e800f9556003e18b800f8702003e54b800f959a003e3d0800f864e003e349800f8bd6003e558800f80e2003e2f8800f8bce003e04e800f887e003e55b800f8b12003e129800f88c2003e039800f852a003e55d800f85f2003e327800f8602003e561800f858e003e007802782ae009e30c80278fca009e06b8027919a009e2cb80278f7a009e2ad80278956009e1138027885a009e42d80278d7e009e1a180278e7e009e33880278612009e4d6859a801f2aec007c461001f0c5c007c381001f2ac4007c071001f1294007c55b001f154c007c091001f0374007c59f001f165c007c1ad001f0d1c007c05f001f03bc007c07f001f00bc007c17d001f020c007c085001f2b3c007c275001f009c007c00f0439162655b8589862e162655e85898d26162632585898e3216263fb858982ae16262cb85898ab6128a21fc017087f2b1421fc317087f10ac4bf43278bd60c9e5588327802e0c9e562832780e20c9e2f883278bce0c9e04e832784ca0c9e21f83278a0a0c9a0ebc1d715750c9e551832795620c9e0388327957a0c9e3d083278b060c9e1fa832789f20c9e55b8327864e16222c1c1570b05162655e85898f4216260998589956216260388589954616260c28589926216260d38589958616260b9858988aa1626235858992c2162646485898702162619a8589943e162630d858989ca16264f6858982ae162655c858987ea162221fc265087f17ac21fcab1087f005c21fcac5087f01c421fc09d087f141421f45c38d5205ca282c0f1126d10fe562843f8a0a10fe558843f80e210fe21f8abc8a0b2b14282cab10a0b01c4282cabd0a0b1e84282c5050b872adc2e1c50f0c2d160e1c0861a826704cc55e450f8d8e2af2282c42b0a0b1bd456244c191d213065118a708963089c17944af944629b20ecc11703b3076419943c387862af20a9c1530431112e32081d2887f117421fc64b087f09bc30b43c38c82178a193c26f10cd0b0e2e18abc84c7098c55e4295958a0a56235829585860be213acabd04eb1e8413ac7a704eb1c9c13ac36d04eb1e3413aca3d04eb28b413aca2b04eb143c13ac33504eb09b413ac4f704eb0ce413ac9f70eed098e54b859c84472af4111c64b0447005c111c6f51589074e55086de837b2ae40dec613037b27943b84131959a04c622b8131889a132a092c241024b020c3224017824a005e1318016816729ec48a405d80de069a000cac3000310fc000cee10003) (ReplayFast.packedGroup 6 0x2214147cacd051f3bdc147cf03051f111c147c7cb051f200c147c965051f0994147ca13051f256c147c4df051f2b14147ce2f051f23c4147c3e3051f0c74147c5d5051f0564147c451051f116c147c54f051f120c147ca67051f10f4147c347051f2424147c7dd051f0a3c16fc33905bf21ec16fc06b05bf371c16fc2df06132114184c357061337fc184cdfb0613384418445898b122aca174c7b305d32794174c29f05d30ba436dc6df0db7121436dca4b0e81195e0ac86da887b2b3421ec52f087b0a7c21eca13087b286421ecac3087b137c21ec4e5087b2b1421ec71d087b10f432bc7050caf167c32bc65714e110f61a3843d8e1210f6282843c8bab089c2eac96b0bab128c2eac31d1585174624f8ab08b132adc2c4c2650b130dec2c4c5d10b132aec2c4c6b30b1322e42c445d1956e17461bd85d18c82174613285d18fde174634985888b67168c2d9c96d0d85153e2cf854f8a9e0cda2c4c6b30b1301842c4c6ab0b13137c2c4cac50b1323c42c4c3e30b1305642c4c45b0b1329c42c4c7050e390fee55983fb87f6162655b85898c82162646185898476174226fc96b09bf175456143fb95660fee55d83fb84a20fee0e183fb956e0fee32083fb91860fee11d820086f72adc1bdc37b07f716cc1fdcab307f719041fdc3fb09bf08ec46143fb8e320fee55c83fb84ca0fee32083fb91860fee39083fb8f2e0fee2c483fb95620fee1fd84df89be1cfe2bc8ac489bf1e5c28143fb84ca0fee16283fb87f6137e26f873f958a19a2390cab90e430994390cabb0ae116ce55b85b38b661c8604e872181321c865598721909e0c822e8c7970ba309942e8c5d103ed137e56684df84fa137a2d9cab70b6716cc390cab30e431e5c390c2650e4317440fb44df959a137e2cf84df8ba6137e39084df923e137e38284df88a2137e24d84df89be0cda390c5d30e431b1432bc159123d174646185d18f3a174629785d18762174618e8ac28b672ae42d9cabb0b67070c2d9c265040115e603a857988c2069a2a7c41109450dee55b837b86f6153e04e854f8132153e559854f9562153e2d183208a4f13440d8437b95660dee55c837b84ca0dee293837b8f2e0dee1bd854f81e20b0a293cab90a4f0994293cabb0ae10fee25a81f686f71e5c1bdc44b06f715641bdc55515990dbe2d983fa805700ac2a7433b867633aa1b2c33b19d10abe1578ce886bf0dbc1bd431f86ca0c7a19ec35f06790fee1fd85268a9f1d7c29345458ba215e205acab5016b02d406a4187830e1512212c4251569144638f851084cf099c39040e18a9e2ad2051c0e10145178e54a85e284d3195c5664255953e09a201cc255007116de2db8abc8ceb19d455b46198c322ad2292caa10a491cee3cd87488d3722ec34d466d8cda2aca2f0c7190bc1146e2d1851a8def2a4448146bf8bda1afa123c2471575035e06b8ab4858f1e8416346e38dee2ad220ac4151599081e14782068be71a4c371425d84ba2af226cc5f309b107be0f783aa85d32b34174cab905d31ecc174c75505d30ba43f74079916a01e2174c9e505d31cb4174ca1b05d30ba439dc6a50df51c360f785048dbf130436fca710dbf1cec4bc45b78f4e16de3cb83d8824f1c8c093cab7024f1c7c093c045024f146c093c167024f16dc093cab1024f01bc09346c7813e1b1e25b84088d7b09b4314468794461b1a2b3c567156d19d64ab86758cea1af232ecabb0cbb21fc32ec16f0cbb229c32ec1650cbb134432ec62b0cbb031411f45778cba15de2bb83aa8acf1a1c2b346c791d629c235fc8bd06910be656282f987020be656282f980ea0be618982f88cc31e64330c12309a5193e320864f8572193e461864f956e193e509864f8d2e193e022861c83272b140c9cab70327089c0c9c961032705bc0c9cac3032706140c9c1930d45179e55985e78bce193e30e864f916e09b231ac26510d512e64508aba83672adc0d9c061036723c40d9c8c7036712e40d9c22703672b140d9c0c5036705bc0d9c185034d064e562819380ea064e0c981b281470394051c69301471ecc051c6d70147028c55c444b8f2e112a30cc075126d07e60e781f98dae07e213ac23504e917f634f8aba89e32b34278c5f509e309b4278c51d09e10ac644482b08bf3220c18f423d958a08f62fc823d8bfa08f6136823d906e08f611e870a8c272adc309c1fb0c2705c4309c1cf0bed183e55b860f8eda183e09e860f8c2a238a305c0750c17069c305c46b0b9d17c606581a68bd72af42f5c01b0bd71e8c14842b588d60ad22f3c13d0bcf2d4c31345e38f46149632085248acb03040c845258f661fe2185c0990615110e38f844a88831c64220cab708832324220c2930883187433f4439839608021a7c8c9077d0c2e128873283572ae40d5c2450357090c0d5c16903550a261a7828985120c2e709830b9c4a0c2e710830b88860c2e220830b861610e6330843884af1ecc12bc25715710f9e55e83e78c820f9a26ac5651579095e26a8257829214920cbcabb032f095c0cbc693032f0ccc0cbc1970485177e32285df817602a22d7c8e70b5f23b419a459b896e090a2ccc86d10f9098e55e82638f2e098a2c4c2650b1301bc2c4c4170b13185c2c4c1590b132b1433e4583957a160e3d1850e8aa728842a9c98b14e114164c7850593460ce2257c7970a05)) (q (ReplayFast.packedGroup 6 0x230a074cabb01d303a4120cab9048309442b840e9957603a612880e9805e03a655b80e981d2090611d88c281d32adc074cabb01d303a4120c07904831a24120c72304830944120c02f04830a3c120c2c304831fbc120c3ad04830b7c120c1f7048312dc120c8c304831a24120c7b3048301e4120cab7048318d4120cabb04830944120c02f048309a4120ca7104831c14120428f81d20a3e55d828f84a20a3e07882b281d301e4074cab701d31a24074c72301d32aec074c25101d300bc074c69301d31fbc074c37501d309dc074c2a501d31e8c074cacd01d30c24074c8c701d32ac4074c5a301d3159c074c67501d3154c074c8f701d10a1e2918a7084e309c42964241959a090626582418aae0902052cabb014b070c052c251014b09c4052c56512b901e6052807980f20a1e55d828784a209d65598275918609d604e8275805e09d61df82758c3a09d61578275958609d60228275885e059a052cabb014b029413ac753157108560568215850e1912087cacd021f167c087c63d021f128c087c4a9021f2b14087c159021f1b14087c705021f0eec2b140a59576029603c80a5852a029655980a584a2029646180a5805e0296052810f91d2043e478810f91de043e136810f958a043e128810f8c3e043e18f810f808a043e0fb8214814b0944052c02f014b10e4052c0a5021f0fe4087c1f7021f1324087cac5021f1acc087c6ab021f2b34087c28f021f2b0c087c6ef021f0e7c087c0af021f116c087c4c3021f09d40d740af959a02be2cf80af8dd61522052c10f014b0944052c02f014b230c052c7a3014b02bc052c291014b1fcc052cacd014b0a2c052c0a505d31084174c45b05d31284174c5430f51029621c80a58b3e0292057c10f015f1e8c057c0f1015f02bc10b410f84a2043a052ca19014b0294174c70512490a56559829591860a5603c8295867a0a5655d829584a20a5614a82e985d210262048acc85d310ac174c2e909030f242514409957a10263208409885610263d98409852210263f78409858e10263d1840983ee102625a8409899210262e58409839e1026204848182de12062fb89e488131a9c204c6c913c90a5603c8295867a0a5655e829595760a56128829588120a56128829588720a56215829589020a563d1829585d20a56147829589460a56254829595860a5614a84df864a137e0ac8872890310ac240c1f7087b12d421ec59f00fd0c0e1818abc88132af4204c64108132b34204c7b308130a44204c7a308131324204c42508132ac4204c51b07f50cf655d833d80f20cf6204833d91d20cf6478833d91de0cf6562833d91860cf6128833d805e0cf2204c689081301e4204cabb0813230c204c0f108130944204c0af08130acc204c36f08132ac4204c2b3081309dc204c693081300bc204c42b0813209c1fdcacd07f718741fdc61f07f717b41fdc4f113c90dbe128836f83ee0dbe184836f8f46234a1a1c42b06870114426433d84da0cf6316833d8c3e0cf65a2833d817e0d0a18fc57d063f187c18fcac3063f168c15b430984a20c263c2890a80f31a2403c43038f460c0e38c855884d32acc134c8e904d323c4134c8ef04d32b14134c26d04d30c0c30f424195760906120826984d21ac203cc0790613230c559407986f601e603c8309956e0c26005830986120c7e4f2831f943e0c7e157831f95760c7e128831f85be0c7e1d6831f8f660c7e37b831f8baa0c7e31b831f90120802184c641156501e655b8079957601e6566807980f20c26184831f855e0c7e38c831f863e0cf6562833d8e320cf6128833d875a0cf6147833d8ba60cf6558833d80de0cf62bd86e2863f094433443098c822aca03cc07906131904559407980f20c263d1830980160c2655b830986f60c2655d830984a20c261578309863e0c2650f830989ca0c26184833d95620cf6037833d83620cf655d833d84a20cf616f833d84020cf611a833d844a1c7218fc079063f2adc18fc2af063f1e8c18fcacd063f2aec18fc96b063f2b0c18fc251063f0eb4147430995660c262d98ab685d30944174c3ad05d3167c16fc4b5081101e65668079957601e603c82df8c822aca03cc46f00f311d4125400b956e002e00580798f2e01e603c82df91862aca03cc2df00f3284c03cc8f100f3137c562400b87f6002e55b800b86f6002e2c4800b801601e63d9807993ca01e63968079943601e645a8079915601e6352807992b601e637d8079890201e603c82e98aea0ba628e82e989820ba63ee82e985d2195a16fca6705bf284c16fc15907c50a3e14782df88a20b7e22d82df863a153a157c23b15650a3e132828f923e0a3e14782af883e0abe18e84a0851f11e4269400b9b2e002e1fd800b9ae2002e6ac800b956e002e2c4800b8e32002e686800b9576002e374800b99b6002e1bd800b8d22002e08d800b8b8e002e635800b85ca002e666800b99ca002e67f800b87e6002e6b0800b9022002e1fe800b80160a3e4618ab28017365c005c3fb001735c4005cd590017336c005cab700170dec005c69100170abc005cabb00171ba4005cd0300170dbc005cd690017205c005c40300171624005c71900173434005c54500173594005c8130017207c005c31f00170cf4005ce05001714bc005ce0b00173854005cac300170a7c005c0150017206c005c00b051f) (q (ReplayFast.packedGroup 6 0x14c0decac5037b1adc0dec503037b2b340dec43d037b020c0dec201037b0274190419981d20666010819980f206663cb81998cfa06661fc8ac481d306b4074c4b501d303a40cccab3033300840ccc07903331e5c0ccc54303332b140ccc641033306640dec2a9159903a603c80e9804203a63cb80e9835a03a638f80e98e3203a600580e984b603a63f380e9855203a656680e984ea03a20d6c021035b01e40d6c797035b06b40dec32b156506b613281ad804206b603c81ad8f2e06b607881ad856606b634981ad81ca2aca0ccc021033301e40ccc797033319040ccc36d03332ae40ccc3f903330c0c0ccc71f033314a40ccc471114d03a621580e9815210f2072c6410ff101e655e807981e201e2054c201015302040b74079957a01e612d82a680172acc005c07900172adc005c0a90017002c15c40a9957a02a607880a9957a02a612d82a680f32adc03cc02100f301e4054c68901531e5c054c37b01531c8c054c0a901cb156455940a9804202a655b80a980f202a655c80a98d1202a61bd80a984b602a639180a9956602a622580a9959a02a6078855480f3008403cc68900f31e5c03cc07901532acc054c02101530e6c054c0f105d901e6559807980f202a655b80a98d1202a638c80a9804202a63cb80a98c8202a613280a98cd202a656280a991e202a646980a983ee02a646182ae80f3008403cc68900f31e5c03cc7a700f31fe403cc6411565008603c802195760086128802190d600865598021804202a655c80a981d202a655d80a9833202a646180a9837a02a604e80a9864202a605480e5849e03963ce867e81532aec054c25101530084054cab901530664054c1ad015306f4054c6410153230c054c09d0153188c054c09f0153070c054c27101531aac054c0a901cb087c072c0e504831814120c243048323bc14341bd8ea62aea0d6c199035b00840d6c1ad037b02740decabb037b2ae40dec30b037b2ac40dec51b064106b655c81ad8ea62aea0ccc02103332ae40ccc1991575008655980219186008206ec223122d008612080218042037607480dd80f2037655d80dd84a2037650980dd849603760de80dd8e46037638f80dd90d6037636380dd824e037613480dd94ce037653880dd8f9203760d680dd958a03762b680dd80ea037623580dd88aa03760d880dd9212037606e828b866e0a2e0b7828b82be0a2e335828b89920a2e0e6828b839e0a2e112828b85860a2e4f285f6835b1c7c0d6c251035b049c0d6c269035b21dc0d6c917035b0a6c0d6c251035b187c0d6c61d035b18040d6c09d035b09840d6c4c9035b06b4558426984a209a6474826991de09a61bc86bc837b01e40decabb037b09440dec1bd04d321ac134c24b04d30904134c26905171fbc145c7b305172aec145c28b051f0084147c079051f0944147c28f052b2b1414ac0750c2d0a3e566828f90ee0a3e478828f939a0a3e48b828f94e20a3e242828f873e1a3a134c02104d30904134c07904d32aec134c25104d321ac134c269051f2b14147c0750c2d09a643b826991e209a64e68269922e09a6538826981e209a653e8938837b092c0dec0e9037b00840deca13037b09040dec079037b1e8c0dec685037b10ac0dec3c3037b0c040dec8e9037b23bc0decac5037b09b40dec295037b0c7c0de424b9576092e128824b957a092e07882a684832aec120c2510483055c120c641054d00865598021918600860748021844e008601082418d72090603c82418d12090638f824182ce09060228241957609061288241805e09064e382419386090633582418c3e090630e824184020906300824186f209065388241922e090614d8241835a0a62111cab304471c2c111c297051d0086559802184d2008603c8021844600860108241813a193a010cabb004303a4010c2690043088c010c4c900430734010c6b300432b34010c07900430884010cac30043230c010c87900431aac010c6410043092c010c7ef00430a2c010c76700430a94010c61f0043188c010c04500432d14010cab100430adc010c06f00432b14010c021048323c4120c2bd0585088e461822384d2088e12082238c82088e3f7822384460b7e04c82df95620b7e04e82df8a361872111c8c304472aec111c0e904471324111c1cd04470944111c1f704471b1c111c7b304470a2c111c641044701e4111c2a504472584111c4f504472b0c111c2c3044723a4111c8f1044723bc111cac5044718b4111c26d0447088c15b42c3959a0b0e53882c38e0a0b0e367847e854b0944435424184d20906113824184820a9604e82a581320a9655882a5904e0c8214ac09d052b190414ac079052b1a1414ac8e9052b23bc14ac62d11850906134824184820a5611381bc84972aec125c0f1049506f655d81bd837a0a56078824a837b2aec0dec251037b01e40dec86b037b2b340dec5e3037b14940dec4c1037b0b1c0dec0e9037b059c0dec045037b2aec0dec4c9037b073c0decacd037b1ecc0dec251037b01e40dec86b037b19040dec5e7037b06f414ac379052b0fec14acab1052b0dbc14ac0f105650a3e316828f84da088a134cabb04d32af4134c25104d303c4153424180f2258a074c0e904832adc120c0790483258c120cab30483230c50940e9956603a655b80e9957603a612880e9805e03a607482418476) (ReplayFast.packedGroup 6 0x2acc06ec02101bb136c06ec8c301bb12cc06ec79d01bb219406ec87901bb27b406ec0dd01f303e4087c3c909d503e60878ac481bb2acc06ec02101bb230c06ec00b01bb219406ec79d01bb12f406ec26b01bb03e406ec25d01bb190406ec8c301bb219406ec4b301bb09ac06ec45f01bb18ec06ecab101bb136c06ecac501bb271406e4121957a04863ca839a821f03c4087c157021f21dc087c8c3021f2af4087c405021f1c5c087c725021f270c087c10f02432d14090c623024317d4090c5af0243245c090c6330445037646180dd924e037643b80dd8c9e03762f280dd8bda03762d780dc821f230c087c321021f068c087c61f021f17b4087c5af021f08f448b40e98e3e0f5a01ac96b0069008601080e9957a03a600580e981e20972010cab300431904010c8c30043002c010c26b00430084074c1f701d30274074c2af01d30efc074c61d01d32b0c074c04501d310bc0b34021804203a629a800a80432acc010c64100432ae4010c8c30043002c010c26b00430084074cabb01d31ccc074c69f01d30274074c2af01d31e74074c61d01d301140b3402195660086320802191860086005802184d6008601080e983ee03a604e80e9855e03a61df80e98c3a03a656180e9808a03a62178166804303a4010cab300431904010cab90043230c010c00b004309ac010c4b3004312f4010c4bf00431e74010c86500431aac010c0f900431e54010c10f00431c64010c67f004305bc010c66b00430524010c13b00430804010c4a70043071c010c20500431284010c02102431eac090c3c90f11043e237810f83a6043e3fc810f959a043e13f835c81f313ac07cc395027103a655980e98c8203a655c80e9918603a600580e984d603a607480f9957603e639980f9838603e634f80f9813a03e604f80f9896603e63ce80f98c3a03e633f80f984e2177a074cab301d31904074c8c301d3002c074c38301d32ae4074c26b01d303a407cc1f701f3150407cc2af01f30efc07ccac301f311a407cc4530f3103a655980e98c8203a600580e9957203a625980e9897a03a635580e981d203e63ca80f98e3e03e612a80f9878603e63fc80f9959a03e613f80f992e2126a074cab301d3002c074c4b301d31064074cac301d3230c074c86501d3258c074c44901d31e74074c4bd01d31904074c38301d309ac074c7b101d3059c074c17101d3064c074c4db01d3048c074c04501d3010c074c87701d3266c074c3db01d3068c074c61f01d32ac4074c07701d31e5c074c8f101d31afc074c23901d31c1c074c2a314e50246259872c80f312cc03cc79d00f31cb403cc5d91599019e19384a680432b34010c59f00431b3c20a400b801600860338021804201e603c80919566024632080919186024612d809183ee024604e8091855e02461df80918c3a02465618091808a024621781668043019c010c021012301e4048c7970123002c048cab301231904048c32b0123230c048c39b01230664048c67b01232ae4048c693012303a4048c583012301e4048c00b0123019c048cab301231904048c8c301231a4c048c0e901231c7c048c02101231e5c048c1fb01230714048c09101f32b0c07cc42f01f3043c07cc45b1241024656680919566024646180918c82024607c8091958a024647880918122048637781218e0a04861cf812185d6048619f8121841a0486067816e81f31c7c07ccacd01f3048407cc42101f3104c07cc0f9066d048618b845881d32acc074c26501d30e9c074c34501d307fc074c09d01d30abc074c3bf01d31874074cac301d319fc074c17101d3047c074c20d01d30594074c54d0935039613280e58be20e9a033c00b00cf019c072c42f01cb2b0c072c8bf0f3901fe04e80e480cf0084033c07900cf1e5c033c07f00cf019c074c3c90761019e03f806782ae019e005806780ce03a613280e9804203a603c80e98f2e03a618080e9958a03a603a80e9834e03a607880e986da03a655c80e9830a03a60b780e98e4611ba03fc06700ff099403fc02100ff01e403fc79700ff002c03fc07f01d31194074c21701d310fc13a40e58c9e2aca03fc06700ff03a403fc02100ff01e403fc79700ff01fc072c3b101cb0fe4072cac501cb140c072c13501cb1c14072cab301cb1aac072c19901cb0eec175407f84ca01fe3cb807f82fa01fe10b807f956601fe1cd807f857201fe0d98ab880cf0394033c6f900cf002c033c02100cf01e4033c79700cf019c03fc0e500ff1c7c03fc07f0243150c090cac5024303a4090c7d102430484559406781e2019e07280678df2019a0ccc6410fe5019e03c806781ca019e01080678f2e019e38f806780fe019e38c80678a86019e562806781d2019e0058067842e019e3e8806790da019e566806780ce06665598121959a048632081218736048635581218fe60486349812192e2048618b812080cf002c033c25b00cf0acc033c84d00cf05bc033c28300cf004c033c27500cf019c30d40e58042039603c80e581ca06663cb819981e206661958ab281cb0084072c07901cb1e5c072c0e503330cac55940e58042039603c80e58f2e039612d80e58566039634980e581ca2aca074c02101d301e4074c79701d3002c074c4b501d306b4074c0e9033309940ccc199037b05640dec17d037b069c0dec1af037b172c0dec075037b)))) (q (q (ReplayFast.packedGroup 6 0x8320d9cab3036700040d9c0c9036708040d9c1b3041718ec55841b3829e06ce44681b3958606ce18e81b38b4606ce35f81b3885a06ce0d9820b8802082e436820b8416085e55d821780b2085e0e18217931e085e55c82178de6085e2b384ee8417068c105c2ed114106ce44681b3958606ce18e81b39086284a0d1c00b034712bc0d1c5b703472b340d1cab90347071c0a5418b8016078202cc00b00b1053e005814f83c22b12064c00b01932234064cac301930c74064c42f01930174064c4a101932ac4064c3f901930f8c064c1a7019321ac064cac50193284c064c6bf01931004064c86d01930334064c8a101930804064cabb00b3073402cc1a90365000622380019566000677b80019e06000600580019d3e00066ac8001802a000666e800180b200060ab800181e20006076800181de000623a80018fde000662280019b8e00060c28001880a00061fc80018c7600066868001835e000655d80019b2e00066358001958a000671780019562000608d80018dd200060bb800182fe000635f8001834e00062e3800180560006065800185ca00066b4800184020006163800186ca000620580018dae000655c80019ae200066818001886e000656680018f9600063c18001902e00062a280018b7600064018001803e000620180019aca00061af80018bf20006409800199ca000640f800199fe0006389800187e6000670280019ac200064428001902200061fe800186ae000603c80019586000644a80018002032646480c98b4a068a03ccab700f30c7403cc42f00f305c403cc63100f3059c03cc01305e90166559805980b201e60c280798f4601e600d876480b32adc02ccab300b306bc02cc05d00b32ac402cc3f900b3069c02ccac500b301dc02cc06500b301ac02cc6bf00b3016403cc09d00f3033403cc40100f3284c03cc23100f31e7403cca1900f305bc03cc16700f3021c03cc01300f3169c03cc8a900f308e403cc07901932b0c064c7ff019321d4064c4e90193077c064c1b701930aec064c50501930cd4064c83d086101e60058079863a01e60cd80798c6201e61d9807981be01e629c8079871e2b3a02ccab700b3069c02cc06b00b3019402cc3f900b32b1402cc05d00b32ac402cc1af00b32acc02cc20100b303ac02cc3a900b306bc02cc20100b3020c02cc1a700b301ac02cc06500b30fe402ccac500b3017402ccab100b3232402cc91100b3169402cc7ff00b3284c02cc23100b31e7402cc4e500b3256402cc92100b321d402cc16f00b3059c02cc4a100b312a402cc5cb00b3021c02cc15d00b3004c02cc04d00b30c4402cc04f00b32b3c02cc18b00b3077402cc05900f3032403cc0d500f308cc03cc079157501660d780598106016602c814f8416053e0ed814f9572053e04281d281d7073c075c6bf01d72adc075c00b01d721ac075c89501d706a4075c31d01d705c4075cacd01d7052c075c08701d70734075c14f1575032603b80c990da032606480eb875e03ae42880eb81d6085e23282178d26085e1128217895a0f62106c505041b288453841d3959a074e0d781d3839a074e11281d3846a074e26981d3845e11fa0dec20d037b096434141b382962b320d6c157035b2b340d6c797035b0db40d6c3d3035b17cc0d6cab9035b1a0c0d6c20d035b0e6423f41a9895e06a63438199926a2aea0a7c00b029f1e5c0a7c467029f14040a7c19b029f0e640a7c39d029f2b3c0a7c683029f053c4cf4119813e04660058119958a046617c811986260466097811985fa04661e081198232066626381998a7206661b5819986a606661f281998e8a0f520c4c0d1031308cc0d441878ed6090a0c2cabd030b1e8c3574165999a0cea092c4710339002e005812595561a22090c453024314642a0403588a6113a010c795004320ec1ec400b9566002e010800b956e002e461800b8242002e11d800b806a002e005812584d607da090cab302431904090c1570243002c090c26b054d043e55d810f8e12043e12280f988e6061a01acab3006b008401acab7006b002c01ac4b3006b00d407ccac301f3230c07cc3c510c9037636b80f480f319640c4402f83f600be0e5802f866e00be08f802f92f605aa010c021005f002c017c26b005f09d40fb4021805e008655d8021956600860108079801601e61358079896601e625e80798d5601e63598079959a01e6289807980f2037613b80dd8566037607a80dd824a0376060843880f3002c03cc26b00f32acc03cc02100f300bc03cc4bd00f3230c03cc86500f312cc03cc6ab00f31acc03ccabb00f32b3403cc07901bb037407cc51301f312fc07ccabd01f303e4087c7f3021f2d643f740f9959a03e634980f985d603e616586ce81bb2b3406ecabb01bb099c06ec45f01bb0a1406ec27701bb134c06ec7ef01bb272444b407982ae01e63208248805f002c017c26b005f00bc03cc275074d00be559802f804200be06e802f824200be078802f804200be005802f896600be559802f8d6600be355802f918600be3ce802f84d600be06e802f824200be017807984ba01e63ca807981d201e6213807980f203e605480f992e6059a03ccacd00f312f403cc07901f3167c07cc53301f3128c07cc3bb0ad1037606e80f9801603e613580f984ea0e9a06ec00b01bb09ac06ec45f01bb18ec06ecab101bb) (ReplayFast.packedGroup 6 0x1640a7c425029f1afc5584137834a186a094c7970db9046e566811b90f6046e1d6811b815e046e19b811b8662046e1cc811b873a046e209811b8646009a08cc2c502331a8c08cc137066d03d607780f581da03d607880f5825603d60ac80f58f2e03d625780f58be603d61e980f5835a03d64bd80f580ca173a075c8bd01d722cc00bc01701d7016455d408f82c6067201dc86d00770ebc01dca7100771c142b44015801600563cb8015895e00561c28015959a00563a2819a8003000400ac689002b2a9c00acab3002b005401dc88d00771c8c01dc3e300771c6401dcac30077284c01dca1b00770c7401dc9210077139401dc74b007704a401dc5790077069c01dcac50077023c01dc0f10077032c01dc03b0193055c064c797019312bc064c135019317cc064c36d01931c14064c7df01e9023e18e808f9242023e094808f8af2023e562808f8e96023e459808f917a023e344808f954e023e00b803b9576134a00bc00b002f1e5c00bc4af002f04d400bcacd002f28b400bc76f029500560008015956600563448015954e005655b8015802e005638f801596b2005600d8015802a00ee078803b8fe600ee03c803b958a00ee09a803b875200ee553803b919200ee488803b8076023e1dc833e80f30c5c03cc51700f300ec03cc6cd1585005600080158d12005600b801596b2005655380158dfa005655980158036005638f8015802a01e62008079958a01e63ce8079943201e601d8079934e01e607980798a7a01e63808079924201e61928079958601e61df807980f2186a043c16f010f059c043c08f125501e656180798de201e64d78079886201e60558079956201e64248079968a01e61308079845220ca00bcab7002f2acc00bc689002f2a9c00bc63b002f06bc00bc3f9002f2ac400bcac5002f069c00bc6bf002f019400bc06b002f005c03cc0ed00f3032c03cc20100f3021c03ccac300f30c7403cc63100f310bc03cc08b00f3128403cc0790193266c064c1a91599021e46480878442021e3ce808782de021e0b380878952021e2508087810e24b200bc001002f069c00bc077002f0fe400bcac5002f18ec00bcab1002f2acc00bc689002f2a9c00bc01701930334064c4010193284c064c23101931e74064c9c90193059c064c4a101932484064c5a7019319ac064c32501932b0c064c7db01931ffc064c1350193077c064c50501930aec015c32d0861005e00b802b957600ae55b802b834e00ae035802b80ca00ae1fc802b958a00ae31d802b956200ae0d7802b956600ae344802b954e00ae100802b8ea600ae075802b957200ae1d4802b835e00ae11a802b844a00ae488802b810a00ae272802b924a00ae566802b88f2074a00bc1a7002f01dc00bc3f9002f2b1400bc63b002f2ac400bc00b002f2acc00bc689002f2a9c00bc797002f12bc00bc6dd002f2b3400bc01700570804015c74500570334015c4010057066c015ca13003f2b0c00fc2bb003f1ffc00fc5a503bd005e3448017954e005e55b801787f2005e56280178f2e005e09a8017945a005e3828017895e005e56680178dba005e0d3801780d6005e03280178c76005e55880179566005e35f8017835e005e0e7801781d6005e04180178b6a005e1888017863a005e56180179192005e50980178f3a005e4ac801782de005e0de81f0802b002c00ac317002b09ec01d400180020056553868880031a24000c00b0003000400ac0c9002b055c00ac0f1002b2c2400ac7ef002b101400ac693002b005400bc1e9002f030400bc2af002f191400bc031002f045400bc745002f14e400bc14f159900562238015956600560008015911a005656180158016005618e80158192005631c801596120056078801582ae00563f78015880a005608c80159b8e00566cb80159ab2005600a80179a1a005e55d80178dd2005e01580179ad2005e2058017886e005e63580178236005e2e3801785ca005e62280179c16005e77b80179e06005e74f80178402005e36b80178386005e0c48017959a005e3e580179572005e6b8801780ea005e03780178b76005e2dc80179006005e34880178f06005e14f8017902e005e71780179562005e666801782ca005e00f80178806005e21680179a06005e00b818b8bf2062e2a2818b99ce062e44e818b9aca062e67f818b9026062e1f9818b903e062e6b0818b8e26062e408818b9c0a062e1fe818b9c2a062e1ab818b9c02062e708818b9c52062e158818b831606ce66d81b38ace06ce13c81b3884606ce19c81b386ce06ce11b81b3908a06ce1d2828883172b340c5c31d031710bc0c5c631031724840c5c479031719540e94119957604663498119958a046617c811980ea0466080811983160466371811983d204662bf81198c8a0466382811883171a4c0c5c00b03171c3c0c5c6b103170f540c5c39303172b340c5c6d7029f1ecc3b540c98002032655980c98192053e2c1814f8f46053e00d84268193002c064cab301930004064c88d01932b0c064c31d019303240a7c14f031706cc0c5c09f0317025c0c5c0990317052c0c5cab10317062c105cacd0417168c105c42d041704bc105c20d04171004105c363041721b4105c76104170f34105c20b042f0424258420d9086284a097c12f041b0b34106c2d70781082e50d820b90b6082e379820b93c2)) (q (ReplayFast.packedGroup 6 0x13fc09fc8cd027f2b1409fcab3027f13f409fc99b027f1aa409bc159026f0c9409bc31d026f0e5409bcac3026f232409bc5a9026f105c55840eb840203ae00580eb800203ae27f80eb919a03ae56280eb956603ae55380eb89fa03ae25b80eb896a03ae27a80eb956e03ae0b780eb80b203ae04280eb81d604de5668137807604de1e58137820e04de4368137839a12e201dc2010077005c01dc03b026f016c06a412f8f4613e2080c0f10203055c080c40502031fbc080cabb02031b5c080c1cd06d1017e55d805f8d26017e12b805e81eb111456640eb839e03ae55380eb835203ae36b80eb82a203ae35f80eb8ae62ac2042c54d033901ce36b815080b3056402cc99b00b3172c02940178016005e56680178076005e03987be802b12dc00ac00b002b1e5c00ac385002b137400ac3d1002b28941b440018d1200060008015825600560058015954e00565598015802a005e0ab801781e2005e584801781da005e0778017802e016604f8059813201660658059869e01665618059863a016602c80858c7202161578085836202161b180858062021623080858e8a02160978085959a021633d80859576021643d80858a4e02160bb80858822241202cc00b00b3005402cc15700b32acc02cc00100b3005c02cc34f00b32b0c02cc31d00b3032c02cc1e900b3026402cc09f00b32c2402cc0f100b32a9c02cc12b00b3056402ccab700b310bc02cc17100b3059c02cc04500b319ac02cc36300b300c402cc74500b32b3402cc67b00b30164042c7a3010b17ac042c3d3010b17cc0d540598c2e01661ed8059825e01660b082f2802f002c00bc015002f03bc00bc0ed002f2c2400bc0f1002f055c00bcab3002f2a9c00bc001002f04ac00bc159002f080400bc01700b3223402cc63900b32b0c02cc31d00b3114402cc46100b32b1402cc059010b22f4042c363010b00c4042c1a9010b2b34042c08501d72aec075c87b01d70eb4075c1cd01d70cdc075c54f01d71b3c075c41101d71c8c075c96301d70404075c7ef01d7286c075c2f301d71a4c075c3df01d708d40a24085954e02164468085958602160ab80858f2e0216064808586da021632a808595720216162854e80b32a9c02cc88d00b32b0c02cca1300b3286402cc96300b3139402cc0c900b32aec02cc3ad00b3070c02cc54f00b32ae402cc72d1599005e1008017802a005e078801782ae005e5598017954e005e00080178256005e0ac8017956e005e00b80598f4601660c2805987a601662f980598fe6016636b805980b202165618085885e0216047855e80b304ac02cc8c900b3244402cc79d00b3139402cc08f0935005e5538017802a005e5598017956e005e100801781de005e07680178002005e095801782b2005e042801787f2005e22880179586005e56280178b9a005e217801782e2005e55880178152005e0b3801781ea005e35f8017866e005e01f80179576005e0d480178286005e0af801790f6005e057801784122b3200acab3002b2a9c00ac001002b056400ac017002b027400ac099002b2ac400ac01500b31e8c02cc01b00b30e1402cc40100b31e7402cc23b00b3187402cc5a702cd005600b8015813200560f48015812e005604f801595660056553801580020056095801582b20056005801588a200562308015958a0056097801580b2005644680159586005618e8015802a03ae55d80eb81d604de0fe8137876604de01e81378ef21d0a075cac301d70334075c0eb026f104429340eb958603ae18e80eb819a03ae3b080eb8a4e03ae1a982e080b3026402ccab100b31afc02cc09700b32a9c02cc00b00b32adc02cc05901d72b0c075c31d01d705c4075c79901d7052c075c13f01d72ae4075cacd01d71ecc075c99501d71a1c075c9e5065d016655b80598132016655880598d7e016655380599192016648880598b4a016650980598f3a0166454805989ca01660b780598d46016655c80598e5a01661368059959a016647580598e8a0166450805994e2016655d8059945201660578059868e0aea00bcaa7002f000400bc159002f005c02cc7a300b30e1409b40178002005e2308017958a005e5598017954e005e095801782b2005e1008017802e016655b8059911a01665618059863a01660758059942601663ce805992c6016625180598232016608d80599576016602c814f8542053e35f84f282372a9c08dc797023712bc08dc6dd02372b3408dc91909dd0466553811990da0466450811982322aea00bc201002f000400bc461002f2b1400bcab3002f2a9c00bc159002f002c00bc0170237223408dcac302370c7408dc0eb023710bc08dca1302371ae408dc9630237128c08dc11902372aec08dc797023712bc08dc1a302370e1408dcacd02370acc08dc55b0335046618e8119954e053a00bc201002f000400bc461002f2b1400bc451002f2acc00bcaa7002f04ac00bc159002f046400bcab9002f021400bcac3002f0c7400bc0eb002f173400bca19002f2ac400bc9ed002f1afc00b408580020216095808588a2021608c8085957202161008085839e02162308085958a02165598085954e02160ac808591920216110808592220216042811b9426046e3ce811b89ca046e4ac811b82de046e08d81658c2a059655d81658f2e05964508165880e059647a899e829f) (q (ReplayFast.packedGroup 6 0x1ce351807383b601ce064807380e62b3206ec45b0b55032655b80c98b9603260b780c98d3e032643d80c99572032630180c9840e032604380c98fb2032622d84a8817b00040fb40a9944602a65128198811f28843814079800201e60ac807980f2023e0fb808f8196069a03ccab300f3000403cc49f00f32ac403cc1f700f3014c03ccac500f3056403cc99b00f3263c03cc079011f2adc047c1ff011f014c047cac5011f031c047c5a3011f266c047c159011f2a9c047c1af011f210c047c4a1011f069c047c083011f241c047c077011f0334047c1bf011f1004047c41f011f16a4047c019011f212c047c1df0a0901e624f8079956201e60d7807983fe01e60d38079810601e603b8079819a01e62008079803e01e62508079884206fa00fc31d003f007c24c40538016078200bc3070a09005655382a680031a24000caa700030054000c017000318e4000cab70003055c000c0f100032acc000c7a300031fcc000c5f300030614000c12f00030004029c4fd00a712dc029c4b500a713d4029c16700a70114029c05300f32b1403cc9a700f314f403cc0f300f30f4c03cc8f500f3016403cc09d00f307a403cc34f00f3189c03ccac300f315bc03cc31d00f3141c03cc16312450166100805981520372029caa700a70054029c00b00a7005c029c63900a72adc029cab300a703c4029c18500a7055c029c12f00a72c24029c00100a713f4029c4ff00a712d4029c31700a701e4029c52900a702f4029c3d500a7023c029c8a700a71d14029cab900a717ac56640178016005e00a801781de005e07680179612005e078801782ae005e5598017954e005e000801789fa005e27f8017896e005e25a801789ea005e00b805380a6016604e8059812e016604c805983d201660658059869e01665588059836201665618059863a01661ea80598d9e016656680598cf6016655d805990f60166293805982ee016616e805985de01662d380598c3a01663138059917a016602c80c98d0e032613680c9957203261c380c9881a03260a480c9956e03260aa82f680b319a45624053802e014e0058053802a014e584805381e2014e5598053954e014e000805389fa014e27f8053896e014e25a805389ea014e1008053839e014e3348053958a014e06480539576014e1d680538ae2014e0e680539572014e029805987aa016608080598d9e016656680598dae01660d4805993ca01663b980598d7e016645e8059943e016655880598d4a01660378059898a1c42029cab900a72b14029c1cf00a7002c029cb0900a72a9c029c32500a70ee4029c31d00a702bc029c03100a72b0c029c6d700a706a4029c9e500a723d4029c7fb00a7287c029ca7100a71844029c39500a725642e04017802a005e0ac8017802e014e06581a6802f005400bc0f1002f2a9c00bc001002f13f400bc4b7002f12d400bc4f5002f080400bc669002f2b1400bc0c9002f2aec00bc3ad002f073400bc01700a72b3401dc6cf015d005e4d18017931e005e36b801786e2016200acab3002b2a9c00ac001002b13fc00ac4b7002b002c00ac8cd002b2b1400ac015002f1e8c00bc01b002f269c00bc6fd002f14f400bc3d1002f22b400bc8f5002f2b0c00bc34f002f035400bc201002f2a9c00bc1a9002f016c1b4401580160056000801589fe00564668015958a00565598015954e005627e8015896a005627a80158076005604e8015812e005604c801583d2005655880158d7e005600b80158b460056216801580a6005600a80eb957603ae06380eb879603ae08380eb90da03ae06680eb8ec203ae56680eb94e203ae29380eb869603ae34380eb944203ae1a680eb866a03ae2bb8338818f0c94063c31d018f0e54063c5a900bf232456140538016014e4668053958a014e04c80539562014e2168053812e014e553805382b2014e4cd8053826e014e1e58053879a014e07f8053820e014e2558053819a014e3b08053959a014e1bf80538362014e1cb805388c6014e10e80538f66237a00bc00b002f000400bc4ff002f233400bcac5002f2acc00bc03b002f026400bcab1002f1afc00bc1e9002f025c00bcaa7002f13f400bc4b5002f2adc00bc059002f005400bcabb002f197400bcab9002f005c029c3cb00a7041c029c0cd00a7031c029cacd00a7149c029c05f00a71a1c029c9e500a713144c640178076005e0f480178002005e25a801789fa005e27f8017954e005e04b80178016005e4668017958a005e02c8017802a005e32e80179572005e04c80179562005e55980178a36005e35f8017896e005e27a8017863a005e5618017912a005e46480178b96005e454801780a6005e13680178926005e34380168077002c01dc001007713fc01dc8cd00772b1401dcab300772a9c01dc4b70077080401dc0eb007704fc01dc03b02130f2c084c3cd021321b4084c11902132284084cac302132aec084c8c9021325ac084c57102130734084ca1f02132ae4084c761021309cc084c10906a100ee100803b81d600ee09f803b801600ee000803b89fe00ee466803b958a00ee559803b954e00ee25b803b896a00ee27a803b864a00ee18e803b872a00ee561803b919200ee2d6803b893200ee415803b956200ee3fd803b80de00ee0d4803b836200ee566803b8076050e041859e827f002c09fc001027f) (ReplayFast.packedGroup 6 0xd624f803583fe00d60fb8035956200d63a280358a7200d65668035800a00d601a8081822a02062a0808188d202062368081958a020635f8081926a020655d8081810204263cc8ab880b7002c02dc00100b70e0c02dc0ff00b70ecc02dc3cf00b72adc02dc12d00b72acc02dc5ef00b714ec02dc4bd00b7016c084cabb021304bc084cab90213042409bc097026f0734264412f957604be000812f84d6198202dc00100b72a9c02dc12f00b72b1402dc86500b709ac02dc13900b704dc02dc05b157104e63a281398a7204e65668139872204e63d58139944a04e6131813993761c0a09bc1130f4904be005812f870604be135841a825b03fc096c001025b2b0c096c6ed025b2a9c096cab302470004091c86502472b0c091c383024709ac091c86302470d3c091c0070247117c2a040ff81fe048e5598123954e048e0008123872a048e432812384d6048e24f812389322ac207fc31d01fd046607281f8821312fc084c091023103fe55380ff81fe2aca02dc00b00b7000402dc38300b7066c02dc26b00b726bc02dc05b02132ac4084c6bf010103fe00080ff89b603fe56280ff958603fe07f810881032a9c040c09f01031d14040cacd01032794040405b8402016e0fb805b81aa016e25f805b8122016e02d81198d322b32084c383021309ac084c45f02130174084cab102131264084c5a50213089c084c13902131294084c4bd0213041433540ff800203fe13580ff92c203fe44a80fe820b001c2a040ff90ca1742000c265000102064c4808081d723d429e40e5954e03963d980e593ca1f32039c4a300e701cc250403f8fb21d32011c11f00472b3c011c03f004705b4011c7d90047008c072c12d05e103263cb836c817b134411f40838016020e1be808386b20f2a040ca2501031eac28a407982b201e628280798d5201e60d78079868e01e620f81be80e7116c2cf404d8dca138a00ccab30033232431040018d12000600c800195660006000804d80160136553804d8f46013600d804d809a01ce0788073961201ce31c80738fe601ce55b807383ee01ce1a78073958601ce2178073891601ce02280738cd601ce01880738e8a01ce56680738dae07fa026c019009b2acc026c01b009b0004017c7a3005f2a9c017c00b005f07dc017c1ff005f025c017c34f005f2b0c017c31d005f052c017cacd005f1b5c017c789005f1fe4017c719005f141c017cab7005f0e8c017c42f005f2ae4017c6d5005f2794017c45b005f058c30940198d12006602680198016006600c802f961200be0ab802f80f200be559802f954e00be000802f83fe00be0178073956e01ce11d8073917a01ce01880738e8a01ce56680738cd201ce56281a8805f0004017c1ff005f0064017c04d005f032c017c1b1005f020c017c157005f2acc017c34f005f2b0c017c31d005f01e4017caa7005f127c017cab1005f0394017c617005f1144017c45b005f2b14017c5cf005f1afc017c02f00e70cc4039cacd035100be0ff802f839e00be0ab802f869e00be561802f81e200be24f802f956200be01780738dae01ce0a880738a3e1fba02ac0cb00ab027402ac0f100ab055c02ac35300ab0d8c02ac53900ab188c02ac61d00ab001402ac5a700ab09b402ac51100ab2ae402ac4050bf9013e0ff804f82ae013e1a7804f9586013e04f804f8016013e584804f8626013e0278055956e015611d80558e4601561b1805382020f52027c157009f0d3c027cac3009f0c4c027c1ff009f03c4027c49f009f2ac4027c2b5009f013c029c02f00a7048c305404f839e013e36b804f8fde013e28f804f82a2182a017c0cb005f0274017c00b005f2c24017c0f1005f055c017cacd005f1d14017c3d5005f0d4c017c363005f14e4017c2af005f1874017c5a7005f1444017c405005f1fbc017cabb005f1a4c017c521005d013600081f68033000400cc49f00332ac400ccab3003302f400cc05300332b1400cc6bf0033025c00cc09f0033027400cc079003307fc00cc04d0033013c00ccab70033006402ac0a900ab0154039c09700e72a9c039c00b00e71d14039c14b00e7041c039c3cf00e70f34039cac300e7162c039c36300e725ac039c79700e70edc039cabb00e71a7c55c4019956e00662d18019958a006635f8019812e006604e8019954e00660058019959a00663a28019829600660838019879e00661e68019958600663b0801986c600660828019869e00664b580198696006609e80198c7e00662d48019942a00660f28019803201ce4348073833e01ce1f48073891a01ce4fe807387d601ce3b480738b8a01ce38a86c2809f0004027cab3009f02f4027c09d009f027c027c097009f127c027cab1009f014c027c04d009f07fc027cac5009f1afc027c079009f2a9c027c04f00e72b340d4405595660156000805583fe015656280558d7e01565538055959a06a2027c097009f002c027c745009f052c027c3cf009f2254027c0cd009f06c4027c1a7009f020c027c169009f116c198404d83fe01360e7804d958a013624f804d95620136191804d8622013618e804d818e0136561804d912a013655b804d919201362d2804d8ffe013624c804d827a0136113804d82de01360b3804d8b960136040804d80260136026804f80aa013e027807385b601ce0ee8073859e01ce06e8073866e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3401cc6bb007300e402cc1e900b3027402cc4bd00b309ac02cca9d00b3024402ccab900b30164052c157014b03c4052c0c1014b1874052c045014b19fc052c16b014b1014052c7ef014b1a8c052c69303210166000805980a6016656680598122016655c80598d76016601c8059897a016602c80838132020e55880839566020e01480838002020e1c1808384d6020e22e808382de020e56280838d46020e38080838012020e2268083803e128202cc05300b32b3402cc6bb00b300e402cc09d00b30164041c61d010701140b3405980020166259805981060166561805980a60166566805988fa01664a980598052016638f805980b2029604880a59572029654e80a58462029601c80a58132029655880a59566029625f80a583d2029625e80a58706029613580a5800e02964ce80a58f32029600480a585aa029605980a58fc2029605280b58a1202d60c980b58e021bfa059cab901672b34059c26b016702bc059cabb0167061c059c7a309d902be3ca859c80b3000402cc05300b32b3402cc09100b32ae402cc03900b32acc02cc6bb00b3026402ccab100b312f402cc02900b3002c02cc38300b309ac02cc3cf00b30c5c02ccac500b31c0402cc01f00b3002402cc6a302dd014e34480538072014e04e805380a601660ab80598c3a01660228059954e01663ce816680a7002c029c03900a71d14029c09900a72ac4029cab300a7025c029c09d00a70004029c4bf00a700a4029c38300a709ac029c69900a70f3c029cac300a70c94029c5a500a70064029c59700a72b14029c70100a7269c029c7ff00a7007c029c4e900a71f4c029c83300a706dc029c83d00a708ac029c6bf066900e60148039800200e6135803980a600e60ab803981e200e655e8039807201665668059953a016604880599572016639980598402016655d80598dae01663ca87f28073014c01cc0f100732af401ccaa7007100ee3d382ca8073000401cc4b30073286401cc4e500731e7401cc053007303c401ccabd0073055c01cc4bf007312f401cc029007309ac01cc201007300e401dc05900772ae401dc0910077023401dcabb0077073401dc1cb0075023655e808d8f2a0db202ccabd00b3055c02cc4bd00b31ccc02cc2c500b32aec02cc59f00b31e5402cc5f300b31fcc02cc11100b100e6272803981e200e655e803982ae00e600080398e3e00e627c80398fde00e6080803980721d8a029c00100a709ac029c2a700a70004029c4bf00a7002c029c38300a709ac029c08d00a72b0c029c19b00a70c74029c3b300a50236000808d84d60236014808d8966023604680af959a02be54e80af812202be23e80af8d3a02be55c80af92b202be39980af840202be55d80af839e02be36b80af8f2a02be2848984811b2a9c046c001011b09ac046c201011b12cc046c4bf011b12f4046ca19011b1394046c08d015f0734057c733015f10e4057c6cf015f2ae4057c091015d0236000808d8966023650c808d89ca0236432808d92b20236118808d8f3a0236135808d840202360e7808d8052023625f808d897a023655d808d8f2a0236059808d816a023655c808d811a03463d380d1872603460ba80d1824a15a205ac1cf016b12fc05ac4bd016b0b1405ac1c7016b167c05ac6cf016902ce54080b2816b158405ac175082902361c1808d957602363ca808d8a1202363d3808d816a1e3a041caad0c490206556808192c6219202ac0fd157500b6032802d836200b601680d0807f00fc55b402980520156000805584d6015655e805581e20a9a014c02900ab000402ac38300ab09ac02acab300ab0154040c08101070abc041c0070107117c2a040818002020613581f680ab000402acaa700ab14ec02ac3e310c9014e100805381aa014e08987b8809f0004027c383009f2a9c027c26b009f013c029c5ef00a72acc029c96300a72194029c86300a708ec029c00700a7117c2a0404f8002013e561804f8dda013e0918ab2806b150401ac235035d00a60058029805200d60ab8035956e00d60968035956600d600080358bde00d607f8035954e00d61c1803584d600d601a804f893e013e0ff804f83ee013e558804f813a013e04f804f8196013e02780538c3a014e5628053808a014e35f80538a22014e02a8052806b00a401ac0f1006b055c01acaa7006b000401ac26b006b14ec01ac4bd006b12fc01ac4b3006b14d401ac79d006b286401ac4e5006b016c01ac201006b00d4040cab901030244040c0c901032b34040cabb01030734040c6cf010302142b4405b8196069a01ac157006b1ccc01ac2c7006b2aec01ac5f3006b19ec01ac085093500a60058029825a00a6559802981fe00a60008029870600a61358029879e00a61d98029806a00a626d8029856600a60b88029958a00a6014805b893e016e0ff805b83ee016e558805b840a016e3a2805b8a72016e35f805b9572016e566805b87220462014cab7005300d4014c001005309ac014c2b3005304b4014c17100530234014c00b005303fc014c38300530f3c014c07d0053020c014c3b3005317bc014caa7005314ec014c865005306bc014c1a700531a5c014c02900b701ac02dc01300b72b3c02dc38b00b714e402dc94b066500d60058035800200d61c1803581fe00d61d98035879e00d60968035956600d6135803580b6) (ReplayFast.packedGroup 6 0x2b3401cc7ab0071014e02780538002014e0058053803e014e1b180538706014e014805396d6014e5618053863a014e1e580539422014e3d18474809f2ae4027c001009f007c027c029009f2dac027cac3009f0c74027c227009f117c027c4a1009f0004027c26b009f002c027c45f009f007c027c363009f0e0c027c029009f2dac027cac3009f0c74027c3cb009f2844027c9c9009f11d4027c05b058d00e655d8039957200e60e181aa8053007c014c00b00530004014c383005300a401cc0310073013c01cc03900a7014c02bc71f00af1c6402bcb5900af2adc02bc05700b3055c02cc0f100b31b3402ccac300b3157c02cc1a100b3058c02cc54b00b3115c02ccacd00b32a7402cc29100b32ae43cc4057803e015e000805783922aca029c05300af000402bc26b00af117c02bc05700b307dc02cc0cb034d015e0008057803e015e0e48ab280a70004029c5350073013c01cc00100730e0c01cc26b007300e4029c45f0a81013e00f804f8002013e1c1804f957a013e078804f88022aca01cc001007312cc01cc4bd0073007c01cc029007309ac01cc039009f2b34027ca9d009f013c029c15700a703c4029c6cd00a72b0c029ca1b00a72794029cab900a7014c02bc71900af1c8c02bc45f00af168402bc1a700af19ec02bc0c300af2aec02bc1c30179014e01c8053959a014e54e80538002014e2598053803e014e0058053809e014e50d805393ca014e55c80538706014e01880538772014e36680539586014e25e80538052014e55b8053885e014e02980578e3e015e2af80578942015e0b1879880a70004029c01f00a7013c029cab700a71b34029cac300a710bc029c4bd00a709ac029c45f00a71e44029c05b0109013e000804f803e013e0e48ab28073000401cc4bf007312f401cc01f0073002c01cc383007300c401cc029007309ac01cc39d00730e3401cc6cf00730e6401cc04f0073055c01cc0f1007303bc01cc3b900731b3401ccac30073014401cc71900731c8c01cc45f0073181c01cc5bd007316d401cc1af0073120c01cc55100732a9c01cc2cb0073074401cc4630073032401c405181de01461cc8051873a014625e8051956e014602880538e3e17ba028cab700a310bc028c26b00a3117c028c79100a3069c028c54d00a3120c028c065007d013e00f804f8002013e0e48ab2805f2aec017c1cb005f05e4017c735121100a600f8029801600a60008029870600a6014802f82ae00be078802f957a00be017804f813e013e04b804f8062013e3a2804f959a013e54e804f8fde013e202804f8202013e349804f8f66013e3b58196805f0004017c26b005f07dc017c001005f14d40174039957200e610c8039814200e602b8039959e00e60bd810a805f0004017c383005f09ac017c02f0073117c2a0402f800200be259802f897e00be25e802f803e00be005802f805200be559802f919200be561802f863a00be1c1802f806200be078802f957a00be0ab802f86c600be135802f954e00be3f7802f880a00be50d802f820200be349802f957600be339802f89ca00be122802f8e3a00be028802f89a200be3d9802f843200be0a68ab88053007c014c00100530724559401f803e00a655e802981e200a6000802984d60a9a00fc01f00532adc014c001005309ac014c039005300bc014c029009f0004027c26b03ed00e60148039800200e61c1803984d600e622f854080532a9c014402f80660aba014c0010053007c014cab700530204014c4b300531e74014c34100532b0c014c45f1241007e000801f803e00a655e802981e2097200fc01f00532acc014c05300530264014cab10053013c014c3950931007e00f802982ae00a6000802984d600a601c8029956600a60fb8029813a00a61df80298c3a00a65618029808a00a62178166803f2a9c00fc029003f019c00fc71f003f00e400fc001003f2acc00fc059003f024400fcacd003f026400fcab1003f027400fc02f003f2ae400fc9e5003f1ecc00fc0cf003f117400fcac5003f269c00fc349003f007c041c0b501071454041c0a903f5007e005801f8002007e1c1801f84d6007e014801f958a007e380801f8132007e558801f879e007e0cd801f864a007e00f80839586020e19487d2805f00a4017c71f005f0164017c001005f09ac017c039005f2acc017c383005f07fc017c02f01070714041c00701071504041c4570107129c041c4130105019e02c80678072019e000806784d6019e5598067814a019e05a80678122019e56680678052019e059806783fe019e36b80678132019e55880678016019e1c180678f46019e3fc8067800e019e2a0806780ce034655c80d183f2034607280d18d7e034656280d1862e034603a86d2816b0e4405ac3970a71019e0ff8067838a019a059c0af01672aec059c69f01672ae4059c7a30b21029600580a5800202961c180a584d602960cd80a5958602961a780a5800e029622f85408123025c048c09f0123002c048c00101230e0c048c26b01231a64048cac301230d3c048c0070123117c2a04059800201661358059807207da029c03900a70004029c26b03ed00e6000803984d600e601c8053957a014e07882a680771a4c01d40398072014e55380538002014e3ce805390ca014e1ca805392c613aa01cc6890073000401cc0530073)) (q (ReplayFast.packedGroup 6 0x4050c00f01432a9c050c7a101432b0c050c91101432324050c7ff01431694050c05b0143163c050c4e90143019c050c227014323ac050c8750143215c050c83301430cb4050c229014329bc050c33501430414050c1b70c5102460428091956602460ac80918122028655b80a1880202861f1858e81230244050cac301430564050c17d0341024603c8ab2810b2a9c042c001010b1e84042c385010b2acc00bcaa7002f000400bc085002f2adc00bc88d002f2b0c00bc7a1002f056400bc00f002f099400bc091002f194c00bcac5002f105c00bc861002f0f8c00bcab1002f1d6c00bca1b002f168c00b4091956e02461f1858e810b0564042c079010b2b0c042c1a1010b2a9c042c001010b1e842804079954e01e6132807980f20e22041c2650af10206463806794ce019e539806788be014e26b854080a30ae4028c96300a30f2c028c363142500ae515802b945a00ae3e38594804b27b4012c72b0669005e360801783c6005a00ac053002b019c00ac025002b00ac00acac3002b1a2400ac19b002b000400ac20f002b014400ac265002b0054040c2ed010329bc040c43501030d8c040cb2501031e74040cab30103003c040c08101070acc041c4a301070044041c55b01072aec041c68d159902061b180818b1e020600a808180a202064b180818d2e020655b808180860206558808185660206089808181fa020623d808195760206304859480570994015c0010057083c015c05100570054015c02500570bb4015ca6700571664015ca6f0057019c015c66900570acc015cac5005711ec015cab3005726bc02d402580ce009613280258002009600a802580a600960288025841e009655e8025805600965618025833600960408025810600961b1802581f60096592802586a600962c780258f3a009650c8025810a009625180259242009618a802581be00960958025958a009606b80258c36009601280918226024607e809180f6024603580919576024608d8086810b0004042cab3010b003c042c015010b1c8c042c86b010b2adc042c167010b05cc042ca67010b0114042c13d010b1864042c113010b08e4042cac5010b0ccc042c8f50edd020e18e83ca8103066c040c00101032af4040c26501030054040c05101030f64040c69301030204041c363010703ec041c06d01070d4c041c0d70107044c041c0fd0107224c0ec4081863a0f2a015c0010057019c015c26500570054015c0510057083c015c911005700ac040c36301031e74040c3410103059c040c66901030bec040cac501032acc040c00f010301e4040c13d010305cc040ca67010308e4040c599010323d4040c9af01030cd4040cab1010306dc040c7ff09d100ae000802b80ce00ae132802b802a00ae029802b80a200ae107802b879600ae192802b919a00ae562802b826a00ae559802b80f200ae533802b8b3200ae4d7802b8c3600ae015805a80f3099403cc15900f3263c03cc63b00f3069c03cc07700b5009e0138ab680cf0994033c00100cf0054033c05100cf019c03cc2ed0709019e1c08067958a019e436806780a6019e000806780a2019e1328067957a019e55380678a02019e1c2806782b2019e20b80679562019e0338079810201e65618079863a01e60d0807982b601e603c8083956e020e113808390c2020e29580839436020e18386c081030004040cabd01032a9c040c05101030e14040c86d0103083c040c31b01030994040c1590103069c040c0770103105c040c38101032b14040c05b1565019e1b18067877a0f8202dcab100b7000402dc00f00b7232402dc0ab00b708c442e40598ed6015e26a8acc80a70004029c05100a7083c029c26500a72a94029c8c700a70c6c029ca6700a729b4029c15900a721ac029c41700a7069c029c66900a701dc029c05300af2b0c02bc92100af2acc02bc8c30f39014e56280539562014e26c80538a5e014e45f80539222014e43780538ffe014e55b80538f3a014e118805390b2014e0d0805382ce014e42e8053853a014e17d8053836a014e419805384520cd2028c7a100a30ab455e404f958a013e2e4873680731c1401cc13500730f4c01ccac500730c5c354402995520b9a00fc3850c35002e24a85688003002c000c001003f0e0c00fc01f00530d8c014c02900732dac01ccac3007300e4027c435157900e600f8039805200e65b58039958600e618e8039844e00e6000803988be00e601c804f9392128201cc0010073014401cc039009f002c027c029009f007c027ca11009f2dac027cac3009f0d8c027c383009f10d4027c31d009f0f2c027c157009f013c029c83900a72ae4029c40500a72aec12740518002014629a8039800200e61c1803984d600e601c805188be150201dc44d0077115c3cc4039801600e60008039805200e600f8039942200e65b58039958600e61b18039870600e621a8039863a00e61e5803982ae00e60278039806200e61358039897e00e601d8038809f089c027c7ef009f2724027c45f124100ee01d804f8f660da201cc001007312fc01cc4bd0073002c01cc01f00730d8c01cc383007300a401ccb6b00732b0c01cc31d00730f2c01cc157007310d401cc0310073284401cc227007309ac01cc04f0073014c01cc6d500731c6401ccb5900732adc01cc051007317cc01cc7f30073) (q (ReplayFast.packedGroup 6 0x2ae200ac001002b099400acaa9002b1e8400ac501002b0054015c67700572ac4015c06f0057026430d401586c200565618015800200563d0801595520056280801586c600560078015809200561328015933a00563ad80158e4e005655c8015802a00ae159802b807a00ae01580518f7601460738051877e01460fa8051893a041200ac001002b003c00ac7a1002b1d6c00ac361002b0d8c00ac049002b099400ac71f002b2aa400ac46f002b0f6400ac0af002b1df400acacd002b00a400ac007002b00f400ac02b002b1d1400a404d809a013e1bb804f8176034a026c06f009b026c2ee404995760126559804986c20126561804990aa01261328049933a01261aa804986b6012601e80498d62012606c804981a601264368049908201261c0804986ee0126027804981362ac201ecac3007b000401ec00f007b01dc01ec075007b01bc01ecac5007b2ac401ec99b007b21c401ec5a5007b1ffc01ec431007b04f401ec851007b13a401ec833007b093401ec8f503cd00ae000802b955200ae3d0802b8c36140200bcab3002f005c015c075005701bc015cac500572ac444a40258c4600965a78626802f000400bcaa9002f1e8400bc5010c35005641d843a801b003400acabd002b097c153400d802a0036581800d95660036553800d800200363d0800d802a003600b800d80560036024800d870a0036200800d8b1e003650c800d84620036113800d801a00964908025863a009618a802588a2009622f802588b600962518025807a0096562802582e60096533802594de009647a80258e0a0096073802595ca00960ca802595620096012804d8cde013616c8054804b163c012c7a1004b0274012c75b004b07ac012c025009b046c11f401991ea1a6a006cac3001b2acc006c015001b005c006c02b001b2a9c006c001001b1e84006c385001b1004006c58f001b089c006ca19001b0d04006c6f5001b172c006cac5001b003400ccac50033000400cc7a100332adc00ccac300332a9c00cc09d0033026400cc1f500332ac400cc04d0033019c00cc16f00331afc00cc01900a3116c028c8eb0435003604e800d800200363ad800d813200360fa800d9562003600c800d80ce003635f800d847200360dc800c80930004024c7a100930184024c2270093151c024cac300930c54024cac5009319f4024c31d0093117c250402b802e00ae559802b954e00ae000802b8f4200ae00a802b805601262008049956601260008049954e012611080499586012600a80498f4201260288049802e01260158049809201e62c78079943201e61188079844e01e64a9805589ca01560cd8055800201563d08055956e01565538055813a015604f8055813201560f580558e8a0156558805582ce01565668055808a01564f28055827a015655c80558836015656280558d7e01564c480558c0a015610f80558d26015602a8079867201e642e807983de1d6a02acacd00ab142c0474049956e012655380498442012656180498c8201260308049918601260248055844e059a028c00100a32a9c028c22100a32b0c028c7a100a3140402840179566005e55380178002005e3d08017802a005e04e801782b2005e435801780aa005e55b801790c2005e3ad80178132005e5588017802e01e604180798b4601e62008079958a01e61d5807984621c3202ac15900ab01e402ac1a1158500ae436802b819a00ae533802b8a7e069a00ac01500572af4015c25f054d005600a802b954e00ae559802b810a00ae048802b805601564468055958601560288055880201562c78055844e01560008055954e01563d0805584ca015604080558336015618e805587960156490805588be015622d805588c201562518055958a015608d805582260152028caa700a30c740284025954e009650c8025804a01ee3cc8ab880b712ec2c7404d890e013602e80a0805700ac026c45f009b00ac026c05b009b2b0c026c085009b0054026c091009b01ec026c19b009b0994026c001009b1e84026caa7009b299c026c173009b020c026c451009b116c026c31d009b2b14026c799009b0f2c026c3b3009b23d4026cab9009b0d64026c113009b0134052c76f066501ee132807b800201ee3d0807b954e020202dc26500b7005402dcab300b7021402dc09100b7000402dc7a100b7003c02dcaa700b7244402dc45f00b7019c02dc3f900b705cc02dca6f00b7166402dcac500b723d402dc61b00b701bc02dcab100b7016c03dc12900f7288403dcabb00f72b3403dc281003100ae559802b802a00ae042802b812200ae132802b8c7600ae558802b834e00ae03a802b958a00ae553802b80ee00ae032802b80d600ae050802b814a00ae06b802b833600ae089802b880200ae562802b800200ae3d0802b954e00ae132802b80a600ae475802b956e00ae0d0802b8b1e00ae015807b94de01ee08284ba80570004015c23100572864015c19b005701ec015cac500571afc015c00f005700ac059c3cb0167236c059c30d01670fc4059cab901670094059c26d01671d6c059c13d01672174059c58101670cb442b402b800200ae007802b86b200ae081802b8e1e00ae199802b957600ae001802b8c1200aa029c05314cd029613280a5800202963d080a5887e029633e805380a629ca050cab101432b14050c6bf0143) (ReplayFast.packedGroup 6 0xa62158050800f1c14003c00714dd004e00880139576004e12980138e46004e02a801381ce004e0d880138302004e0bc801382ee004e0bf801391f2004e0b3801382de004e01b8013802600a601580298c8a00a61608029815a00a6470802880ab2aec02ac25300ab031402ac06b00ab019402ac64500ab08fc02ac08900ab060402ac17900ab23e402ac16700ab05bc02ac01300ab015402bc36100af0d8c01e405587a201561e580558126015603e8ace80a71c14029c51314dd00ae129802b845a034a00ac001002b1e8400acab3002b003c00acaa9002b140400acabb002b094c00ac75b002b073c00ac02b002b080c00ac3d3002b234c00ac4b7002b12d400ac4dd002b0a3400ac01500a717cc029c6a100a71914029c1d700a715ac029c25709a1005655d801584a600560e780158406005625b80158002005600780158b7e00564d780158db2005655880158696005628d801480570004015cab30057003c015c7a100571d6c015c1cf00570044015caa900571404015cabb0057094c015c02b00a717cc027c0c1009f032c027c645009f069c027c705009f14dc537402b957600ae015804986c201261b1804986aa012601e874280570044015cabb0057094c015c3cb005722b4015cac3005700ac024c49d034d00ce04b8033957600ce1298033955200ce00080338f4200ce1ec80338d2600ce01480338e8a00ce02b80208053094c014c3d10053066c014c49700530d8c014c03d009d008604f8021830e00863b583a0802b163400ac8a31041004600080118f42004655480118a02004638f801188ea0046008801584ca005600a80218c36008600080218cee00860378ab0802b000400ac011002b19dc00ac09915610046010801181e2004600080118f42004655480118dfa00465548011802a0046008802980fe00a613280298c3600a600080298f4200a65548029933a00a61328029802a00a6008802980fe00a603a8029834a00a65628029918e00a62a18029841e014a008c02100230004008c26500232aa4008c7a1002303c4008c501002300a4008c61b00230004008c7a100231c7c008c99d00230054008c02100230044019caa900671404019c0f1006701dc019c075006701bc019c6ff00672b14019cab100671b44019c6cb00670474019c59500670ce4019c3630067251c019c3190067286c019c2ff139900a600080298f4200a64ce8029802a00a60108029802200a655480298a0200a6078802984ca00a60148033956600ce566803383ea00ce110803384aa00ce3468033820a00ce5618033834a1832008c02100230004008cabb00230044019c0f100670994159402180020086010803387ce2aca010c00100431e84010caa900430054010c71f004311dc010c021006702bc019cacd00671404019c99d00670f64019c02900670994019c61b00671864019c077006701bc019cac500671bfc019cab100671cec019c8cb00670474019c6cb00671dec019c77f00671424019c59500671d6c019ca730067251c019c1f3006717a4019c2d3143500a655980298e8a00a6110802983362b0a010c00100430084014c3e71565008600080218f42008655480218e3e00864ce802184ca008600a802187b2008634980219576008623b80218a0200860108029805200ce566803381c600ce03b803380ea00ce4c98033958a00ce2c98033956600ce0eb8033801e1d6a014c00100531e84014caa900530054014c50100531c7c014c26500530f64014c69300530084014cabb005311dc014c46f00532674014c6d70053038c014c0770053264c014c24500531c14014c03314dd008638f8021800200861ec80218d26008623b8021956600860f58021812e008604f8021844200860998021958600860cb80218d32008602c819a802b1c7c00acaa9002b000400ac7a1002b11d400acab3002b0054010c00100430084014cab700530994014caa900531e84014c3c30053190421340158042005600a8029956600a600080298f4200a655480298a0200a61e5802989ce00a618e8ac280432acc010c26500432aa4010c00100431e84010c02100530f0c014c6410053084c014c693056500860008021802a00861328021933a008638f8021955200863d080218a0200861e880218856008601480218042012633b80499562012604c804880430004010c00f00431e84010c75b00431c9c010cab90043008402ac05100ab01dc02ac6ff00ab0acc02ac77b00ab1e0402ac1a500ab1eec02ac7f900ab137408240518002014630d805181a601460fa8051822e063a010c3d900430084028c77d00a31374286404980de186a014c00100531e84014caa9005300a4024c50100930994024c001009319dc024cab100930264024c001009319dc024cab1009301bc30d4029957600a6000802984ca00a6014804985660042014c0010053003c014c7a100531d6c014cabb00532aa4014c71f00532674014c01500531404014c42b00530f44014c265005311bc014c3d900531a4c014c049005301dc014c9930053075c014c7050053001c01440498002012630d8049809e01260fa818e80570004015c00f005701dc015c075005701bc07b401595660056024801584ca00565548015800200563d08015802a00ae1e1802b8c8200ae221802b81d200ae566802b8aaa)))) (q (q (ReplayFast.packedGroup 6 0x232400bc1e5002f205400bc019066900561b08015915a0056436815a80230d8c008c6430c39001e0008007800e004600880158052005600a8017956e005e0ab8016805300ac014cab30053001c014c0110053055c014c0330053230c014c00100532acc014c00f00531a540144033800200ce3d080338c920042015c01100570004015c7a10057192455b401585722aca008c011002b005400640179566005e461805a802b000400acab3002b003c00ac7a1002b2aa400ac007002b00ac00ac033002b099400ac015002f00d400bc433002f2b0c00bc547002d00d6559803582ce00d64618694802b1c8c00ac3f5002b00543fc4033805600ce5548033800200ce3d08033956e00ce391803387ea00ce3fc803384be00ce34982b28057001c015c641156500a62158166804b069c012c45b0a4d005634982b2800f001c00ac001002b0054012cab3004b055c012c7a1004b2aa4012c6a1004b1924012c02500532adc014c7a700532ae4014c05b00530d8c014c22100532b0c014c7ab00532b34014c475005303bc014c0ed00532c24014c51f0053051c014c141005300a4015c2e3159d00a65548029800200a63d08029802a00a6559802988ea00a600880298c9200a655b8029800e00a635080298f4e00a655c8029804a00a61108029958600a628f8029829200a6132802980ca00a60d3802988b618aa012c011004b0004012c7a1004b0054012c649004b2adc012c007004b2aa4012c6a1004b11d4012c7a7004b2ae4012c7ab004b2b34012c0ef004b03b4012cb09004b20ec012c87f004b00a4012c363004b2ae4012cab3004b0994012c8c9004b2b0c012c433004b0b8c012c51f004b00942864029800200a65598029801e00a623a802982ae00a630e802984ca049a00ac011002b003400ac001002b1e8400ac01500532aa4014cab300530044014c50100530d8c014c361005300f4014c2650053039c014c49d034d00961ed802380ca1a0a00ac265002b0054011c8cd158900560088015800200563d080159566005655480158a0200561e58015802a008e03780239562008e4568894802b12740d340079552001e00080078f42001e55d800784a6001e003801582b200564cd8015958a005600a80238ada11d200ac007002b266c00acac5002b0e0400ac075002b2aec00ac253002b0054011c3630047008c012c58f004b2584012cac3004b1c3c069402384a6008e1aa802386b6008e35880d2802b001c00ac99b002b23345624013804a2aca003c011000f2aec003c253000f2aa4003c001000f1e84003c501000f001c009c015002700ac009c157002711d4009c5f300271a84009c649002703c4009c01300472acc011cab700470884011cac3004700a4011cacd0047014c011c02f0047008c019c1c3006707b4019cab90067147c019c97b006700cc01acab1006b01bc01ac0430a2100ce3ea803390ba00ce0198035801200d60b98035866e00d6234803480472b0c011cab7004703bc011c0ed00472aec011c2530047091c011c64500470914011c0c300471c3c011c181004705dc011c1a700470b8c01140338faa00ce5598033844200ce5618033956e00ce42e8033801200ce08f803382ce00ce336803387fe1d62014c15700530044014caa900530004014c7a1005302e4014c6d7005300a455c402b800e00ae008800c802b001c00ac011002b2aec00ac253002b2aa400ac001002b1e8400ac0150057055c015c475005717cc015c6a100571924015cab30057003c015c22100571d6c015c10d00572b0c015c0130057073c015c02900572ae4015c72900571f54015c72b00571ecc015c75d00572b34015ca1b00571124015c8d50057014c015c9bb005722f4015c3390057075c015c335005728a4015c183005729cc015c24d105d00a655b8029957600a61298029840600a60b8802987a600a60a480298eae0f6a00ac007002b004400640078002001e3d080079552001e2808007800e005655b80158c92005600a80298cde00a64d78ab0802b2acc00ac007002b2adc00ac723002b000400ac7a1002b192400acaa9002b140400ac2bf002b22b456140078002001e5598007801e001e3d080079552001e28080078022001e55d800784a6001e003801582ae005623a80158be600563508015824e005630e80158c4e00560098015802a00a6566802980a600a63848029859600a6014802b838600ae0f6802b957200ae015803395862322015cacd00570d8c015c4330057147c015c50d005725ec015c8bd00571334015c26d00570014015c17300570ccc015c1210057063419b4029957600a610180298c8a00a625b856a802b000400ac7a1002b1b5c00ac0a3002b080c00ac3d30b35004e000801383d6004e55d801384a6013a003c001000f1e84003caa9000f1404003cabb000f094c003c007002722b400b4007802a001e00080078f42001e55980079552001e28080079576001e12980078132001e0f580079562001e33780078d02001e33280078092001e1e880078e8a001e56680078bf6001e01480078566001e01080078066001e05c8007800e004a014cabb00530124014c3d100531d14014c09f0053025c014caa900531a4c014c02900571c14015c115005702c43814029957600a6024802987a200a6000802983d600a6129802980aa) (q (ReplayFast.packedGroup 6 0x560088015800a005600d8015802e00563d080158dfa005600a801f9576007e128801f801e007e55c801f803e008655d80218386008655380219566008655b80218f42008625a802180720086453802182ce008602380218d2a008612280218be6100200fcabb003f2ae400fc1c3003f2a9c00fc001003f2acc00fcab7003f1e8400fc6fd003f094400fc00f003f143400fc01f0043059c010c16f00431a54010c21100430084018401f9576007e0e1801f84a2080a00bc005002f000400bcab3002f003c00bc363002f0d8400bcac3003d00560088015956e00560028015800200565598015801e005600380158f42005600a8017802e008e55380238036008e37e802380460096046802587ae009607880258802009634a85e080472b34011cab90047133c011c27d00471434011c4b5004700e41ae401f8036007e05f861c802f000400bc7a1002f2a5c00bc89f002f1eac00bc503002f1a8400bc159002f0aac00bc3d9002f2b1400bc3170da900565598015800a00560088015800200560078015956e00561b18015956600560b380158d2a006a008c00500232acc008caa700230994008c0010023199c008c00f00231e84008c639002300cc008c6fd00232b14008c8ad00231c04008cac3002326bc0554005954e00161328005800200165598005801e001600380058f4200160088005956e001637a80058b960016562800582ce00160b78005826a00163828005802a001655d800590f6001600f80059572001600280178046005e25180178942005e00b802582ba009622d8025805e0cda011cab70047059c011c04500471bd4011cac500470004011cab30047003c011c31d00470c8c011c31100472b0c011c02700472324011c019004704f4011c603004709b4011c20712d1007e55d801f956e007e003801f82ce007e022801f84ca007e2e5801f90fe007e453801f8386007e012801f896a007e06e801f806a070200ac001002b1e8400ac007002b004400acab7002b1bd400acac5002b04d400ac705002b059c00ac045002b05bc00ac265002b2acc00ac00f002b140c00aca2d002b005400fcab9003f1e9c00fc053003f1a8400fc017003f0c7400fcac3003f232400fc0191239005655b8015959a00561f780158b960056453801582760056267801588b60056039801584b200560d380158646008a008c00100232acc008c00700231e84008c011002b005400fcabb003f013c00fc033003f2b1400fc135003f1c1400fc01f00572aec015c04f00570004015cab30057003c015c7a10057055c015c0f100570a44015c66300572b34015c0511585007e00b801f863a007e1ca801f818e007e561801f9562007e464801f805603d200ac011002b000400acab3002b003c00ac7a1002b1c9c00ac7a7002b1d6c00ac033002b196c00ac671002b2b1400ac135002b1b7400aca2d002b13bc00ac339002b13dc00ac9eb002b1ddc00ac3ff143d004600080118f42004655980118022005655d8015809e00560198015958a005609a80158e0a005655c8015838600561328015801e00560038015802a007e0ab801f8be6007e076801f81de007e017801f8cc6007e122801f9586007e18e801f9246007e17b801f8a62007e22d80f8802b001c00ac001002b1e8400ac017002b031c00acab1002b026400a40178d5220fa00ac265002b01bc00ac63b002b056400ac38501c5004655c801184ca004600080119566004600780118f42004600880158066005656280158dba00562818015959a005626780158a1a00560f68015896a00560fa8015803e00563ad8015800200563d08015826a00563be80158d42005636e80158e5e00562778015802e0056558801586e600562168014803f000400fc7a1003f099400fc65b003f19bc00fc671003f0ce400fcab1003f0d3400fc06f003f18ac00fc017003f17cc1e3401780de005e13280178002005e3d080178dce007a008c00100232acc008c00f00231e84008c36300230d84008c011002f190c00bc01700ab2b0c02ac15700ab25ac02ac1d500ab287c02acac500ab08e402ac13500ab1b7402ac3f700ab006402ac1e500ab28b402ac30500ab0cd402ac33900ab1cc44574005808a00160008005956600160078005800e00163d0800586c600161aa800586b6001602980058d2a0016002805591d601560ab80558a72015653380558e7a1b62029cab300a70d8c029c36100a704f4029cac300a700641364051800e014618e805184ca01460288053805e01ca028c00700a30004028c7a100a322b4028c86d02b5013e132804f8002013e559804f801e013e1aa804f86c2013e008804f8c86013e561804f82ae013e4a2804f81c2013e04b85dc809b03cc026c0eb066901262ed8a18807b2acc01ec695007b010c02f402584a6009201bc2f7006f0f744914035957600d612980358b9600d643d8035914e00d622d8035835e00d610a8034804f009c01bc087006f116c254402b84a600ae373802b805600de1c28738806b000401ac06b006b065401ac861006b12a401ac4a1006b0c440434033800e1c6a014cab1005319dc014402b84a600ae037804c80531724055401786c6005e321813c802b000400ac731002b001c00ac7a1002b04d400ac6dd002b28b400ac77d002b0ce400ac6a1002b005400bcac3002f) (ReplayFast.packedGroup 6 0x860008021802a008633380218006008600380218706008633b80219562008600d8021956600860078021803e00862268021956e0086215802188ae00864538021957200861f7802188ba008656280218cf2008645680219586008600c802183920086010802391a2008e0b78023808a008e0208023827a008e3018023840e008e0318023891e1f62010cab900431e84010cabb00431cec010c72700431e9c010c2d102dd007e559801f956e007e082801f91a200f200dc26f000500560018015800e005622f801584de00561c180158002005600a801b956e006e2f7801b80ba006e561801b9562006e25980179566005e08280178b0e232200ac003002b117c00ac26f002b2184000401388be004e137801390c20002002cab9000b1cb4002c9e5000b1ecc27d4003800a000e11380038006004e55b80138856004e21780139586004e55380139426004e4648ab280070014001c22700070004001c7a10007000c009c7190027004c00ac58f002b2a9c00ac6fd002b11d400ac4011565004e00180138002004e00280138c962aca005c7a100172aec005c7a700171c9c2ae40038002000e0028003844e000e3d080038006002e006800b954e002e317800b8d42002e50d800b9566002e272800b801e002e446800b9586002e132800b883e002e2bc800b958a002e09a800b8e0a002e53c800b8e3a002e24d800b8efa002e248800b90c21d6a001c005000710a4001cac300070004001cab30007003c001c5ad00072514001c2650007000c005c6171589000e5538003800a000e55980038016000e55d8003883a000e20780038852000e1138003802e000a005c265001710a4005cac300170004005c5ad0017003c005c94500171074005c40f0a4d000e00280038852000e56180039566000e2d680038002000e00780038f42000e0098003827a000e0ab8003826a000e28180038e0a000e5168003959a000e34580038006002e00a800b820e002e266800b8726002a00bc001002f2b0c00bc265002f2acc00bc5ad002f003c00bc945002f1e8400bc019002f04d400bc503002f005c00dca2d00372b3400dc75b003709b400dc66f00372ae400dcab10037133c00dc01b003f26bc00fc5f3003f15cc2c2401b8002006e132801b8f42006e1c2801b82b2218200bcab3002f2b0c00bc731002f28b400bc68b002f0cd400bc13d002f08ac0f24015800200560018015861e00563b081ba800b001400acaa7002b000400acab3002b001c00ac015002f005c00dc01b003f1e8400fc6fd003f007c010c47500431bf4010cab700430004010cab30043003c010c167004319fc010c03d00431a54010c62700432ac4010c8bd004322cc010c031004319dc010c3b900431d6c010c6a9004306e4010c1730669007e55b801f8002007e559801f801e007e200801f8d2a059a00bcaa7002f000400bcab3002f003c00bc007002f1e8400bc00d002f099400bc6f5002f055c00bc6a1002f11d400bc5cb002f2b1400bc135002f1c1400bc017003f2ae400fc01f00430c74010c3b900432b0c010c33f1221005e55b80179566005e33f80178c3a005e0b780179192005e35180179586005e22d81a0802b005400bc005002f2a9c00bc001002f2acc00bc7a1002f223400bcac3002f0c7400bc01700431bf4010c6390795005e0038017800a005e55380179566005e0008017911a005e5618017863a005e00a80178f42005e00680178be6005e350801788ea005e584801781da005e07780179242005e35480178946005e18a801787aa005e22d801794ce005e5378017958a005e06f80178e0a005e47a8017803e005e0108017959a005e3d580178152005e12380168043001c010cac300430c74010caa700430004010c7a100431a84010c6a9004329bc010c7050043007c010cab90043128c010c0df00432484010c45b004303bc010c0ed00432c24010c47500430994010c59f00431d14010c1c5004300b400b401f84ca007e3d3801f8f66007e017801f80e62b3200bc001002f1e8400bcaa7002f001c00bcab3002f1aa400bca6f002f1c1400bcac3002f0c5400bcac5002f128c00bc5f3002f055c00bc265002f003c00bc017003f00bc00fc531021d005e55c80178f56005e3be80178236005e56680178eb6005e32880178b3e005e24180178d5a005e56780178c4e005e0538152802b001400acaa7002b000400acab3002b003c00ac007002b1e8400ac363002b286400ac015002f2adc00bc017003f006c00fc69502cd005e00680178dea005e3508017876a005e5628017867e04d200acaa7002b000400acab3002b0d8c00aca19002b163c00ac06d002b003c00ac7a1002b223400ac395002b2b0c00ac353002b0d6400ac011002b003400ac01b002b1bf400ac667002b1c6400ac50f002b122400ac2af002b188c00ac3cf002b1d6c00ac7f9002b096c00acab1002b06e400ac239002b1d9c00ac693002b013400acac5002b01c400ac1d901b50046000801195660046007801182ae004623a80118d6a1872002c001000b2acc002c007000b1e84002c0050023004400acab7002b2a9c00ac01b002b1bf400ac015002f234400bc001002f2acc00bc00f002f011400bc695002f189c00bc8bd002f00c400bc401002f09b400bc3b90b8500565538015800200565598015800e))) (q (ReplayFast.packedGroup 6 0x2e007800a800b000c002cab3000b230c002c007000b000c002c001000b2acc002c00f000b1904002c005001b2b0c006c00d0027117c491400d80060036559800d8c820036000800d89120036558800d801e0036003800d800a0036561800d955600363d0800d8b620036533800d82b2248a004c009001b2adc006c003001b2acc006c641001b0004006c00f001b0034009c8c3002701a4009c69502cd0036004800d956e0036001800d95660036000800d801e00361a1832080132acc004c00300132aac004c009001b0c0c006c641001b0004006c7a1001b096c2134009800e0026004800d88be0036137800d80ba0036558800d80060036559800d8c820036000800d801a004e461801392460fb2004c0090027000c009cab300270004009c00f0027001c009c00d00172adc005c42b00171e84005cab300171904005c71b00172b14005c67d00170564005c92300172b0c005c8c100171a540b340098006002655980098c8200260008009801e002600280099586002600180098002002600380098f42002600680098852002618a8009958a002633e800982b2248a002cab3000b23044184003802a000e55380038002000e00180058706001600380058f4200165598005801e00160098005802e0016002800982ae002631c800981e20026076800981de002623a80098be600263508009956e0026004800b8eb6002e00580198a6e0066226801988ae006622080199586006621780198abe006600c801b8522006e3d3801b8092006e323801b959a006e55d801b86c6006e05b801b85c6006e241803e80332ae401d400b8342002e2208ac280132adc004caa7001319dc004cab1001300f4004c00900172b0c005c42f02cd002655980099192002630e8009852619fa002c001000b001c002c003000b0e0c002c015000b2acc002c00f000b005c002c1c9000b006c002cab7000b163c002c227000b1e84002c00500131d6c004c1cf00130024005cac300170c74005c19b00170684005c3cb00170ecc005c4a3001714dc005c44d0017115c005c3590017002c00cc72d00331c9c00ccacd0033156c121400b95721e62004c00100130054004cab30013003c004c7a100130014004c75b0013073c004c0170013000c004c00700130724004c58f0013089c004c45d00132b14004c0130013083c004c0950405001600980058006001600a8005800200165598005839200162c78005844e00161c18005801e001600b80058036001633b8005956200160028009841e007a002c001000b0054002c013000b000c002cab3000b0724002c58f000b089c002c677000b2ac4002c01b000b2adc002c457000b0014004cac30013010c0b34005800200163d08005802a00165538005802600160018005800e00165598005839200162c78005844e001622e8005958a0016118800589c2001600e80058012001633b80059562001633c8005870600160078005802e001600d8005956e001600c800581320016010800595720016002800b8016008e1368023959a008e06a80238c36008e09e802387de008e056802380c6008e17d816c8043193455b401d94520b2200dc58f0037117c1f1401784d6000a009c00100270054009c00300270e0c009c00700270034009c26f0027117c009c1570027005c009cab70027004c00dc20f0a81005e55980178002005e02e80178342005e55880179586005e464858680270004009c7a100270054009caa70027001c009c00300270034009c6a1002720e4009cab9002717cc009c0ef0027055c009c45f002709bc009cab30027003c009c38300272234009c013002f0f8c00bcac3002f1d6c00bca1b002f284c00bc31d002f248400bc607002f107c00bc63b002f06bc00bc1cf002f139400bc031002f1b8400bc0df002f118c00bcab1002f022c00bc17b002f086400bc373002f17fc3134015954e00565598015800e00560008015802e005632580158f42005600a801b8006006e007801b8966006e1c1801b88ba006e562801b80360076010801d8eb600760e7801d803a008e01480239586008e1b08023886a008e45680239246008e0ab80238c72008e148802380762ae2010c01b0043000c010c00700432acc010c0010043005c010c64b00431174010cac500431e84010c0150043003c010c4b300430e0c010cacd00431d6c010c1cf00430074010c02900432b0c010c361004300dc286401d8132080a00dc26f0005005e00380178006005e00080178966005e13780178706005e22f80179246005e561801780ba005e00b8ab0802b000c00ac4b3002b005400dc0070037000c00dc38300372acc00dc0010037199c00dcab7003710ac00dc01b003b117400ecac5003b0074010c00f004319dc010cab1004319e4010c65f00431e84010c01f00431134010c4570043229c010cab900431ecc010c6a1004322b4010cac300430064010c8c900432794010c04b0043183c010ca2100430b24136401f9566007e55b801f820a007e0b3803c803b000c00ec4b3003b2b3400ec001003b2acc00ec00f003b006c00ec015003b199c00ecab7003b10ac00ec677003b2ac400ec003003b0e0c00ec7a1003b007c00ec537003b113400ec457003b229c00ecab9003b008400ec157003b03c400ec5f3003b0db400ec131003b0074011c16d0079) (q (ReplayFast.packedGroup 2 0xc002c641000b0014003c8c3000f175c003c227000f001c004cab700131a540b340078002001e55980078006001e00280079186001e55580078bae001e3d0800780220022002c00b000b001c002c005001b2adc006c42b001b000c006c009001b0f24275400b800e002e002800b8006002e000800b9566) (ReplayFast.packedGroup 1 0xab500030004001cabd0007097c001c0f100070a9c000c00100072acc001c00f0007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000000000000010000001000000100020002000000000121201001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000000000000010000001000000100020002000000000121201001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000000000000010000001000000100020002000000000121201001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 36, 45, 48, 53, 56, 97, 113, 128, 156, 184, 244, 249, 253] 0x2210000000000000010000001000000100020002000000000121201001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 18 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
