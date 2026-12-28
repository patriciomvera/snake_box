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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x17940744025956a00960698025819e009657e8025879600961e78025820a009601280338066039a0a1c12b0287279408f4023956e008e38c80ba80430534010c143159d007e55a801f8046007e010801f803e082612881d6840f1dc455c4203958a080e3ff82038b92215a100c0a501d105e640b8179901e05e20facacd03eb063c0fac1e103eb2af40fac7c1055507ce3108ab2827b2ae409ec077027b183c09ec1f9027b1dc409ec739027b073c55d4139827a04e609c8ace827f04fc0f9c15101dd07c604b81f181aa07c600981f883df2ae40f7ca0303df185c3b841e183c22b3201bc4a5006f00dc25041ed886207b64b68ac283d72b140f5c85503d72da442941e986ee07a61be80e683cf0e5c0ea41e58b062ac20f1c07703c702640f1cab303c72ac40f1c5fd03c7167431041e193ca077a0ddcab5037701bc0dd41df95162b320edc3610795075e55a81d78166075e07381d7812e03520eac3530799074e1e781d38796074e1ac81ac83a3025c0e8c09f035907062fa81c18c0203a20dfc9e5151d06f603881bb813206220dcca87159906de0c481b781322ac20d2c96d025d02d655a80b5812e02d605a80d4833f06940cf41b5894a06d625081b5809206d601b80ee83671eac0d9c7b303672aec0d9c1c3157106b61c681ad8726039a0d5c773157103ce3fa80f38ff203ce07982b281772adc05dc5ad017725ac35e40b3816602ee05d80e68277052409dc13b01dd06a60e181fe834b0a2c0d2c7ad1575068e1c1818883430a140d0c29503432af40cfc7b51571067603a80ce83372b340cdc78103371b440cdc77b03372a2c0cdc9e101ed051e55e814781e2051e12d82a6828305040a3c147159d06663d587f2832f289c0cbc523159906562d686be83272b340c9c7ab032728c45454191843e2ae20c7cacd031f2a740c7c9e5031f1ecc545418d856e0be20c5c1a7031706c40c5c0150317011c0774189819e2ad20c3cac5030f263c0c3c0e510b5060e13e818384e2060e13f8183959a060e55d8183944a2a2a0c0cacd030328940c0c7ab03032a5c545417d935e05f64d680f682f726d40bdc9b701ed04c6343813082f31c4c0bcc71d15a105de18a84a082b31b440ac41758e4604320b9c9d302e727540fb4007800e0fe20b8c47902e311c4077416d8f561fd20b5c78b157505a64b5816992da05a60b68ab682cb12cc0fb416382d62ada0b0c317079d057e3ca815f8f4e1fd2013cacd004f009c0afc02b0ac9045655d81159572045639c811481fb1b6407e415d84fa0aca028c03f00a3012c0d740418082014602881ae814f2b34053ca8b014f2a24053c08d014f025456840a1814e028630080a18142057655c815d84fa056e5448acc82b31b2c07b4157918605564648155919e05565618155863a0f2a0a9cab702cd053e01d80ee829726a40a5c463158905160238145809612a209bc0f3156904d605080e882672ae4099c72902671a643b941318d1e03da097c45f094104b62c58ab0825727bc095c9e702572ae4095c4e5159904a633581298cb203da093c515024f28cc566412580ea2b12091c567159903f636e80fd82fa03f607b80fd81fa03ba090c35b02430d54073411f8aca2b32089cabd0227044c3f640f581e203d607a811d8fda2af208dcac913f10466560881e822f2afc1674115958e076a089c643156504463fa8abc821f0c74087c45f094104360b88ab6821701dc085c09902171874084c5a51561041e4f28a14820b0f2c082c027079d040e34481038d2603da080c9d3020327540fe40ff944a29aa04ec477013b11fc0774077956a01de04e8077956201de2f78ab2801701dc55a40098012002e59e800a81fb002407ecb3b0015001e00480079672002a002c005000f2cd400340fb800a03ee599800681f3002407ccb0f0015000e00280039602001a000c00100072bdc00140f7959203de5608ad881df2b1c077cabf15ad03a656080e995922b52073cabf01cf2b1c56940e59306002a071c981001503864bf800a81bf25f400540dd92f6002a06dc977001503664a2800a81a3250c00540c99282002a063c93f0015031649e800a818724ec00540c19272002a05fc933001502f6496800a8173249c00540b791be001a058c8dd000d02be46b80068157235400340a991a2001a053c8a9000d029645380068147229400340a19146001a04dc89f000d0256433800281272184001409190ba000a047c70f0005023638580028117195400540898ca2002a043c64f00150216326800a8107192c00540818c92002a03fc647001501f6322800a80f7178c00340798bc2001a039c5df000d01b62ee800680d3176c00340678bb2001a031c5d7000d01862e9800680bf1704001405d8b7a000a02dc5bb000501662cd800280af166400140538b22000a028c4470011012e2218008809310fc0044047887a0022020c43b001100fe21c8008807b1024004403b880e002201cc401001100de1fd8008806b0f94004403386e20012018c36f000900be1a58004805b0d24002402b86860012014c3410009009e19f8004804b0cd40024023800a008e197800680430014010c32d000d007e002801f8652001a00ec3050001006e0de80008033041400440178202002200ac0ff0011004e048800480230224002400f810e0012006c02d0001) (q (ReplayFast.packedGroup 6 0x36607580d981b2091607b80a39586028e56280a39562028e3ff80a3954e028e4c780a38146091652f824593a209160f58245907a0916074824580660916096824580d207ca009c6410027190c009cab500270e0c009c1a30027274c009c09700270354009c013048b07e426041658ffe069202cc45f00b1043e561810f8b4a043e3ff818480b3190402cc64300b32ad402cc38300b30164087c1db021f2b0c087c9d3021f12cc087c05b021f0764087c317021f2b14087c165021f2ad4087c383021f190c087c1bb021f2ac4087c7ff021d059655a8165870605960dd816595620596158816483b30f2c0ecc3cf03b300c409040598c86016655a80598706016602c81d983762ac20dac94d0369016622f8058836b256407b41a38432068e18e81a38062068e1e581a3820a091202dcab500b7025c02dc0d500b7004c0fe40598c8601663208059956a01661c1805993a6016602c805b80b6068e3f281a38092068e18b81a3863a068e56181a3834613020d2c077034b02640f241a3958a068e3ff810f8b4a043e4e9810f956a043e1c1810f8c86043e0dd810f821e068e16181a380ee07da087cab5021f068c087c1a7021f01dc087c6f703c901260ab8049894a01262508049806e012615480498092043e0f6810f8842043e077810f959a043e260810f820e043e55c8091838a07fa02dcab500b7274c02dc05b01230c74048cac301230c5c048cac501230ac4048c1f70981016e02c805b8c86016e320805b956a016e1c1805b82ae016e4e9805b894a016e1e7805b804a016e2a5805b959a016e54e805b80b602465618091898202462d28091956a02460978091834a0246161809188420246083809180ee02460da8091957202460e281f880b710bc25040598c8601663208059956a01661c1805982ae01664e980598c7e016631e8059956e01662d18059821e01663f280598e2a016602c805b864a016e18b805b863a016e562805b9586016e3ff805b92d6061202ccab500b30e0c02cc1bb00b32adc02cc3cb00b30f3c02cc10500b3009402cc21f00b30aa402cc03100b3002c02cc07500b3130402cca1500b3097c02ccacd00b32b1402cca5f00b3296c02cc9e500b32ae402cc1d900b32b0c02cc7ff00b307ac02cc18500b303ac02cc25500b3024402cc05900b5076625081d986b2076620f81d981ce07660da81d9812e07660ec81f8821f2adc087c5a3021f02ec087c261021f2b0c087c1ed021d00ce2f6803285631ffc158c5a5056301dc158c09905630794158c5c905610b1656182c5929a0b1650a82c58192087202dc05b15a10b0e00582c380ea0b0e03782c383ca0b0e3ff8ac485632ac4158c0bb05631694158c2b105870b0c0d3429f853e0962161c00b03c90b0618e8ac28573240415c42bf884e0afe20d80ee85472adc151c1af05470a8c0b7424586b2039a10cc3d104332c941e74139958604e64648139958604e63ff813992c204e62d28244804304e4010c02101dd05b60b68aba8023004c008c01104310af64f082bd929a285215dc6d101ed0ae647f80e8856f03f414442b5835a0f42158c1a7056308cc158c06f05632b14158cab105631ffc158cac3055f0c74157c42f09410ab61198ab485572b34155c7ab15750aa625282a98a960f3a153c31700490a9637d81a685470054151c0ef0547104c151c03b0951076e18e81da854301dc0f9424590e206120bacab702eb05d4122caed02dd01160228245848a2ac214fc05303e50a7621781668537051414dc451035d0556461815484df241441141dd85460b6a0cbc52f03b905360cb814c84530d8c114c229158503ce079826e83371b2c0cd41a38c86068a11ac99d046906964b081a482bf057c55e421984322ae214cc56115990a5e3f98abc852b1fbc55e42938f122aea148ca8515990a365418acc82df05bc55b416782ce2ada145c76d15710a263c68aba850f1dd455c42858ee62ae213fc76f157103ae4178ac280030004075427d8ac62b3213cc857158909d642d8ac4823704ac08d427385622af2137c2af157909b63618ab684d30a9c55e42678d7e2ada131c6c5156d098635e8ab684bf1b0455b42598b1a2ac212ac5891561094e30e8ab281ab035455a40d781ae2ad2127c623156509364198ac2843b20b4561418590562b0a071c0e3043903f60c280fc84970724125c7391571021655d8085810a092e043878c849309640d34247862e1282122c5a71565049e0cb8127824e2aea121c271048709f4121cabb048728945664241936209064d98ad0843b031c10e423f956e08fe2158166847b0c5c1e5423b8e3e128211bc9a3024905fe0bf823780ca06c211ac99f046b266c11ac125034d08ce03a823388da069a059c0b3048508c60fb84c0845f19bc117c667045f2ac4117c06f034d08b655b822d8d7e08b603e86bc8453233455941b7956a06de00581b78b9206da113c5a31561088e2d582238b3e2b42110c0c701ed087e4b1821f92de128210ec08501ed086e07180f680c7018c0b5421780ce085e036816a842b025c07342138b0e2ac2108c27f04231f0455c420f8b46083e2d3820f956e059a105c1c30417073c105cab904172794105c1310ee508260d68acc829b28bc55d40d38706034e1c28a6a819f03bc067c171019f104c25140a3942a028e051882e8067) (ReplayFast.packedGroup 6 0xa4c03cc079051101ce039807b80f605aa029c1ff00a72b34029c1a900a72aec029c05303b708440edc7ab04e5014e55d80538392014e566805383b6014e15280538512014e2108053824e014e10780538542014e02980c2853307040f94255934a09564c8825585320952154c22f03ed0a960e182a583920a9655d82a5944a0ada14cc19105332644068419183420642110cab904432aec110cab70443290c110c1010443092c110c2890443088414cc0dd026106162d4818483372b340cdcabb03370a4c0cdc16b033705640cdc9b7033509e601b8279894a09e620e82448443281414240d18486034613880d081b3036404e40d18442034604280d18306034606880f6818706e4061c0c302b509560988ab881ff1e6c07f424983920a22122c04b01dd06760ce8ac484430214110424193ca0a120eccacd03b30764105422583fe0896112824188ca06ba116c8f7045b2ad4116c3811589076656681d994420762113c06f049105de217817684271cd414441f9957207e655d81f9959a07e651281f993ca07e60f081f9851207e6071828483e326440f8c9a501ed06461088acc81631a740f8402d805a0642029c0b100a507c634c80f683b707240edc1c302d5076606d81e083472adc0d1c26d03472d1c133406d851601b60368284831b25ac160417d816203a2064ca15019303240becac302fb0b140becb6901d504d60b88135813a063a097c07704a5049e36e81278db203da07ec42f01fb0c7409740d981f205ea051c31d014502d64b580b58582087a024c07700930264024c22704a500ae0c68ac480271304009c9d3002700ac009c013009303f4024c0b500932ab4024c64100932ad4024c3830093190c024c1270093012406cc1f701b3026406cc09f01b32ac406cc66101b319f406cc0d9026b2b3409ac17d026b063c09acab9026b06a409acabb026b07fc09ac7ab026b092c09ac1df026b0a2409ac9e1057503660d680d98432036609c80d881fb130407ec64101fb190c07ec9d301fb004c07ecab501fb0e0c07ec1bb01fb2ac407ec04901fb0e0c07ec23301fb2b1407ec1a3027103660b08ac4810319a4040cab1010302640fc407f810201fe03f8288816b1e8c05a40bd8cc202f633e817c816b02d405ec2ad158902d64e980b58c8602d632080b5956a02d61c180b5837602d655880b5802602d609c80b5863a02d655a80b5870602d60dd80b5956202d605a80bd8a6a016a03ec08100fb01f41424083810604b2029c067026900ae260802b93a600ae009802b8c8600ae320802b956a00ae1c1802b837600ae558802b817a00ae02d802b8056014e05a805380a6036618b8ac4817b1e8c05ec535017b2ad405ec02b017b298405ec053017b08cc56240538c82014e3218053956a014e1c180538026014e4e980538376014e558805380b6014e55680538c7e014e31e8053824e014e09c80538432014e0188053817a014e566805383ee014e03b8053813e014e0738053872e014e0ad80538372014e4f280539572014e0ff80538352014e0e4805382d6014e144805380ba014e12080538b3a014e052805380a603660f98a02817b2ad405ec1d103ed02d655a80b5879602d61e780b5820a02d601280b5806202d607380b580ea02d61ac80b582722b12015c64300571904015cab500570e0c015c9d30057016c015c013005702d4015c1f700572b34015c09f00571444015c1a100570744015c2b50057039c015c3cf005700ac05ec497053102d60d981fe814b2ac4052c213014b2d3412c405993ca081a024c1f11569004e02c80138c82004e4e98013956a004e1c180138c86004e0ab801380260126259804983b60126561804983ee01260528049813201261928049862e01265588049958a01262d280498ffe01260878049849a012622f8049817a0122051c32501470c5c05140a583b2029604b81f68147043c56240138a6e004a024cab10093169405240138092004e18b8013864a004e00980a38982028e02c80a393a6028e05e80a38c86028e05180b5958602d655a80b5870602d60ab80b5958a02d60dd80b5956202d608780b58ffe02d62d280b5849a02d60fb80a580ee029615080a593a2029605280b4817b002c15240b5958a02d655880b58ffe02d609680b5810602d603480b5836a02d607480b5931e02d641e82788093004c024c6410093274c024cab500930e0c024c64300930f3c024c4a50093152c024cacd00932a7402440a3863a028e21784a08027190c009c64100272ad4009c3830027055c009c0590027049c009cab70027004c051c7db01471f94051c7cf01471c64051c6af01471ab4051ca15014702f4051c1bb014708cc051c1a7014706bc051cab101472b14051c00b01471974051c0b501472b0c051c7ff014703ac051c0c90147028c07b40b5863a02d60d180b5894202d600f80b5816a036620f80d99576036607e829280272adc009c64300272ad4009c3830027055c009c01301b32b0c06cc5ad01b325ac06cc0d9045b0c94116c317045b0614116cac5045b1ffc116c1bb1561036655b80d98026036656180d992d603662d680d9845a036613380d98c82036632180d9956a03661c180d9804a036600580d982ae036656180d992d603662d680d980b203660dd80d980ea036655880d9958a03663ff80d98cea))) (q (ReplayFast.packedGroup 6 0x5f655d817d944a0a220bdc9d102f72b340bdcab902f707bc0bdc9e502f707cc099c13302b505b60de8ab4805f096c017c25102d900b6017802c807b09440d4403b807a00ee01d8122829f2adc0a7c045047d05160618145843606e20a1c37d0287034c0a1c1ad028705340a141418472035202fcac500bf171c02fc6ff00bf017c0f5413586aa04d61c983cc8267288c0e04129894604a6250812988b205c2092cab5024b23ac092c3850339012e562804b8bfa012e2fc804b8382012e568804b91d6012e2e2804b907e07aa00ac0150095043e22e8246821b1c64086c42b156d0406566810193c604064808101944a056a07cc1b101f3069c07cc04701f30064077406780ce037605780e881b709e425040d1816603460e180d18366034655c80d193ca03460e0820681772b0c05dc7ff0309010e55b804380860a7205ccacd01732794148404b8096053a05aca2d14d502ce0e780b384962aea041c0770107020c0d240a582de0296576810c805700ac562407181662aea015c071005501ae04c81f6803b0074035c25b04690196189806587020f2a00ec01d00cb2acc032c25b00cb26ac032c9a700cb2b14032c06500d709a4035c2b300d701ac052c42b014b0c5c250406b934e01ae562806b935601ae5ad806b956e01ae38c806b84aa01ae18b806b830601ae250806b958601ae0f6819480cb2acc032c01d00cb26ac032c9a700cb2b14032c06500d72694035cb5b00d7096c035c38100d70c5c035c4a100d71294035c1ed00d72854035ca4300d72744035c06b014b05dc052c421014b09a4052cac3014b029405acab9016b27ac05ac135016b03e40f840a5856602960c880a582ba029613880a5959a029655d80a58336029615e80a593c6029606c80a582b202960dc80a580f205f2035ca1500d72adc035c06b014b09a4052c719014b0f3c052c2b3014b2adc052c991014b2d6c052c255014b156c052c26d014b2b34052c9e1025101ae55b806b96b601ae134806b8c8201ae38c806b8ff201ae0c882b280cb230c032c8cf0421007612d801d803a0aca029c38302a900de01b8053848a129200ecab3003b119400ec227003b2ac400ec053003b060c00ecac3003b169400ec25b003b037400ec191003b0074032c06500d706bc035c42b00d70514035c1a700d71284035c00b00d701d4035c32500d72b14035c98f00d71ffc035c10f00d72824035c0b500d706d4035c16f00d70a8c035c07d00d704cc035c4b500d706940fb406584b60196107806588ca019655b8065816a019600e8065957201965598065844e0196558806580a6019612d806584d2019606e80658322019609280658fce01960ed80658092019613b806583b2040200ec465003b014c00ec183003b037400ec227003b2ac400ecab3003b096c00ec27b003b029400ec42b003b069c00ec4a1003b12a400ec075003b01ac00ec065003b007405cc32501732b1405cc1410173043c05cc0b502dd029602980a588ca029612d80a584d2029655980a5844e029655880a58306029656180a58b4a029606e80a5956e029605a80a5814a02e611b81a6814b2adc052c243014b09c4052cabb014b1e5c052c4b9014b096c052c15d014b0644052cab3014b02e4052c049014b1f9c052c0bb014b099c052c1f5014b0344052c1c9014902e655b80b984e202e655d80b98f2e02e60c880b9855202e612f80b981a202e606d80b983262812029c05301732ae405cc0dd0173064405cc4650173096c05cc269017305ec05cc28101730a0c05cc27701732aec05cc797017306bc05cc1a7017301d405cc06b0173019405ccac50173263c05cc0b903f307b40fcc0b503f312840fcc4a903f3059c0fcc16f03f30074093c00d159d02e655d80b98172049e50a812793d6049e5218127824e07e610980f682f72ae40bdc0b902f706440bdc46502f72b340bdc10702f707b40bdca4302f729640bdc9d502f7274c0bdc4a902f7063c0bdc22502f705ec0fccabb03f31cd40fc405381ba014e55980538172014e0c8805388ca014e11380539562014e12d805382ba014e13d805384e2014e121805384d2014e56680539576014e3cb805380a608863f38221847a08860d78221834e0886035822180ca088611782219576088650a822193a608864f0822193aa088611081fe847b2aec11ecab7047b168c11ec0b5047b285411ec261047b278411ec9d5047b06bc11ec1f50443049c124405384b6014e134805384e2014e55d80538f2e014e121805382ba014e06e80539566014e05c805388ca014e11380539562014e1108053835e014a117c1ed045f02d4117c4a1045f12a4117c16f045f00740a0405384b6014e4e9805382e6014e4ea805393a2014a110c25b04432adc110c04902e5037623280dc84230e0411e4125956e04960d18125826204960d38125931e04920fac22f03fd060e2148157863a128206ec22901bb2acc06ec25b01bb055c06ec8c301bb232406ec38101bb2b0c06ecac501bb0c7406ec0dd0307268c0c1c4a103070f340c1c41f0307156c0c1cacd030703640c1c1f503072ae40c141f583ea290a0c1c1831405083e232820f846e069a0edcab303b72adc0edc04903b7096c0edc26903b72aec0edc79703b7088405c40dd894a037659384a8814b0374144408b8116029203dc15900f3) (q (ReplayFast.packedGroup 6 0xbe07f802f8e3200be464802f805e0186054806180c2018e07480638572018e4f180638136018e03380638f46018e5538063956a018e512806381a6018e55b8063879e018e10c8063864a018e18b8063958a018e0318079808a059a031c8c900c70934031c7ff00c7038c55840618e3201863d5806180f2018610b806182b2018615e8061829e01860f9806180c2018a017c7a3005f2a9c017ca25005f034c017c0ff005f1c64017c7ab005f2324017c02f01430584050c3cf01430864050cac501430c94050c0650143028405ac079016b056405ac94d016b0af405ac9e1016b053c05aca8f016b031410e40a1805e02863d180a1954e028651280a181a602861e780a1864a028610c80a18e32028646480a181d2028605080b58d9e02d60ac80b582f202d64a680b5857a02d60a7821c81431e8c050c7ab014100be3d1802f954e00be512802f81a600be3d5802f919200be01780b580f202d60ac80b58066030a017c7a3005f2a9c017ca25005f1eac017c02f016b034c05ac8c9016b00cc05ac159014305f4050c0b3032100ce2ab80338aba00ce38f8033857a00ce4f08033821a00ce01980a187661432033c1ed00cf043450a403380660f2a02dc31700b70844019c4a3006707b4019c501142900be061802f820200be0ac80dc8057190c015c00300571be400ec7ab003b2ad400ecaa7003b1e8c00ec111003b0074015c7a300572a9c015cab50057274c015c02f00571eac015c11100572744015c9d500572894015c8c9005703fc015c06b00572ac4015c5a5005707dc015c191005701dc015c0b3005707cc015c0f300570284015c22b0057019c0b54003956a000e13280038066000e46780039586000e1b0800386a6000e1ac8003800600ae566802b93a600ae4e7802b93aa00ae3d1802b8056016e55d805b8f56016e02d80b582b202d60be80b5816607fa02dcacd00b72a9c02dc9e100b7285402dc0bf030100ae4e9802b93a200ae4ea802b959a00ae55a802b8c8600ae039802b83ae00ae002802b81a207fa008c03d1571000e56180038c82000e0198003964a000e55a80038c86000e0018011934a00464ce8011935600464c88011934e00465628011870200460b0801183a6004601580119562004602d801182ee004655a8011812e004655b80118b460046334801184c60046252801180ea00460818011826200462a880118ab6004600880d680b71c6402dc177156d000e56180038c82000e019800386a6000e592800386c2000e4678003956a000e3218003954e000e3d18003830a000e02d800381a6000e0f48003945a000e515800393aa000e4e88003939e000e4e98003800602d607480b5812e02d60af80b58f9e02d605a80c1957203060e080c193da030650a80c1840e030614580c18e6a030606080f682bf025c0afc0b502bf2ae40afc15f032b096c0fb405b8c82016e321805b8066016e561805b964a016e55a805b93aa016e4e9805b84ca016e02d81d2830b2ad40c2cabb030b0614039c1e900e72754039c9d300e7025c039c25100e5061656181859576061600f81d281c72ad4071c265037500ce56180338c8200ce55a80338c8600ce01980e393aa038e4e980e3863a038e1e680e383a2038e13281f681ab0e3406ac39301ab039c06ac1d101ab274c06ac9d501ab02d406ac07b01ab2ae406acabb01ab057c06ac25b02e501ee128807a816b071c0fd40878e32021e2518087885e2ada03dc1d100f706b4039c1cd03f901b655c806d8f4e01b60e0828680cb23ac05a40438c1e010e30a825880672b0c019c31d006700cc021c643008719041e6403380ca00ce5628033958600ce5668033956a00ce3218033954e00ce3d1803393aa00ce4e980338066010e0178043808601b60d981fe80871e8c021caa700872ad4021cacd008700bc021c9d10087010c036ca2300db2894036cabb00db0344036c9d300db27540ff40438f46010e5538043956a010e5668043805e010e4e98043939e010e4e8804393aa010e4d3804381a6010e535804391d6010e021806d82b601b6061806d93c601b64f2806d81d201b655c806d835201b603d8aba80872ad4021c2b90087060c021c09f00870354021c1fd008702cc021c0d1008705ac021c62d157500ce4e98033939e00ce4e8803393aa00ce5668033934e00ce55a8033954e00ce3d180338f9e00ce01980439572010e4f28043808601b6535806d82b601b60c7806d91d601b615c806d830601b60e0806d80da01ce04f807380b201ce0718073816601ce03c807384a207f2021cacd00872ae4021c9e50087274c021c9cf00872744021c9d500872a9c021ca210087288c021ca2500870704021cabb00870164021c28b00870944021c0d10087021c021c1fd008703dc021c09f0087031c0c240338e3200ce4e9803393aa00ce5668033956a00ce55380338f4600ce0c98033956e00ce217803393a600ce4e8803393aa00ce5668033934e00ce0b38033808600ce0c88033808a00ce5588033838600ce2e48033957600ce5128033820200ce07f803391d600ce019807381d201ce039825883271b7c0c9c191032702cc0c9c1c302f906460ff8191960607ea032cac300cb1904032cab500cb190c03240dd81ba0a4a0c2c29103070e5c0c1405980b22ae20c1c39103070ae40c1c00301cd) (ReplayFast.packedGroup 6 0xbe126802f80d20802013cacd004f274c013c9d5004f0684013cab5004f2a9c013c7a3004f0994013c02f004f034c013c14d004f00f4013c3cd004f009c021c1e90087025c0fb403d93a600f64ea803d83a207da017cab5005f0994017c3cf005f07440fb402381d6008e5b4821c803f2ad400fc381003f099400fcab5003f01d4153401d956a0076132801d93a600764ea801d803a007e55a801f83fa007e04c801f9562007e2d2801f805e007e00f8ac4803b2b3400ec1a1003b02cc00ec03d003b2aec00ec1cd003b070c00ec1cb003b2ae400ec7af003b008c00ec01d1589008e55c802393a2008e0e0802393a6008e4ea8023956a008e4e780238046010e56680439192010e55380438f46010e021805b845a016e1c0805b81a6016e1be805b80e6016e0a1805b80be016e0a6805b80f6016e013805b84fe016e08f805b84fa016e1e6805b899a016e0b8805b864a016e18e805b8926016e24a805b942a016e003805b929a016e400805b84ea016e0c3805b81ee016e058805b8d2e016e0b4805b95a2016e022805b81260932021cab500870944021c0e300872ac4021c5a5008700bc0b9403d93a600f64ea803d8f4e00f655c803d838e00f6566803d834200f655a803d954e00f63d1803d803e00f6562803d807a010e566804381a6010e1be804383d2010e0a6804381aa010e271811e807b2ad401ec265007b038c01ec1f700672ac4019c5a5005d007e55a801f8702007e03a801f862e007e13280248023003c008c0030023190c008c64100232a9c008c7a30023004400fc043003f2ad400fcac5003f0e0400fcacd003f058400fcab5003f074400fcac5003f0e0400fc075003f09940c44011956a00460558011945a004605b8011957600461288011948600464ea801193a6004600e80118022007e0358ab0803b2ad400ecabb003b094400ecacd003b0e0400ec075003b062400ec1d102c1004656280118b9207aa007c003001f2324007cab5001f190c007c641001f0074007cabb001f2754007c9d1001f273c007c9d3001f007c007c033001f0014007c03d001f288c007c00f00231ecc008400f84a2003e007805b956e016e1058080801f0944007c8c9001f2a9c007c1a9001f2ae4007c9e5001f01f4007c1b5001f03dc007c107001f0644007c1f7001f003c02dc0b300b7027c02dc12100b706ac02dc0e700b7031c02dc1e100b7133402dc42b0a1900f655a803d93a600f6128803d93aa00f6553803d8f4600f64c8803d944200f6069803d94d600f6475803d815200f6562803d82da00f6558803d835200f655c803d8f6600f64f2803d837e00f605e803d936a016a019cab500670944019c8c900670344019c03d00672ae4019c1fd00671ecc019c9e500670704019c13d00670264019c10903e5007e00e801f9576007e55a801f93a6007e128801f93a2007e4ea801f8006007e553801f8f46007e00f8033932200ce510803394d600ce019806181a207fa019c7a300672a9c019cab500672884019c9910067034c019c9d300670944019c9d50067190c019c8eb00672b14019c16d00672ac4019c5a5006700cc030c1b3032100ce4758033958a00ce0548033956a00ce12880338c8600ce092803393a600ce32180338f4600ce5538033956a00ce3208033944200ce4c8803381a600ce128803393aa00ce03b8033813e00ce0c88033835200ce059803382f600ce03d8160803f2a9c00fc7a3003f00cc00fca23003f007c030cac50087269c021c8eb14d5007e019801f8006007e00e801f9576007e320801f8c86007e31e801f8c7e007e00f8043954e010e55a80439192010e4ea8043939e010e4e980439446010e1c0804384a2010e0b680439562010e2e180438016010e0c4804383fe010e04f80438702010e0d980438166010e0e180439572010e4f2804383c6010e0d580438086018607b80618d2a0186568806191fa01860ad806180f60582021c69b0087031c021cad1008723f40df401f8c86007e320801f956a007e1c0801f803e010e128804382da010e00280439192010e553804380c2010e0d980438166010e0e1804380b2010e55c80438086018e4f280638356018e0448063836a018e083806382420842030c64300c31904030cab500c30e04030c9d300c30014030c9d500c307f4030c09f00c3039c030c317020900ce00e8033957600ce55a803393a600ce128803393a200ce4ea803381a207fa017c099005f2ac4017c5c902c900ae1208ab8803b289400ec003003b190400ecab5003b190c00ec63d003b18fc00ecaa7003b1e8c00ec9d5003b274400ec9cf003b274c00ec01d005700ac017c0d3005f00bc019c06100670264019cab100671694019cab500671e8c019caa700672894019c0d300670184019c09900672ac4019c09f006701dc019c0ff00671eac019c8c9006707cc019c06500672ae4019c1930067018c019c6e100671b3c019c15900670794019c29f00672784019c7ff0067029c019cac5006700cc0b04063956a018e12880638f46018e512806380c607fa032cab500cb0944032ca2500cb034c032c9e500cb0704032c00500cb019403cc0a900f3075c03ccac500f3056c03cc39302c1018e3d580638166018e0688063815e1e42030cab500c30944030c14103f900be3d1802f954e00be55a802f944a)))) (q (q (ReplayFast.packedGroup 6 0x26c403fc0dd00ff088c03f403b944600ee512803a806f275401bc14b006f00dc044c1f70113032c0d34037956600de4ea803780d600de558803783ee00de00f8037958a00de0a58037933600de4c78037811200de55b803783fe00de00f8037958a00de04380378b4600de4cd8037829600de5538037835e00de10f8037894200de0d38037803200de06d8037801600de0668037806e02460aa8091883e024605d809181920246425809180be0392044c06b01132ac4044c1af011307fc044c1a701130064044c00b01130334044c155011300f4044c4a10113108401b403d863a00f601e80a2803f004400f4087864a021e18e8087831a021e05d808791922b0a028c1b30415010e078804380d2010e0708043852a010e55d80438366010e0e68208808306cc015401b82de006e0b3801b8036049a01ecac3007b06d401ec7ff007b169402f403b81a22aea008c01100772aac0a3402f88a6010a008cab3002300bc008cab70023230c008c03b00230124008c9d50023004401ec26b03ed00ee559803b8c8200ee034803b802200ee135826880670644019c1cb006703bc019c2bf006700ec0b1402f93aa00be008802f84d600be04481f6803b02a401c401181ee00464ea80118022007607f801d95660076320801d9186007612d801d83ee007603b801d81ea0076085801d84a60076561801d808a0076217816680232754008c0c7002303fc008c797002303dc008cab300231904008c02f0023230c008c03d0023040c008c0bd00232ae4008c19f00230104008c0c3002303fc008c0f700232754008cab300231904008c8c30023067c008c04100231c7c008c0c700231e5c008c19100230714008c011003b2b0c00ec42f003b021c00ec45b02ad004656680119566004646180118c82004600e8011958a0046478801181aa00460628011829a00461cf8011802200ce0198051841a0146033816e803b1c7c00ecacd003b014400ec421003b104c00ec01d01dd014618b812880832acc020c2650083037c020c091008307fc020c077008303d4020c10b0083094c020cac3008302dc020c05b00830afc020c20d00830104028c051024503b613280ed81da037a081c641052d03fe55e80ff81e203fe55e80ff84b609a207bc0f701ff2af407fc0f101ff2af407fc25b04d1031e08180c781fe031e55d80c784a2022655980899186022603b8089818e0226085808984a6022607a8089958602260228089885e059a043cacd010f05c4043c0870113128c044c4a901132b14044c14b01130224084c14d02130eec13e41039576040e128817281ff051c07bc0f701ff190455940f781ee03fe4618ab281ef2adc07bc0f501ef09940b940f580922aca05cc06b156100d638f803480030a3c000407380e62af203acacd00eb279403ac07501710166059805983660162045c1a91575020655b80818322020602d80818166020203fc07f011503b606581a681d71adc12940799192042a038cabb00e3095c038c19f00e3039c038c07900e102161448085810a0512061cabd01871e8c06140e5931e03964d180f681c712f40fb40e1957a038603480e1822603865b1829481bf09940fb40dd840a016a054c1490151035e05980d7836605f206ac9a70111031e03480c78c8209a2061c0c3157901be03781a6818b2304062c86f122d030e38c80c3957a030e55380c38006047201ac723006b019401ac03502cd007618b801c81830304061c1e903a503061c981d4817f06b410c40bd957a02f63cb8198816f1adc05bc04502cd02d607880b5957a02d63d180b58e3203d2058c0e5016303840ef40af813e085201cc44d0073115c0774035807200d60d38035806a062a056c013156502ae11480ab87aa02ae18e80ab958602ae4648ab28153104c0b740a78536029e22f82a2814b0c7403140a1956e028609d805a81370acc14b409391922aca044caab011323c4535402380462b0a000c0ad000303b400040878252021e0b88087965e12a2041cacd0107056c041cb710519020609d8081827e0a1203ecabb00fb289403ec7ab02d501a60348ab280f7060c0dc40798a2201e628d82aa80eb037c0ad402b82a200ae0a4802a80e7097413440698c8601a609b8abc80cb1c8c0ba40638e3e021a030c26b0465017e04c808280b7029455b40438a2e150201ecabd007b190401ecabd007b1e9c14b4033825600ce0a6803394f20042017cabd005f190408e4011959a00460d0811e801f2af4007c7b3052d000e32080038006003e321800f934e003e00f8ac48007000c007c00f002300bc008cab500232b14008c011006709940b9402f8c8200be321801e803b11c400ec44f0949004604c8032801f1bc4007c00f00230074008c011005f000c017c643005f2ad4017c7a3005f2a9c017c111005f096c017cacd005f2324017c9d3005f2754017c9d1005f01ac017c1f7005f0574017cab1005f01dc017cab9005f169414c4027826a009e0f480278796009e1e78027871a048200ec641003b003c00ec63f003b18f400ec643003b000c00ec011003b1f3c00ec01d004f009c017c317005f0c740174001873a0002017cab5005f2324017c9d1005f0c94017cac5005f00bc01ec9d3007b275401ec26503ed00be03b802f813200be558802f8b4a00be5a5802f8ffe00be0f9802f825a) (q (ReplayFast.packedGroup 6 0x560308015958a00565618015802a0062001caa70007027c001c1d100072b34001c9e5000500661c1801984d6006622f801980de00665588019814600662d2801983da0066053801981c6006625e8019803204ba00ac001002b09ac00ac139002900660098540802b130405c400184ca0002001c1830005002e553800b8f66002e4f2813280072894001c7ab02b500060a380018002000e559800393aa000e0088003954e000e3d180038006002e005801581e200565848015816a005614b8015956e00560fb801580f200565618015885e00560a98015808a00560978015815600560e88015959a00560d981fe80170004005cab30017000c005c9d5000f1e8c003caa7000f0044003c1f7000f07fc003c097000f01e4003cac3000f0c74003c0c1000f2b34003c1b3000f026c003c7f9000f1c64003c063000f2adc003c0dd000f10bc003cab9000f08ec003c9e5000f116c003c03f010100060a38001800e000604f800180220006000800b9612002e034800b9566002e553800b93aa002e0ff800b8016005655b80158092005645e8015815600560e88015959a00560d98015807600560c1801582b6280a005c9d5001707fc005c0010017001c005c0cb001706c4005c019001701a4005cab3001701e4005cac300170c74005c077001703c4005caa7001703b4005c42f00171144005c45b001703e4005c9d10017002c00ac0cf002b128c00acacd002b027400ac015003706cc00dc03b0037077c00dc05b00370a5400dca0301d5002e0ff800b8166002e034800b80f2002e561800b81e2002e035800b9562002e005801b8366006e015801b80ca0a5200bc0cb002f01dc00bc0f1002f01a400bc353002f08a400bc0af002f093c00bc253002f001400bc5a7002f070400bc035002f2ae400bc0e10115003602183d48017032c005c07700170044005cb09001703c4005c06900172b34005c1d100170f54005c353001708a4005c0af001703d4005c2530017169c005c03500170384005c29500172aec005c19f00171484019400793aa07da000c9d5000301ac000cab100032acc000c07d0003007c000cac500032744000c0970003027c000c077000300dc000caa700030044000c1ff00030004003c00700172adc005c5a30017273c005c00d001706cc005c03b0017005c005c00b00372b0c00dc01b00431e5c010cabb004306a4010c0d100430144010cab900430014010c0750043079c073401b8076006e0d9801b954e006e008801b94d6006e069801b91d6006e10c801b82aa006e068801b83e6006e55d801b842e006e08080e8802f025c00bcaa7002f004400bc1d1002f030400bc027002f0f3c00bc3cd002f2b0c00bc0d3002f08a400bc96b002f1e5c00bc107002f2aec00bc1a91571003655b800d8b460036562800d93a2003604b800d80ee0036553800d80220036566800d83a20036060800d804e00361e7800d879a0036561800d83d20036114800d8052003603c800d92d6003607d800d83e6003631f800d8176003650a800d80460036064800d90d2003602b800d82320036137800d93fa003608d800d8ed20036025800d8e2a068a003c9d5000f2acc003c07d000f01dc003c09f000f025c003c06b000f2ac4003c01f000f0004003c1ff000f2b14003c9d1000f00dc003caa7000f0044003c007001b2b34006c1b3001b00ec006c9cf001b003400bc00b002f2b0c00bc42f002f128c00bc4a1002f116c00bc0d9002f06e400bc183002f079c00bc1e90431002e559800b93aa002e0ff800b958a002e4e8800b959a002e01d800b8366002e059800b80ee002e553800b9192002e03c800b8b4a002e3ff800b83e6002e31f800b8016005e3cb80179576005e0d480179572005e4f28017831e005e0ad80178356005e0478017812a012a005caa700172b34005c9cf001700ec005c1b30017027c005c011001729ac005c0d3001723ac005c3cf00170094005c0d10017060c005c00b002f035c00bc05f02890036559800d93aa00360ff800d80d60036558800d93a20036566800d807600360d9800d954e0036008800d82720036036800d957600363cb800d80ba0036069800d9382003603d8218800f025c003c011000f0744003c0c1000f0f3c003c139000f0334003c1b1000f069c003c019000f011c003c45b019d00060ff800181660006562800180d600065588001864600061888001863a000604380019586000609c8001956e000646480018b4a00063ff8001814600060f9800183da00060b7800182ce000614d8001802e00060068001809a000602a8001809e00060ee8001832e000608b8001800e000607780018276000608a80018002006e0208acc800f116c0034001956e000614d800182de00060d4800182fe000655c80018c060006000801b80360086010807f88b612a203ec9d503ed01b60ff806d959a01b60d9806d835201b6068806d957201b6002806d93ca01b6073806d83ce020a02ecab300bb275402ec1ff00bb01ac02ecab100bb274402ecacd00bb00ec02ecaa700bb273c02ec1b300bb04e402ec0b300bb07dc02ec09f00bb01dc02ec01100bb1fe402eca6b00bb034c02ec63d00bb23ac02ec21900bb03cc02ec0d100bb060c02ecabb00bb021402ec0d700bb01f402ec1b900bb01b402ec08d00bb051402ec05d00ff) (ReplayFast.packedGroup 5 0x160038005800a00264ea80098002002613581f6800f2754003c001000f0e0c003c26b000f117c2a04005815a03d2001c0010007000c002cabd000b03c40394003800a000e001800780d2001e000800784d6001e4ea80079566001e0fb800780ee001e085800784a6001e5618007808a001e217816680072a9c001c003000f002c003c71f000f2754003c001000f2acc003c00d000f0054003cacd000f001c004cab900132794004c7b30013019c004c10f00132b14004c9a700132744004c0090027006c009c15b002700ec0c84009802200260008009870600261358009800600265628009836e002604c8009956200261e78009843200261928009807a002656180098162080a003c003000f1c7c003c00d000f0004003c26b000f2754003cab3000f0e0c003c1ff000f001c004c1c50013004c004c5410013115c004c0390013104c004400b801a002e4ea800b8002002e135800b9566002e00b800b8036002e00a800b959a002e001800b83fe002e0d9800b8706002e3d1800b8ff2002e009800b8a82002e00c800b9572002e02c800b8016274200dc39100370e5c057401983fe00660e2801c802f004400bc001002f0e0c00bc26b002f086400bcac3002f01e400bc013002f117c2a04015812e005604f8015802200560008015870600561358015817e0056561801580f20056009801588be1502006c001001b09ac006c9d503ed002604c8009956200265598009800600260008009870600261358009821e00260b78009958a002609d8009836e0026004800d889a003601e84a08007000c006c001001b09ac006cabd001b03c4134400380060036000800d87060036135800d956600360068015802a005e07a80178026005e22f8540802b000400ac26b03ed003600084c0800b0004002c383000b09ac002cab3000b1304002c231000b0124002c013000b117c2a040038022000e001800580d2001655b80058032001655980058002001607e8005802a0016553800587060016135800593aa0016035800583fe00160fb80059562001603b8005813e0016065800584a60016022800593a2001601a8005802e0032001c01100070004001c38300070054001c10500070f3c001c01900072acc001c26b00072754001c1ff000707dc001c1d1000702bc001cacd00070014001c02f000700c4001c541000711a4001c9d100070344001cabb0007000c00dc0a1157100665598019800200662608019958600661c1801984d60066118801980f20066009801988be150200ac01500332acc00cc0010033063400cc4c1003309ac00cc06b0033028c5584015863a005655980158002))) (q (ReplayFast.packedGroup 3 0x4e06581a6801b0004006c003001b014c559400b8002002e29a8009800200261c1800984d600264ea800988be1502003c003000f0004003c383000f2af4003c0f1000f05545594005800600160088005800200161c18005800a001e034800781e2001e55e8007800e002604f8009812e0026055800983a200265668009953a002614a800981c200260218009833e00263d98009805a01c2003c001000f09ac003c1f7000f0004003c535000f0004003c383000f09ac003c9d5000f117c2a0400580060016000800580a62aca001c003000b2af4002c0f1000b0004002c26b04d1000e0018005956e0016000800584d6) (q (ReplayFast.packedGroup 2 0x1e0558007800e0026004800b8016003638f800d8e3200365ac800d956e0036006800f80d2003e078800f8126003e561800f814a003e157800f807e003e2a5800f88ae003e566800f953a003e007801395720282006c003001b0004006c0531565002e005800d80020036135800d88be0036006801383ee) (ReplayFast.packedGroup 0 0x156a00064e98001800600060088001800200161c18005800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2220000000000000010000001000000100020002000000000121201001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220000000000000010000001000000100020002000000000121201001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2220000000000000010000001000000100020002000000000121201001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 36, 45, 48, 53, 56, 97, 113, 128, 156, 184, 245, 249, 253] 0x2220000000000000010000001000000100020002000000000121201001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
