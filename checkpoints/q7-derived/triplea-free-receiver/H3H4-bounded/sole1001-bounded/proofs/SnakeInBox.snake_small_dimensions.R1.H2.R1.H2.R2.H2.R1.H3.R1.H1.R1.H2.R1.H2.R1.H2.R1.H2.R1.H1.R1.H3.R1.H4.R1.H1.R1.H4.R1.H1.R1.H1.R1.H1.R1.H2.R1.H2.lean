import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x14267d284)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee1642b853) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3c871) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1822fc50841)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc571238))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde1a433863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1a23346288d)) (.fork (leaf 0x1f22043c875) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1ca2d452885) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1546a1540)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2364688a1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19e32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x120890))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1c230450899) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xde1b435863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469853)) (.fork (leaf 0x1fa2043e86d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc788e1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 46 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14be9028a)) (leaf 0x16e2d459893)) (.fork (leaf 0x108159) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x12621441803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc34851) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1776e72a2)) (leaf 0x1f22e454899)) (.fork (leaf 0xd219c24829) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a464869)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15229c52829) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x15eeb6294)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c619c32863) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1922a444809) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc33837) (leaf 0x122894))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15229451885) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1b22e44c895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x42004)) (.fork (leaf 0x15a2ac4682d) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x144858)) (leaf 0x1822c454891)) (.fork (leaf 0xf21642b849) (leaf 0x5209404805))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f236464859)) (.fork (leaf 0x2022043c841) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x16fed85ae)) (leaf 0x1822e45a899)) (.fork (leaf 0xee19c31827) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2a453887) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x157ea854e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2d84f) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce39471863)) (.fork (leaf 0x15224444885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2344648c7)) (.fork (leaf 0x105175) (leaf 0x121892))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x2b3)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16e25c49887) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe2043f87b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1762b45582b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x150e9a28c)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3846f89f)) (.fork (leaf 0x18a25444885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1101f7)) (.fork (leaf 0x1c23045089f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x154878)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21c434829) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a452829) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219431845) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x105133) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15a2744888d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43b875) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2a452885) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1141bf)) (.fork (leaf 0x1da1c43684d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc3)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x144e82286)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee15c29847) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23846c899)) (.fork (leaf 0x1021f43c871) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1822e450841)) (.fork (leaf 0xe21bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x16ced229c)) (leaf 0x1722dc54899)) (.fork (leaf 0xee1bc33863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748e5)) (.fork (leaf 0x340580a012223044010) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021e434859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51887) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x156ea6290)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x12e23c43883) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1d432835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23645c879)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x115195) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47c8e1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 47 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1468dc)) (leaf 0x1762d459833)) (.fork (leaf 0xf61742d853) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12a22442883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1aa32462885)) (.fork (leaf 0x1e22043886d) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x153876)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21a432849) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2744a893) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15229c44829) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x161ebc296)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1c619c31823) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a23445885) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1c43684d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1b22844c819) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x14968b288)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a819) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f636c698cb)) (.fork (leaf 0x14621c42883) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1de1fc3786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe21a433849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a626c49883) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51827) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x14a864)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1be1fc2f81f) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x15222442809) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1e43b867) (leaf 0xce595242))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc51883) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x2bb)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x102151) (leaf 0x2023e478881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x15369f28e)) (leaf 0x1171b3)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x116a2b)) (.fork (leaf 0x3105209411822042804) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1aa31442845)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1558fa)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21c434829) (leaf 0x119802))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2744a885) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1d22c454829) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x14d8ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea19431845) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2344280d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc34859) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161fb)) (.fork (leaf 0x16a2b452885) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xda1942682d) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10d1ef)) (.fork (leaf 0x1762744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23846c8d5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea15429815) (leaf 0x73)) (.fork (leaf 0x17e2c45788f) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x143856)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee17c2b853) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc38841) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1822e4588a1)) (.fork (leaf 0x1de1c43786b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1e23bc68871)) (.fork (leaf 0x17626c4981b) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c31847) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0x1f21e43a869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1488e0)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a81d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x400708de1b034050060)) (.fork (leaf 0x12e23c44887) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae32463887)) (.fork (leaf 0xf21d42a835) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1c230450821) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3b47586d)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d43685d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14ce9228a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10ea1b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21b434851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe21a432849) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x16a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e2384688cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c4548a7) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x14b8e6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1c619431823) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1dc33857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x54028)) (.fork (leaf 0x1da2c4568a5) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x148689288)) (leaf 0x1e22c454891)) (.fork (leaf 0xf21642b819) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x106181) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1de1c43784f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a468871)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d95b0)) (leaf 0x1722d454899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e2a453827) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x15aeae55a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1be1fc2f857) (leaf 0xa213424845))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c51863)) (.fork (leaf 0x19226444885) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a232462889)) (.fork (leaf 0x10a175) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102145) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c62cc558a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2b7)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe2043f877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762ac5188b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 43 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 54 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 48 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1478de)) (leaf 0x16e2cc51893)) (.fork (leaf 0xb614c2581b) (leaf 0x420740c815))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x14a25446885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a31442845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc6585308))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x181efc2a8)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21a424829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2644a885) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43d875) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1d22c454889) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x165ec4298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b432863) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a27446885) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43b875) (leaf 0x123816))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10f1fb)) (.fork (leaf 0x16a2a452825) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xfa1b43284d) (leaf 0x11c888))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d893) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1f23646b859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba15429815) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x145e84286)) (leaf 0x1822c456891)) (.fork (leaf 0xee15c29817) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f438841) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1822c450841)) (.fork (leaf 0x1de1c437867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1422744d895) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14f8ee)) (leaf 0x1f22e45b899)) (.fork (leaf 0xde19c31827) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c4a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1f22043c859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1576a754c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10915d) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15222443885) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xea1942a835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c629451883) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x158900)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3182b) (leaf 0x11a884))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10d1d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f47c881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 47 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x14fe9828c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xbe16c2984b) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x12a23444885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x19231442845)) (.fork (leaf 0x1e220438869) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219424829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13a2644a885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d85d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622a452889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x14c868)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda1a432863) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744688b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b63346588b)) (.fork (leaf 0xee19c2b837) (leaf 0xd259d244))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1da1f43886d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x60040)) (.fork (leaf 0x1da2c45682d) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14585a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b216424819) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x14622c42883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x151872)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xf21a433849) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1622a4538a5) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x15deb4294)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x10aa13) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a448889) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfe1e43b837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2bf)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfa1b43582d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c895) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x10c151) (leaf 0x2023c4708c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x153ea053e)) (leaf 0x16a2cc52895)) (.fork (leaf 0xba16c2681d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3105209411021441004) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1111c5)) (.fork (leaf 0xfa1e43a865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434829) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e238468851)) (.fork (leaf 0x1fa2043e875) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d22a444829) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xca18c22825) (leaf 0x19231444885))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1da3346588d)) (.fork (leaf 0x1f21e43b859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2b452825) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1822fc588a1)) (.fork (leaf 0x1da1f43682d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x13a26c4581b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3e871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x7f07e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 46 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x142e7e284)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c29817) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021fc3c841) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xee1a433863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e23c4580f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d434859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d452825) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0xba1542681d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc958b240))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1c230450891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x188f0a612)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf61b435863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fa2043e85d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc788c1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x14c69128a)) (leaf 0x16e2d459833)) (.fork (leaf 0x10c159) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x14621441803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0x1021c436869) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21c434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a454869)) (.fork (leaf 0x13225449885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1622a453889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x14b866)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1c61ac32863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13623c4688b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0599244))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1722644a819) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x4e01c)) (.fork (leaf 0x1da2b45582d) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1448d8)) (leaf 0x1e2304588a9)) (.fork (leaf 0xb215c24819) (leaf 0x9211404805))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1422744a81d) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1706d929e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xce18c23827) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15a6ad558)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x15226444885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d2344648c5)) (.fork (leaf 0x108175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b5)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd618c2582b) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e25c49817) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214424811) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc558a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 48 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14785e)) (leaf 0x1762dc59833)) (.fork (leaf 0xf616c2984b) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12a22442805) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca33462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x112a23)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1816fb2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e438869) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a885) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22a452829) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x108133) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1d63346584b)) (.fork (leaf 0xf21dc3a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x11c808))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4988b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x64048)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x145683286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xae14c23817) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1f23846c859)) (.fork (leaf 0x1021f43c841) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x2023045c841)) (.fork (leaf 0xe21bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14f86e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xde19c31847) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625c4a893) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1f22043c869) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15229c51827) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1576a7290)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1da2b43682d))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14e23c43883) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c43847)) (.fork (leaf 0xfa1d42a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x158880)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3a43c86d0d61a834c61092)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 47 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 105 [106, 107, 109, 97, 121, 73] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14f69728c)) (leaf 0x16a2cc51893)) (.fork (leaf 0xba16c2981b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18a25442883) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c434851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf21a432829) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a25449885) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1a233464891)) (.fork (leaf 0x1021f43d875) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1d22a453829) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1626bd296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c61ac31823) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744688b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2a452885) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfa1c43682d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b226444819) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x128820))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1622b44682d) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x149e8c288)) (leaf 0x1101b1)) (.fork (leaf 0xf216424819) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x12622c42883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1fc37867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x173ee02a0)) (leaf 0x1822e454899)) (.fork (leaf 0xe21a433829) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23c474869)) (.fork (leaf 0x1a62cc4d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14a8e4)) (leaf 0x17e2dc59837)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c51863)) (.fork (leaf 0x19222442809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1e43b857) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2bd)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fe2043f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x104151) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x153ea028e)) (leaf 0x1722d459835)) (.fork (leaf 0xfa1742d84d) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3105209411821441004) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x1c23045089d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xf21a424829) (leaf 0x119882))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1aa2744a885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e238468891)) (.fork (leaf 0x1021f43a85d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1d22e454829) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1686c929a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea19431825) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b446885) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1da334658c5)) (.fork (leaf 0x1f21e43b869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19216428849) (leaf 0x2023f47d87d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1822fc5c841)) (.fork (leaf 0xfa1b42682d) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1131ef)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e879) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3)) (.fork (leaf 0x1de2c45788f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1438d6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xbe15c29817) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c236464859)) (.fork (leaf 0x2022043f871) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e458841)) (.fork (leaf 0xfe1c437867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16c6d129c)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219c31827) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a22444788d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1a23344684d)) (.fork (leaf 0x1f21e43a859) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1566a5290)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xfa1742681d) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x400708de1b834050060)) (.fork (leaf 0x14e23c44887) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c629c528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1578fe)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 47 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d69328a)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2984b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x11a22442883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c436851) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17e2844f88f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe21a432829) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x13a25449885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c2344668c9)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1616bb296)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a23445885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1131ed)) (.fork (leaf 0x1722844c819) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x5a034)) (.fork (leaf 0x1622b45282d) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x148e8a288)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xb215424819) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1be36c6989b)) (.fork (leaf 0x12621c42883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1c43782f) (leaf 0xc057923a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13a2544681d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1508f0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf21c434867) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x15b6af55c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d639c71863)) (.fork (leaf 0x1922a444885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0x10c175) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac51883) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2b9)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1c43686b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e25c43817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 48 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x152e9e28e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xf616c2981b) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1151df)) (.fork (leaf 0x18a2944a885) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844e891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d21c434849) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c234464891)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1622a444829) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda19431825) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a27446885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668cb)) (.fork (leaf 0x1f22043c877) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424845) (leaf 0x110a1f)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xfa1b43282d) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x13a26c4981b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x70060)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 46 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(filled h 47 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x146685286)) (leaf 0x1e2304588ad)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3205404805))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f236464899)) (.fork (leaf 0x1021e438841) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x20230458841)) (.fork (leaf 0xfe1c43784f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b468871)) (.fork (leaf 0x1422744d88d) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x16fed829e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xee19c31847) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1f21e434859) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x157ea8290)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1922a444887) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x121812))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x18ff182b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f4788e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 63 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15069928c)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6785f)) (.fork (leaf 0x18a23444885) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c22844f89d) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x17e6f52a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xf21c434849) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e87b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c8e8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xea1a432863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a24446885) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346584b)) (.fork (leaf 0x106a0b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15a2a452825) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1101bf)) (.fork (leaf 0xe21b42682d) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x17627c4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c23646b899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x43)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1458da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c42883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc36851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x176ee62a2)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21a433829) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1d22a4538a5) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15e6b5294)) (leaf 0x16e2cc53837)) (.fork (leaf 0x10c15f) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1922a44c889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf21dc33857) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x63e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1622b45582d) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 49 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(finish h)⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1546a128e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xfa1742d81d) (leaf 0x14226410819))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c688a1)) (.fork (leaf 0x3105208c11021441004) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x120810))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1c22844e821) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43685d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da344668c5)) (.fork (leaf 0x1021e43a859) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47687d)) (.fork (leaf 0x15a29442825) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c43786b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a409fcd6b027f357c09fcd61027f355c09fcd47027f34dc09fcd25027f347409fcd1f027f04fc163c71117c5037e00c80df8552037e16680df855e037e15b80df856a037e16080df803a037e06f82c782660b1e6b682c799fa0b1e6c382c79a260b1e6d082c79a4e0b1e6c182c79a720b1e6b482c79a92356200cc019058f0b046ad401980320b1e15a8d4a80330adc00cc0191a750ade15782b7858e34aa157c2af056f0b3468a42af85520abe15b8d0285530934154c2af19cd093666f824d849a3382099c1331b1d004e00982a985820aa615a82a980320aa616382a9859a0aa615b82a99b460aa66d282a99b1e0aa600e82a99b0e0aa606f82a99ada0aa66ad82a99a960aa669d82a99a560aa668a82a99a0204ce6798133983e33d206fcd8f01bf357c06fcc371ac100766c7801d9aea007661d8d7680270074009c2c700270064009c2c100270ad4009c2cd00270abc009cd8b00273634009cd75002735dc009c13300273454009cd2b002734ec009cd4b0027356c009cd6d002735bc009cd5f00273564009cd49002734e4009cd270027344c009c01301bf339c06fccfd01bf037c679401399be004e0098ce082670adc099c2af02673404099cd03026733d4099cce7026704cc670401d85520076160801d856a007600c801d858e0076166801d856e0076157801d854200766b8801d9ae600766af801d9ab600766a5801d9a760076694801d9a56007668e801d9a2a0076680801d9a060076679801d99d2007600e82d199963342163c2cd058f0b1c68b42cd9a160b361278d0c85530b04154c2a91ab90b066a782c180063542154c2b505530aa46a642b59a7e0ad61288d4085530064154c2a91a7900661688019858e006669680199a5e006668e80199a2e0066685801980323432154c2a9056b0b4469842a9856a0aa61548d1a856b0b0415ac2b51a110b0616682c1858233c2166c2db059b0b3466e42dba1ba0b6e86d8cc885a30aa4168c2c71a310aa615a82a98552341a15ac2c1056b0ad467742c1859a0b061608cda859b436c166d0d9198d0b1e15482c7856e3412154c2b505530aa467642b585820ad615a8cd885834364160d0d719890ade15482b7855e33aa154c2b505530aa466b42b5a1ae0ad686a8cc2855f0aa4157c2a119a90aa686a82a9a1a63302150d0d30543434465f4297852e428214fd09f052f2fe484e400b80163d7a148c00b1eb90a360058f5a8507002c7ac427f80163d5a13ecf5500172fbc7a940098012002e635800a84ef002413bcc690015001e004800798ce002a002c005000f318c0034275800a09d6630800684e70014139cc5f000d09b6004826d988a002a001c005000730cc00340018002000e617800284cb0004132cc2d0005094e00082539856000a128c00104a330a4001424f8002093e6118002849b0004126cc1b0005092e5fd824b97e23022124cbf904932fbc603423797e208de5fd8c0484532fbc114cbf91805089e55c800a844b2adc0054217956a002a105cab300150826558800a840f2abc0054205955a002a101caab00150806554800a83ff29e400541fd94ee002a0fcca75001507de539800a83e729c400541ef94de002a0f6ca6b001507ae531800a83d3297c00541e794ba002a0f2c00b03cb296c00441e18016078652c800883bf002c0efca570011077600581dd94aa00220edc00b03b7294c00441d78016075e528800883ab287400341d39432001a0e5ca17000d071e50a8006838b284c00341bd93ce001a0ddc9e3000d06be4f08006835b277c00341ab93ba001a0cec9db000d065e4ec80068327275c003419193aa001a0c7c9d1000d06364e780068317001c0c5c9c3000906260038189938200120c3c007030f26fc0024185933a000a0c1c99b000506064cc800282ff1d64005417b8eaa002a0b6c753001505ae3a8800a82d31d3c00541678e96002a0b2c7490015058e3a3800a82c31c9c001415f8d3a001a0a7c697000d053634a800682971a4c00341498d22001a0a3c68f000d04f6346800682771a2c00341358c96000a099c645000504c62688008825f133c004412d899a0022095c4c9001104a62638008822f124c004410f8922002207fc48d001103f6245800881f7122400440f98902002207bc47d001103d623d800881e711cc00440f188de0022077c00901df11ac00540ed801203b6233800a81d710dc00240e9886a0012073c43100090396217800481c310ac00240db8852001206cc427000902f62128004816f103400240a78816001204ec4070009026e20280048133100c00240978802001204ac3fd0009024e1fb800481230fcc002408f87e20012046c3ef000902261f58004810f0014043c3e7000d0216002808587ca001a041c00501070f8c0034081800a02061f0800680e70014039c3df000d01b61de800080cb0edc0004063876a0002030c3b30001017e129800080bb0944000405b849a000202cc24b0001015e124800080ab06340044053830e0022028c181001101160bf8008807705a4000403582ce0002019c165000100c604d8004805f0264002402d812e0012015c093000900a60488004804f021c000402580be0002011c05d0001006e02d800080330164000401780aa000200ac0530001004e0198000802300c4000400f805e0002006c02b0001) (ReplayFast.packedGroup 6 0x11465f3845184ae0a4a227d01d089f001480f444d8ca6112e3b087c887bb1f5c1ee444985fe0cda220c5ef088304ac2f9443b84ae0a5221cc58b08732a8c5a5443795ba2e0221aca2b046d10ce5d58bfc88631f34125442f97ce10be40e884e885b0544215c07517c110a65a78429996a2d2a20fc81d109d102e5de840b94122d42200c2f708030bc4200c2f908031004205c41f0815109607f82488087010c212c65917c110164f68404883f2fdc20fcbfd083f2ecc20fcbe9083f2c7420fc41f084b2d5c548441f97fa107e5f4841f963a107e4f6841f880a107e410841f90ea107e20f877288171004205c2f908170bc4205c2f708172ff4205cbb308172fa4205cb1d08171094205c40b08532d64214cbad085308045c6442597fa10965f48425963a10961ec8425976610962128429849610a65ac8429975a10a61008b8c884b2ff4212cbb3084b2fa4212cb1d084b2d5c212c793084b1094214c87708532084214cbf7080b2ff4202cbb3080b27e4202442795be109e2788bf4884b2ff4212cbe9084b0674212c191084b21c4212c1f7174d108e0948423825a14da210c53708433174298441f8276214a0d7c853035f06bc208c13b046d103e0d78236881b288411b440b87b2102e542824a88131e4c12544078da621d2202c237080b2884202cb5b1755100e54284039522092a200c89308032204200cbed08030bc45f443ff85e20ffe187834a87fb13ac29743f993722fda1fbcb2707ef2c7c1fbcbe907ef15ac5fe43f5934e2fd21f9c0ab05110fc632f87be87df02c408043ed8eda0fb63ae824a837306e411d43eb8b320fae5b68bfc87d3090c1f3c21507cf087412443e597d60f965b283e58e0e230a1f1ca0b07c728241f1ca0307c704041f1c04b17e50f8603e8bf487bf17d45fe43dd8fb20f7610c83dd84960f7613b8248851f0a3c5f343db8be62ff21eccbe907b31e1c1ecc81f10ed0f5e5a883d7995e2d3a1c6c38d17e50f3686790de85e70bcc7ef43cb85e63f721e3c2f31fb50f061798fd8877b0bcc7eb40df81be3a521ddc0df1d250ee606f8e90876f037c74743b581be3a321d9c0df1d15004e0098e2081bb037470643af81ba382a1d6c0dd1c110e9606e8e068747037470242b7856e379a1d0c2b71bc90e7e15b8de2873b0adc6f0439b856e377a00cc0191ba90e5e00c8dd285530aa46db4391855236d209fc13f1b010e2609f8d7e816b02d46b24381816a358a160c2c11aa90dfe1608d52856b0ad46a2437b856a350a09bc1371a6901fe03f8d2286ef01fc69042cd859a34421b7c2cd1a1d09361268ce486db093467142a18542334a1b5c2a119a10d7e8688cbc86b32fec5b8435797f62cba1aacbfb106d09be5fc826e86a72ff41a9c50706a715942fa429385262f9a1a8cbe106a3007c1a8cc0b00410d2e48c8bec869320741a4c829057b0af45f443458ed2211a1a1c2f105790cc64498b52865b2274196c32d06632a445a9432d8f0a0cb63c7824a864b22645a54321963a2d3218dc0d3063702ac18dc415020d0c5e3c583178f2e092a086c0cd021b00e408640fd97d203f65f980fd81fa0c5e07f83178a120c5e2858317870a0c5e15c8315801a2ffa185c5050617143412442fd97ce0bf6055828e85e73f4c179c0011fa9037e74380df84ca3a2200cc2a9003336ec00cc01901bd0b4606a82d181ae0b465f482d184520b4636c82af84e608da154c13f05530abc1544019855e006600c8d88827f02d409fc13f1acd0abe09f82af855e35aa05acd5f016b3584057c0af016b2f8c05ac6bd016b02d45f042a99b0a0aa66cd82a99b3a0aa600e8d7e827f04fc154c2c11aad04fe09f82a9856a351a09fc137027f0aa469b413780fe04de09f8d2480ff347403fcd1f00f701fc03dcbe300f719e403dc07b17c1004e06e80138026383a06ece0101bb09b470140138026037600c80dd855e03766fe80dd9bd6037617180dd826e03766cf80dd9b0e03766c480dd9aea03766b480dd81ba357a09bc2b7026f004c09bc13f026f0aa409bc2b5026f0abc09bc2c1026f37f409bc2e3026f37fc09bcde7026f0b6c09bcdd3026f36e409bc2d1026f349409bcd37026f04dc179cd4705e7355c6b542e39bd60b8e61f8d8e85b737ac16dcdc105b7310c6e14137827e04de1548137856a04de16081379bd604de6dc81379b7604de6d381379b5204de6cd81379b0a04de16881379a4a04de69b81379a8e04de6ab81379ace04de6af81379ac204de09b82db8e1a2f8a168cda905a3369c168cdeb05a33474168cd1f05a304e4168c70f17c5004e15b8013802637a215bcddb056f094c6ee401380260ade15782b780320ade6eb82b79bb20ade6e082b79b860ade15b82d19ad20b466c482d181be0b466dc82c79b4e0b1e6208da881bf037c6cf42b79b860ade6e082b79abe0ade61c8d6080330abc00cc0191add0abe15782b785823562157c2af056f0ad46a442af85520abe15b8d38802704fc00942a9827e0aa61578d26827f04fc154c2cd1a2504fe154813f849a04fe150813f99fa04fe67f813f99e604fe67a813f99ca04fe668813f999604fe60a8ccc8027004c09fc2af027f0adc09fc019027f0b0409fc2b5027f36fc09fc0df027f367c09fcdbd027f36a409fcda7027f349c09fcd39027f352409fcd59027f35bc09fcd89027f)) (q (ReplayFast.packedGroup 6 0x2ffa171c0db05c703ac0ac42db817a0b6e0738158859b1cec166c73f06550ade4d982b7935e12ca150cbe305431474150c1570267049c11440e384ae038e13180e397d2038e44580e3963a0376204887680ff04cc6cb40138026006606e80198542006609f8019816a00661608019856a006609b801980fe00661668019849a006667c801999e6006600c80e39bf2038e6f580e38712038e0718d7485430a8415bc2a9056f006415bcdf9056f0b8c6cb42a180320a866fd82a187420a866fc82a185b6373a099c13305430074150c3891b3104ce09982a1849a0a8667c82a1859a0a8603f82a1826e0a8615a82a185820a8605a82a1803a35ea126c24d05430a8415bc35f056f32ec15bccb9056f0dac15bcccb056f30346664019856e006600c839787220e5e6d483979b4e0e5e1cb862d9b8218b66208dc285f318b417ccbeb05f318bc17ccbed05f33cac17cc2f91e5118b6316863197fa18c6795863191ce3ca2317cf2b0c5f1434794462d9e5618b61838f288c4f3fe4313c2731ff5189682c8625800e416a30dd06f0c3712dc8364617a0ee185e00490788c2742dc309d0b90c27184c30acb6717d5184e85c861389f242da308d0a90c230fdc855460b8492182e236860b893614c2301c46d07bd155e29785578486155e299855781e6155e0cc855683a30fdc0e8cb1d07b507260e881c983922ffa2fccf610bf324947b145f597d2179606385e5819a2ffa25ec4bd0bc917ce3b487be8bcb20245f645dd90ea2fa22edc65717c1175e00282368bab208c2eac26b17d117460cd85d1836e11b22dfd0c7219112ae0cf84ab89562f9a197cbfd065f1364197c59d065f2fb4197c8eb065d0bae1758bea8b4700bc11441c38156168a0dfc1c3037f06fc5ff436386c62ffa2dbcbeb0b6f0c342dbc26b05d516c642685b1909e16c605785b1990610b2144cbe705130a242d8c2930b63152c2d8c25b045116b60cf82428b5313ac121459d8b3a2ff22d3c5330b4f03e429745a59c4616963ca8e24896f12dc2d2caa117e5168e02581008b4318e45f0459d963a163a2cdc3f70b1d1666166807e8ad72f8c2b5c0750ad5163e5d68bfc8b1324c44e9457b97ce15ee12b847e86cf3d841b3c9351ec50d767ba835d9eee0d761ae836786ce2ffa2b0c2570525157e2b0855e8ae308d429940bb97c602ee26880bb82aa02ee05d84e88adf2c745d8456d80f615b603e855e8ad702e4268456596362d422b1c4eb047d15865fa85619902264a2afc98f17e9156e5d48bfc8a3b2f8c28ec0a50a3b046c0ab450d8a3a14322acc5330ab314bc2acc12b0aaf03e412445558a822e1a2a9caa30aa72a6429b455191a2154646c855197d6154612b8be88a9f1f5c2a7c7cd048512a63b884a88a7b01d429ec19b047505e648c817982f20cda059c0b30a7b034c081453b97ce14ee051828e89d30464274c1230451073650481cd87ee2d420e0c1cd0383070412440b389d202ce08080b3986202ca295c2570a5709ac428452592ce14964b88c008a3b0c3c28ec8d317d50c663a08bf6860f0c1c18cc3190a3b2fb4286c8db17d1054603e81508143030c050c0a1021514165e88505959e2e0223fc19f052507ee1748bea83eb07d40fdc1fb08fd0e9e1d38bf483c7078c12440b3816608a227ccb5f09f3168c5fe43a987522fd227bc3f709ef15745a9415b82b62f8a27acbe909eb0aec27ac82909eb09ac5f544f19422134a274c10309d3303c08342bb85762fa2271c81d09c7208c270c2e917d5137e0d0823a89bb068411d44d997fa13665df84d9963a136646c8bac89af0cf41d344d593ee13564f5823689a72a5c5a544d182a22f8a267c4ef047513365fa84cd95821336112899283c3209442941d783c2075e0eb84cd8a2613362608bfc89972fa4265c81d0997239443b44c9815e132636f84c980860402263c2ff098f0bc4263c301098f2ff4263cbeb098f2d745d644c5912e2d4a261cbfd09872d74261c8d109872ee45d6438387062fca15cc2b917d1130657784c195e2092a204c787081112fe4da84bf937214ba25ec809097b183419544bb97c212ee33b84bb924618e225cc3c90a5d12ae0cf84aa896713ac259c60d0a5d12b618384ad85ee12b623484ad903a2faa255c1a109570694255cbe109531ae442344a188da14da24fc285108d12765e48b4a892713ac11d44919422107620e8bf286432ef4190448f97e6123e491848f8cae123e54f848f934e2562241c48320151236241900889031204833448b890241a2244c4832019121e241900e890b12048354483a00a120e13a90068903418c240c27720c910c63e78430889f113c811447d889e408223dc44f204911e6227902688ef422c23bc513211911d65e58b4a88e714bc239c53308e703c4236447185122f9a237c00708fd11b6283846d89fe0922235c8d1123111a64618bea857f0afc5f4446797ce119e2a0828888832ff4220c5ef08831104233c507049109c62b7827087172fb439d438797e60e1e1c3838b98b20e2a232c38717e5118e20b8463882608a2230c8cb12310f5e1eb8461969611860f684619512092a22fcbed08bf2efc22ec8d9123102565fe8095812a117604b85f288b72f2c5a5426f97d609be5f4826f906609ba0ecc79503b307645f44459843a116626f823c88af091422bc2d50525) (q (ReplayFast.packedGroup 6 0xeb21d2c59907490b066f883a4826f04dc1604599826e37ca1d0cdd1074112366e783a0873f37341cf448b9b960e7a1cec48b07390ad66e3839c826f0ad409b448b9b920ad615a8daa827f0ad46d7407f827e01fa1c4c38900fd0ad615a8d908913365415ac2b51af1121e15a8d7c849b09342cc43cda1960f32242d0cd07990d7e65c835e890732ec1af4297852e1a4214fc29f0c210a5e14b8692853f0a7c370448189021a6a23ec47d0dc511ee23d86168903120434e447d88fa1b9a23dc47b0c351206241848488fb11f4245447b88f61202241d0570d4111f682a86ea88f7414c312447988f21ab2227c44f0d610eee1dd86ee87730ee43764479890e11e2227c48308f50eee1dd844e87730ee423e4487890e406a241c48320310eee1dd901687730ee480a44878c4e121a241c61509110eee1dd848287730ee424646279fee1aea30acff50d790eee7f9862687733fc4378427d9e7a09f21dbc6c50d2d0ed636386be87671b2436143a38df21bd217cc6fb05f10e6e379839b9e0a1bda1c0cedd0df9037e06f869886ff0eec368437b87721b7a1bbc3b70e110dbe1da870a86db1c341b6ce7107650b066f783a2826f37141cd40b5826e02d215ac2b5070104de09b82c0856b0db41bf4137826e0ad21b6c37b06db34cc1b6c37706db33dc1b7435f86da0d7e1af8cce89f313e430a40fd81f603f22d8c5b117cd05e60bc83328cff0a7433f465f80961a1a050c65f014119be3b4866e8c3b2b3c30e466d8cbe19b20fac00703e91626139858888ff11fc5f344a989522f9a230c46117d91d963a08bec883f107c5f342db85b62f8a171c2e317c5177e5af85de8ec724645f643bf80020efa176c2ed17d50b9e1738bea8bdf17bc5fe475b918e2faa132c2650ffd1d664608bea870b0e145f94757974e2ff2010c02117c11d564388be88ea723145f5475190f22fa23a7c87717d11d364398be88e97213c5f34749909a2f9a332ca4d17ed093e12786648e8f26445fa4745800a287a39fc26d0eb51a7e001869e85a3031416845f18be22ff2172c2e517d517b62f68bfc8bef17dc5fe473993262fd239bc96317e50d5e0038a6685170a2c5f3425187ee0d5a045c25101150cd619a8bec86670ccc5f6432b86562fb2321c64317c118fe31f8be082ab05545f1473590922f9a399c84717cd055e0ab8be282b305645f143ab87562fd21fdc27307f50ec61d88bf482a7054c5f1401f803e2f82397c96117e51cb64ad8bf28e57257c5f9421792b22fca0fbc21703ed1ca65f1873a87bb088c1ee465984ba19664198be882d32fac0b4c1690cb305ac462444d8f92113622686598cb20402166cbf705991c9e0d8823a81e708fc079c23b01e70874079c21501e703cc124472587922fca391cbed0e75028e06280a38146041a390c98b17e91c7e058871f8082040238ec9b5162d0fae27c83eb87d62faa38dcbc917011c6654a8719950e092a050c0430143195c050c0a117c11c56061871581a608a2388c27313a51906178864185fe19065f5864196ba2ff20fbc1f70c811c3e43f870f88121f1a24ac277092909561328254849b093467c470d9d2e3a62385ce971d351c2674b8e9c8e073bcc77b46ff9de63be237ecef31de91bee78d8f1e8df33c6c79046f79e363c7217cc2f91e5d1bd617c8f308de70be479646278c4e3ffa378c6271ff91bbe814902c8ddb40a481546258c4a4172375c62520bd186e30d90708dcf186c83946178c2e41ea371c61720f91b8685190a48c23184485646138c2642ea36fce971d3d1b4674b8ea08d9f3bcc77d46cd9de63bf2365cef31dfd1b2678d8f228d8f3c6c79246c59e363c9a361c2f91e651afe17c8f348d7b189c80046bb8c4e400a358d029205d1ab681490308d431894830469d8c3641d234dc61720fd1a6674b8ea28d2f0be479b46958c2642f200cc0191c3d1a4e85190a68d2318448574013802638e21f8c89507e11a3e56a83e08d1b2f9c346c65d0d1b211c346c6c1046d1a2e297868b8a6e1a2e1e1868b80be2ffa344c21b0d13019c122468780821a1e027868788962f8228dca090a3722345a845198a32146e28d82488d0b01ec342c07d0d0b01d4342cbf50d0b2f84342c92313151a0e5688683959a1a0e1f0823c8c3b2b4430ecacd0c3b0f8411d46198c3a186630c8c008d0301f4340c4fb047519fe5f5867f81a619fe15382e989d20ba233ec541169519e65f18679887e19e609181568cef119c5a541b98ee206e63b481b997c206e603a81b8832f1dc45f0419197fa06460c88197832e2eaa339c7810ce71d9c1254671940e2fda337c7750cdf1dc4337c42b092519b632b866d8cc219b65f0866b815204020b1c7c102c7058c3df46679532198e40987be8cbb2f9c32ec84f0cbb0524423465b963a2ff232ac4090cab092c328c7610f85193e5f3864f912e12a2325c1f704950d0e1a18be88c930bc419946479532191e551852e8c8b2b345c6417182e21916083864580760cda320c169049518f63b8863d8ed218f63ba863d97c218f603a823c8c7710243e4463997fa18e62cb8bea868b0d145f345df87ee177e2ef8bae8c630524234462f82ea18b605581008a3b18f45f04301860214764758be8872f2fa41cbc24b072f10241cbc83510ed0e4e3b783938ed211c21c7cbb717090dae1c7836b8726) (ReplayFast.packedGroup 6 0x10220a7c755029f053c3a7433f9ec20cfe19f8f62905b395c416c21f1ca901e619e807980f2007a411cb6310472b045c4481b97ce206e40f881b8ebe1d2a40ccb5310332a4440cca851033181440ccbfd1033101440cc39710332d645c348158292205240bc0b117c1205609d85dc897f12dc25fc4bf0c8d20365f1880d89d2055a403c8d1100f1544403cbeb100f0c3c15e480388da200e18584d8900300cc5ff47ff8fb21ffe3eb824a8ffb183419b47758eea1ff60da8be68ff70ce41fd47f989321fe61e485348feb24c438847f387ea2fca3f8cbfd0fe30c1c2f7438397e60e0e1e483828fdf12d45f9442b8d5e10ae359842b88562f8a2a3cea50a8f175475344d7a11a135e185908a839f3ea40e7cfa7039f135c0e7c9691801069671281a5839e388a0d0c19f034306940d0c1a10a8f1ccc2a3c6b317c10d062a38341868211ba3d8c5470f610d8e1ad83628fc3086c3f0440d80ce2ffa0f1ca27081907660ec81e28fdb09b426047eb83321fae3f587ed81f609223f5c1990fd7109415e47e997ea1fa603c840e8fcf2a445a547e59b521f960928da689af3ea426bc9751f4d0d967bb836586ca3dd2087c2bb021f043c15f440f89ae2fd2022c04503c505960b3816582ca1d4a0a5c14b081d1f8e0b587548fc3019c11e451d97c2147628e87e19902190a3efcb1d0bb91f6e54187da8fbb096414947db951e092a3eac63906951f4e24b87d3894609223dec07b0f7b01f43dec0750f791f3e5a587cf83da2d423dec5a10f7b248c5fa47bb95ba2e323dbc0b7057d1ece32986668f630d041fd41c99646092a0dfc1bf03930724124479797d61e5e1f587978c721e5a3d6cbeb0f5b0f743a947ab9f521eae4b78fa68f433e243d0cf850f431bfc3d047a996322d4a3d3cb1916ad1e867cf87a19f361e867da87a19f621e86373879b8dc61e6e7f5879b9fd21e6e381879b8de21e6e82586ec8c73232c31cc8d90c71083e10782488f2f20743a9478f97d21e3e3a8878f8eaa1e3e40e878f963a18e23c2cbed0f0b183419544bf897e0f561ea8bf28f072fd43c1c9b30e411e06211878189b6090a1dec3bd1fc91a463488fae8eff3e4c7d7477d9f263eaa34dcf671ef504de09b8f8085f33d9c7c0428385f20a0a13ec2f904f90e6e1cd827c86df0dbc34d477b9d8a1a6a1c0c36f07011b7e762838081fb03f4755436d86da3aaa308c6111cb51b467208e5a8d2f390473046939c2e38a21d2c3a51c5d0e7670b8e2e85830e7416042b5856a0b02348c6df0c931b4409bc13704ff09fc17cc2f90c2f1a5c1b7c69306df1a4407ec61506dd03e607c80fc8c2b185c308c5990c2916c62d88be28b3318441d2c599074b0e941cec13f073909363248bec816b093405a470b849a1c2a03fc24d00fd1d9e12687668dbf093436f46d1849a1b4209bc24d026d09fe126827e85f3093417c4697849a1a5a349c24d0d251a46126869086df09341b74617849a185a30ac24d0c29184612686108b3309342cc43a5849a0e921cec24d0739121e126848689130934244413f849a04fa386c24d0e190e2612683888edf23d459a476d95fa2b9a154cb7716e901fe03f82a88ecf01fc6d8470d80fe1d9a1c4c3890e191c2e1c4870a890f121c6d64489891236b205ac0b51b591d9e2438db28e1b12246d9470b816a36ca09fc0b5027d1a5634a90c28e131a548604297a12a0a5a379d093052d120624090888ddb1bb4844447988f21bca381c479207d0bce7dd82f28dd73eec37546ff9f721baa37ecf8d1f451bee7c58fa28d9f3e347d2400b80163dc235ec6cf1ee10ede35e83b68d771aec1db46c78d7a1b1a37cc6bb0d8d1bde75d8ed48deb3aec76b40df9cd6037a343ce6d01bd123673686868027004c72943a1802639421c8c39107410aa6154848c890f121c6c940b5816a364a244c0b509111bbe86290c886bf332c1af44839996120a23ec47d210d11ee23d9084889f113c37746f3889e4102378c44f20750eee1dd90388ddf0eec81e43b9877240da05ac0b51af501fe05a807e890f02d42434695a16a1a52309d0b30c250a5e84d8296853f426414f4481a0a21202376d04f090111e67f7847885e73f4417946eb9f9e0bca1e5cfcd07951b9e7e583ca878f3f241e346e39f8e0f1a1e0cfc507811b867e183c0877b3f041de46df8dbe3e52368c6d11ef91b7e3688f78826f04dc7b446d1826e3d92005cf5100151b3e7a7800a85233d3414846cd9e960a42146cf4905191b2e7a3828c85073d1414146c99e860a0a13fc6c904fd09f679f827e826f04dc13e46c9826e3d021dbcf19076d1b1e78b83b6876b3c541da46c59e260ed21d9cf1107651b0e78783b287473c341d146bf9e160e8a17cc6bf05f10e6e78382f8826f04dc1cd46bf826e3c2235ecef10d951aee77786ca8d633bb436646ad9dd61b32350cee90d9d1a7677386ce8d373b9437f46999dc61bfa34bc6970e050e0676f8702826f04dc1c046979dc204de09b8ec28d273b1c09bc1371d511a4609b8eac81bf3a0c06f46879d0a037a1bfce8106fd189e73f837e86f739f41bd46259cf60dea1bbce7906ed186e73b837686df186c1b7436d9ce60dba09bc13706d9186e73a8137826e396230bce5d026f04dc71f46159c8604de09b8e268c2338ac09bc1371c29166609b8e18875f37dc1d743ad9bea)))) (q (q (ReplayFast.packedGroup 6 0x227407cc0ab01f3124407cca0301f3041c07cc10101f32fcc07cc04301f3003407cc04901f3254c07cc0f90ca312dc328c1e70ca3100c328cb390ca3038c328c26d0ca32e1c328c8190ca313e4328cb5d0ca3031c328c0d30ca30bac328c1fb0ca313a4328c21b0ca30844328cbff0ca30f14328c06d0ca314d4328c43b0ca3153428040f997e603e621380f98ca203e600380f98d1e03e656a80f996a603e649480f9847e03e65fa80f9963a03e610d80f9843a03e61e480f997d203e612480f984ae03e606380f981f21fe24a9c203170d1946071865196a619461fb8651963a194658c8651857a19461258651862e19424a8c60512a32ff44a8cbeb12a32d745c3494f8ffe1d4a4a6c7850601252e32b8216929319944a4cb9110dd251e21f8945888a1c524a0c84d1283041c4a0ca0b091d24fe03e88de82a3111c0a8493d852624f616182429277209c3a44939836624de0cc846c92530854494c1990489239e47387c6924f2ff4493c55d124f09643014925843e0e5248fc5a7123f14cc48fc4a311c1216e3bb885b92660d5a41bcbe9106f115441bc45310b50c06180883797da05f2133cbeb04cf099c41b491195222472445c3c9111713bc297484797d2211e445884682d319040b4c2f102d123ce5fb88f3a08624423f6c7ed06150c064798300923b222c48ecb1d16ad246e7bb891b98ae3dd248ccf6112330d3c7b149179d4a245e32c8ea68e0336a4380c7011b4d24567578ec888b3389422cc89b1c450f7672b83dd87ba395211ec23d08b3116448ac2150491192e819864ba06a131e22a84c788a608a20b4c64b02d305a4263c4c7122707f4125491190f21e82487cd75121f03546bb4909918e2422485cfa91217316c7d349098ee21f0a035c21b00d701ac11f462189061886310835e834f2f9c0d3c1a708e1241e5fa89078cf609c2481cf61120724b47b148ff870a23fe62a846491f72f9c47dc19f08e1231602588c491f3156c47cc1f3086523de54088f7951a092a47ace2511eb0c5c71143619eee0d861b08f7482ab230c0aac4e902a923ce5f688f38c1e0caa474c71f17e521fe43f88e98e1e23a620488e7990e1f2231dc87f0c750b4636982d08c47120c311c62306bd239627488da8f8b1f14472cc910f7d2386096824891bf134446fcc4102b9236e0ad88db984a055a46bc7c911af32543e148d380ce234e08e815a919305445fa48c78cae231e02188c797e6231620d8100918710f4461c4430451213e5b1884f96b2213a40bc369102f1f1c40bc587102d192e0b4864a9087197c080438d880a2fda1c3cbed070f183c195408f957a023e564808f8496023e3af870e8023033c008c011011f08a4047c08f070d03de024884280db2fcc036c3c500db14d4036c50100db01b407bc0f70719065e02181978082065e0cb87be91830714460ca2311833ea4460d0330f410e667d4839987323e9a45fc715020d22f66ba88bd8da635da45ac7610495226676488988ad32fa42b4c7150ad30aec2b4c56904510c065f68301860222d619a817c86030c0445acbed116b314c45acbed116b0cac0be48af96ba2e1a452ceb31d9909c65fa8271934e09c242bc8510b590c065c083008a77096c29d430197da0c065fe83018602215e42b88a597d2229658e88a59116229643788a596a6229654888a5950a229642488a5872e22962028bf690932ff4424cb591091228e5ae88a396b2228e0718bea8e4f01d4393489b862e226e00481d891331a6444cc6bf0d911e6e17c879b9f3a1e6e7db879b8dce1e6e34d879b9f321e6e7d9879a912b124444ac9f9112b041c44ac237112b001438a47798ef22f8213ac275046d224656e889195c222465fa889187a214ca444cb2316a522165a58885993a2d5225cc4b509711c4649487109103012c440c4630201011e1e78047808e022a034c069110301c45ff4879a06621e6519903490ef118c0e14395906a0e5240bc76b102f205c1c9487581ae08a2439c1e3086521c6445887196a621c63e3887196460fb2437cb5110df325c5aa486b953e1c96392864690c32b0c430cad7049520665f488199116206640c8b5090bf0c045fe45d78db2175e2eb82288e0712445a543ef91160fbe204883c872b187c39f4369907a0da63e0836997c20da602183ee863f2ff418fcbe9063f2c7418fcb51063f2d4c18fc405063f28f418fca85063f2a4418fc433063f2d641cb41cb9f0a072e7cd81cb9f6e072e37381cb9fd6072e38181cb8dda072e82581cb8de2072e7f481cb8dc6072e7d881cb9f66072e7d481cb9f4e072e7cb81cb872a072e7bf81cb8452072e7bb81cb86d23dd20a5c1cb029509c6491872080c309c418f4025875200961d38025804a01860308bfe90b708a442dc71510b7096c15d485984ba216612b846883ff07fc125436b819a0dae063836b86d61c5228cd08d0a331464845419197fa064658d819183222d42278c10709e32134278c4f117e5206640c8bf690af19045c3485188022146161847e909f2ff4427c2f717d514260548509832e1cca280c5090a031404124484d820e213660e810a9097034c425c413020d02c6058884b83620a4a424c2010b39211e0a78404908700e45ff4841843e1cfa216c6ab085920f63e3883d98f61f0241dcbeb1077097c41bc21505d520ce55e88339592) (ReplayFast.packedGroup 6 0x5a625e8169815605a60da8169892205a633e8169872605a63e38169899605a65618168836b041c0dac101036b0a640dac043036b06d43df41e781f2079e05581e783ce0806306820195aa08065fa820182a20b320f3c0f903cf1ff40f3c4cb03cf18340f3c4fd03cf25340f3c89d03cf02ac0f3c20103cf11240f3c2f703cf2fac0f3c1e705eb2a7c17ac55305eb191c17acbf305eb178c17ac50705eb13fc17ac84d05eb0f2417acbf505eb2b0417a432f83320a4a17aca9f05eb2fcc17ac4b705eb2fa417ac40905eb100c17ac26d05eb20bc17ac24905eb1d4417ac54905eb06cc17ac0d705eb031417ac5cd05eb0d0417ac43f0451079e05581e7929a079e44e81e781f2079e27e81e78e4e079e5f081e78ffa079e10081e785ee079e30681e78892079e5f481e78ffa079e26581e783ce0bd620482f585ea0cbe3e1832f80860cbe463832f8e06040217ac66f05eb1dd417ac76105eb119c17ac889049508063fe820189960806306820189fa0806055820197fa080617a8201953e08062a982018c8e08065f9820180be08060328201909a08061e9820180760806197820197d2080658e8201840219462048651880619463aa86518e9e19460688651905e19465ff844d97d61136033844d843608fa197c0cd065f2ffc197c067065f08fc197c023065f251c0ae42f58ffa0bd626582f589fa0bd639382f597c20bd617a844c84030804197c203065d11365fe844d97d2113658e844d909211365ab844d8812206217ac0ab05e90c0e38a894085eb1ff417ac2f105eb132c17ac1e705eb05a417ac2f506071244181cb4b0607231c181c9090607119c181c7750f850bd608382f582020bd614c82f580860bd60da87c283cf2df40f3c20703cf2b040f3c75903cf2fd40f3c447127d06d633781b58eea0a4a07cc94d01f3227407cc0ab01f303e40daca99036b2b3c0dacad1036b18740dac727036b1dd40dacbe1036b199c0dac8c7036b010c0dac101036b12445a540f9929a03e605580f9884e03e607c81b5836a079e56181e795ae079e56e81e797ea079e0f382f588920bd65f482f588120bd643582f590120bd644e82f5902e0bd61b482f5892211d20f3c80903cf0cdc0f3c4cb03cf22740f3cbfd03cf19440f3c2f103cf10040f3c0e303cf2fa40f3c29303cf10240f3c77503cf239c0f3c7250f8d06d607c81b5866e06d626581b5884e06d64a681b5913a06d605581b58e4e06d65f081b5860606d617a81b585e206d620081b585ee06d65f481b5927a06d65fe81b5909206d60cc81b5836a079e0d981e78d16079e22681e783ce2472226c337089b0bc4226cbe9089b0bdc226cbfd089b2c74226c401089b132c226c89d089b038c226c409089b0a3c226cb51089b2d5c226c587089b100c226c90d08991a2e5f4868b97fa1a2e58e868b90921a2e213868b89221a2e083868b82021a2e006868b90321a2e204868b83ce1a2e347868b95aa1a2e5a9868b847e1a2e5fa868b85861a2e10e868b84361a2e147868b84921a2e2c2868b8b4e1a2e1e7868a90332fa440ccbfd10332c7440cc84717ed132e183885e8607109c181c72706072f84181c0f906070cdc181c94d06072274181c0ab06072064181c44906070c0c265c3050997132c45ac901116b231c45ac8b512a3001c4a8c1e712a31a3c4a8cad512a307ac4a8c23b12a32fd44a8c19912a311b44a8c53312a30f244a8c3d1042d22d65f588b597d222d65c388b5840622d620488b5916a254659d895192a2100a45ac409116b2d5c45ac7c3116b2c8c45a4901913a2406480895583ce2d2a480cbeb12032274206cbe9081b109c206c0ab081b2e1c206c7cf081b2d2c206c203081b092c206ca9f081b154c206c647081b1024206c26d081b20bc206cbf3081b143c206c3d3081b11b4206c751081b2134206c1b3081b0344206c40d0475132e5f484cb97d6132e05584cb8922132e08084cb8086132e4aa84cb9202132e5c384cb968a132e59f84cb8406132e20484cb8f86132e26589578e9e255e3ba89578cb20a4a4aac42712ab001c4aac68f12ab2b544aac23b12ab2fd44aac19912ab11b44aac53312ab0f244aacbf312ab280c5fb490197d224065f58901970e240648089558406255659c89558806254e2048951905e1d3a480cb8712032d4c480c20312032c8c32a481997d620665fe881996ba2e1a07cc94d01f30c9c07cc60f01f3181407ccbf701f303e440ccac310332b5c40ccadd10332fd440cc6511033240440cc80910332ff440cc89d103302ac40cc0e310331cec40cc8db10330c7c40cc1191033048c40cc81912a32d2c4a8cb5112a32a7c4a8c40312a30fdc4a8cb1d12a32fcc4a8c2bd12a3118c4a8c31710852066055881991b6206608c881989222066083881981a62066461881980fa02ea328cbfd0ca32fac328cb5d170d03e64a680f9920203e64a880f9884e03e639380f997c203e630280f997fa03e630780f9929a03e619380f981f219460558651913a19465a58651953e19465f9865183ce19465c3865196a2194627c8651840619465ae8651914619461fb8651963a19460fd86518806194615e86518232194609186518ec2194618b8651921a1946231844c81f3254407cc42701f31c9c07ccbe101f32fdc07cc60501f32ff407cc60f01f3253407cc32701f3)) (q (ReplayFast.packedGroup 6 0xe46428877c858f111c163c3f517ed098e13182c78cb22faa009c01900270e84009ce3b0027004c163ce23058f311c712407f809e01fe03f82c79b860b1e6e082c7858e0e42428cfbd10a3242c7df4849a0222126809884994162fda423d083108f109c84040198032198670886618eea384a027ccf5009f013c330cbf30cc31984679404f99ea013e0278cf2802738d400943918ece0e423ccce250f331e64711433f867e211e4818bf29033187440cc83310331dd43e143dd905a0f761ee8bea902f244c5a94025819a009606380258e2a009604980248a372c7428d47dd881221c2328c25b0ca11c9e4618bf48e4b113c392c4810e4b412c392d04d0e4b4114392c87907751c36147870d91be2162207cbf5081f111c207c3c9081f103c5fa43479ec20d1e1a38f6285d30ba45f5468b90da1a2e44d82bc881f01dc207401589a2005600a81568ca3030c15d41b5836a1efa301c1010c07042c301c0990c0700b411445e78c062ff2170cf0305c30b8478045e3817211c21c4c3890bc700743864557862e1f222a7c02b057514ce053838489fb2f8419ec33d003d13ce0cc87dc89db25f4276c97b0c7d132e5fb874088172fdc3a043d180aa0a2a1c9c5a70727238429942cd8a660b3627f855684bb1ffc12141278a66049e62c853681f303e4093c12704bb2fdc12ec32b0e81079e6d481e78e0a369a093c0f9024f1834093c60f024f1814093cbfd024f049c0f3c0f903cf227c0f3c88d03cf0cd40f3cbe903cf19045c3416997fa05a60a78872824f2fdc093c40b024f2e1c093cb1d024f2fa4093c741024f190419a40f9815603e609380f987a203e607c816995ba05a65fa8169859a054207cc0f902d30bd40b4c12702d313b40b4c0f902d3067c0b4c23b02d301ec0b4c24302d31c9c0b4cbe102d3079c0b4cbf502d30f440b4c33702d305a412ec0ab04bb09741c9c8c5072715041c9c467072712c41c9cbf307270a541c9c52f0727248c1c9cc4d07270b0c1c9c3f907271d1c1c9c20507270cdc1c9c4cb07270e4c279cbeb09e72fcc279c4ed09e72df4279cad509e71d4c279c54f09e71ffc279c7db09e72d5c279c1f90e6d12f6136846c87270f8c5fb425d866e0976276825d833e0976121825d83ce09765fa825d89960976055825d96fa097656a825d95820976428825d97d6097612e839397d20e4e20683938ea60e4e1c984bd8f9e1ffa206c659081b2074149425d97d6097619b825d833e0976121825d89960976055825d881a09763e7825d849609763ff825d8ea6097612e84bd904a0a4a206c3e317ed0f463068126860b2fac182c4310ea50bd60cf861c824f05a4093c0f9024f02ac093c2f5024f0cdc093c4cb024f0c14093cacf024f2b84093cadd024f2fd4093c4b9024f2fcc093c3d1024f1034093c4b1024f14dc093c2cd024f236c093c4bd024f2fa4093c4f3024f0bdc093c5e7024f2fac093cb87024f2d94093c12709fb2d5c54f412797d6049e56b81279646049e592812790c2049e218812784da049e41781278eb6049e23681278e0a049e09384fd823613f62a184fd846e13f62c884fd84e613f620a822889e72ff4279cb1d09e72d5c54f44bd866e12f63208b86881b02ac206c0f9081b0bd4206c305081b2b3c206cadd081b2fd4206c3d1081b2b84206c4b9081b2fcc206c169081b2d2c54f43d187c62fda1a0c49102010c1617a8305866e0c1607c830581560c160cf83058c3a0c165c3830589e60c162d6830590ae0c1611d830580b20c165f5830580de0c16033830596ba0c165fe8305860a0d061c9834186820f4625883d18a5e0f4629b83d180ca0f465ff83d1806e0f4608583d1801e08321c9c0ab07270f8c5fb434185ea0d0619b834181560d0607c8341833e0d065c3834189e60d0642b834197d60d065ae834197fa0d06182834184760d0634783418b5a0d0602c83418c820d06265834182d2103217ac16905eb03e417ac0ab05eb183c17ac60505eb2fdc17acbfd05eb0f8c17ac2f506832fa41a0cb1d16a10bd607c82f581560bd617a8341959e0d065fb834187c60d06302834197fa0d0656e834197ea0d06307834195c20d064a68341864e0d060b4834186820e4e5c3839389f20e4e5ae839388520e4e5a8839397d60e4e25b839387ee0e4e58e839397220e4e12b83938cca0e4e14a8393857a0e4e175839387a20e4e0d4839383820e4e096853486832e1c1a0c42906832d441a0c4f906832d741a0c4b706830fdc1a0cb1d06832e441a0cbeb068319941a0c25706830f441a0c2bd06830aec1a0c2eb068314d41a0c67f068304b41a0c54d03810bd64a682f5864e0bd60b482f581f20bd605582f5833e0bd65c382f589e60bd630782f58c0a0bd627c82f584760bd65fb82f597fa0bd603e82f587c60bd65ae82f597ea0bd65a882f597d60bd658e82f597220bd65f482f58cca0bd612b82f5934e0bd60fd82f597e60bd608c82f5824622020f3c19f0d0103ee07d82bc82d3253444e40f9929a03e607c816982d2079a0dac76b17c105a644e81698c1a05a6276816982d206d654f81b58c8e06d65f981b5879206d656e8bf482d32b5c0b4c60d02d30cdc0b4c4bd02d302ac0b4c169036b2fa40dac1b505eb19f417ac39305eb1f1c17acac3081108062238bf4836b12f40dac491036b0da40dacac30811) (q (ReplayFast.packedGroup 6 0x2c45f347b3913e1eca341cacf0d0524863b9892092b32d844ac48db91b62f8a311c62317c1164e2758592925f17541754357925e0d5a48fcbeb123f0bdc48fc59705d51f8e27c8b8a8c233e5c308cf990c231f8c7c841938e56064e0c9821689772f8425dc6b90977195c25d43ad8be20eb662785f68027004c1d6c6f7075b01fc1d6c91d075b00641d6ce4d075b399c1d6c627075b3adc1d6ced1075b1b1c1d6c6bd075b1d9c1d6c48b075b0eb4308c91f0c2338cc308ce490c23398c308c6250c233acc308cecd0c231ac4308c6c50c231b34308cf6f0c231bf4308c4870c230ad4308c39d0c233914308ce5f0c23186c308ceaf0c233b24308c6a10c231b0c308c6cb0c233db4308c6490c233dac308c6c90c231afc308c6990c231dec308cedb0c233b64308c36d0c231694308c90f0c21248656a89219242256a21aca23086917e619f85f98bf22fd24d9cbf70e751bee37d8648935b04b44d649b18b6a26c627c8b88935b14bc4d6c5c7170126ae5f68740900f0c1c403c2ad100f201c5fe49a9953e26a644e8b4a93470fdc4d149a589f22e1a4d1c4f913472e4c4ce499f97da1d024cecbfd133b0c1c1ed499b886e2fd24cccea51333098c753499797fa265e236853691cb23945f1499597fa26561ed899598e217b204cc10101330264085491797d2245e12b89168823265429741bd837a10462088750932b31c429a477997ce1de6057877981521de63bc87328afb0fdc2bec57d16a11f8e7c787e392361a6a3edc51117fd153e017854e8f4f2fa43d3cb1d0f4f1f8c3ef4631958618c643086318fb61e9a099c13d0c61046e08d813293272e4c5a8499190062fa24c7c3cb131f1bb44c7cfe9078f1b8c1e3c3c7131f21447d6498d950a0fb24c5c0930451262658d898993e62d424c3cc490fed26165e58985916a2616200834a8fbf1f7c5f4498197d626065ae875292fb2d6c11b4979805608a24bace4512eb391c4bace3b12eb069434941bd8e9e06f60de875092e72f8c39d41038e2a040e231810292e32f8c4b8c4d112e3056c4b8c44509d1259e4b380f889032fdc39d40e58882039607285e6889f1bfc227cfb5089f1b9c227cfeb089f3ec4227c6e3089f3fa4227c479089f3eb4227c6e1089f3f9c227c44f090312044b8d043209507060e0853692df3fa44b7cfe712df11e4392496da09225b623e908e92d735d44b5c0c51aed25a61d6891e922f1c5415d434f869e2f823e8ce570fa31f4472a48a58d8a22961da88a59e06229634e88a5922e2292376cfeb0ddb11e4376c6f10dd9259e5e48bf692c71f044b1cc8d0f8525864f6896193f208da0e0cbe9038313fc0e0c46d038307044b0c259057924660ba80f8867f246419fc33f17c1257e23c895f889e1bb682586ec8cd700fc335482983c62ff23c8cbf70e75151e75285479d4e151e2a3879190522faa3c6c8250e9514963c685258f221496292840892bb425c4aec4770de5256e54a835692b325ac3a2495797d2255e40e875083b307647114951953e1272178c2f1066d1ef603a87bd97c21ef63b887bc929b10243a8494b97d6252e40e83e4927f15045c0493d936a2fda479c0af11e71dd4479c84508e1230646588c191a223065f488c18aba2ff2424c0af10931dd4424c8450525139629884e58a5e1396272846c825b109c297405380a604b2010c0210cc9211e25b88478b0a2d2a059c041016504a61228129825208ea3d0c1010f43010c333479b97ce1e6e0d885e28e4b2124392c8470e491c2e423870b90921e6a330c8490cc3211c4794649908e192642487a08c2f212430bc8471181072e42481cb908e072a227c849089d0ee642483b8809f1984027c04f0c9109fe330827f809e09fa30ac6610c2b013c30b4599809e1666330861481bf198406fc04f0b31004e00980de8d0f004c343448d8026123205ac04f01691226027870a890f013c24343af809e122209fc04f027d0e260278388874b013c1d2439d8cc20e72160c04f058101fe03f83ae8ecf013c3b346918cc21a46027869085071984141c04f050504de3308137809e04da1b7c66106df013c1b74479909211e2240c84709011a4e33086928ddb211c376447d908e11f223dc84708f51bc642486f0877721241dd4611809e18463308610870319841c0c04f070109f6027827d8cc209f207ec04f01fb198407e491f8cc2386a48ec6611c39006600c8e368bc7178c5f341298252247602a824892272274333490b8ee2199a484c4ef121301f4484c23f1213133c484c1991207247c297490197c62406274890191b624065fa890195ba241a470cacf11c32b4411d48b5860e22d65fe88b591b222d646888b597d222d61ff8bea911b078c446c237111b2dac2194407880e2fa2438c89710e32fa4438cb1d07b121ae5f9886b9246252a00bc23b002f090c00bc01710d701645ff467b80f619ee33d886b8402134242fc96d10bf25946004857807603da3f7c5950fdf10fc2e6465989320922212cbfd084b2c743ab412d825a10922c9c46d024d126e56d8356881b269c206c7ef056d0fd64838be086a3141c1a8c49b0a6d083e109820e838b3ea40e2c9731f4d022e2c98248804307143a3401b8042006e1a8801b80362ffa01ec3d3007b00f404543c197da0f060ba8784874310341d0c81d17cd0e4637083918782) (ReplayFast.packedGroup 6 0x89e21882278e2a089e5fb82278922089e5f48227844e0d0e5f583438686126e3918678886328245fb435381460d4e2da835385020d4e2a58353850e0d4e1a9843194122fda1a9cbe906a705f41a9c71506a712441a9c89306a72fdc1a9c22706a72fac1a9c4e106a7048c1a9cbf70e51089e5018227911a089e5f98227904e089e38f822797c2089e3b882278d56214a0fbc6e91375028e05181f797e607de2a081f797ee07de50189a88147028c0fbcbe303ef1cec5fb40a383ee028e2da80a39126028e14080a38a96028e2a480a38146089e47e822791b2089e4658227916a089e5fe822797d6089e27082278bfa089e274822786a60f9a051c5410147224c051c1d5014705f4051c2df01470a1c051c0a3044f089c218ca9908631c0c44f42df8e762fda0eaca851111028e0be80a38a82028e14380a38a96028e0fb80a3844e028e5fb80a38e62028e3a180a3909a028e44980a3850a028e2a480a383aa028e50580a393da028e4fc80a387c6028e52080a38e3e028e08080a397c2028e3b880a385be028e0a880a397ea028e39c80a3814610c65488431926610c624d843081472fd4051cbf70147282c051c71f01472f84051c67b01472ce4051c0a30f3f1e943cfc5250f3f0d2c3cfc0f90abd1ce60028739810a1ce621f87398cf21ce611b873985421ce6410875a81471c54051c7550147028c43a467b97ea19ee275867b8ee219ee021867b96a619ee3e1867b963a19ee204867b90ba19ee292867b97fa19ee2af867b8bfa19ee101867b824e19ee3a9867b8a0e0f9a218cbf5086313ac218c7710863010c218ca91086324cc218cb5308631f0c218cb1d08632174218cbfd086308ec218c853086317f4218c07b08631aac218c12708631d1c218c237086311b4218c1d3086308543a942df91260b7e27582df843e0b7e5f582df8ffe0b7e54882df96a60b7e0cb82df963a0b7e5fe82df8bfa27320eac17d03ab15040eac28703ab152c0eac1f703ab089c0eacbf703ab1cc40eac74303ab16d40eac89303ab15240eacb4b03ab211c0eacb5103ab23ac0eac7e703ab075416fcbeb05bf2ff416fc5fd05bf13ac16fc215132d07565fe81d58bfa075659281d587ee07565fb81d5909a075644981d5903a07563ff81d585be075621f81d5888e075638a81d583aa10c61678431842a179a0eacbf503ab20740eac75303ab1d6c0eac1d508630b44218c95708631e94218c79f08631024218c52508630d2c218c8530863080c218c13d086308dc218c2b70863063c39c42df97fa0b7e1fb82df909a0b7e0ab82df802a0b7e16f8431806610c64bc84318eb610c60e884318bee10c6150843180b210c6287843181ee0262113c74117ed07de0be81f78b6a07de2a081f7850207de14281f7850e07de4ea81f797c607de18c81f7912607de0fb82278922089e3e7822791d6089e5fe822783ee089e24882279126089e4eb82278fce089e4e982278696089e07c82278b52089e3378227923e089e218822789d6089e3fb822780f6091a0fbc89303ef1c7c0fbc10103ef070c0fbcbe103ef010c0fbc77103ef275c0fbc9d303ef0d2c0fbc19703ef1f240fbc0f903ef16a40fbca8503ef2a440fbc40903ef19ec0fbc7f703ef10c40fbc1f7044f089c4ecc91f09b1275e40485a893ab1cec5fb49d39196274e45a82ea93a313ac093497981ce25e604e8978939f2d4c4e7c8630f8d03ee07d83e6939b204c4e6c809139b049c4e6c243139b086423649cb904e214a44fc101113f1c7c44fc04b113f010c44fc89f17c1231e08388c78576231e248857c90ef1c5443bc8c710ed215e426885790ae0402475cb1d11d72efc5a8430f861e23ae18388eb97d223ae4758bfc939320ec2f340c1818227264318be8938f00fc0804539896e14e62018539897a14e24e2c401066d25ce03e897293872b045c640fb80a603ea4e0c89d13832f9c4e0c7710e6526fe5e98b84937b143c3ed4461910e11824ddc491020d0fe640483f9913a0d2a1fac03f07eb012c1fac3f517e50f561fc83d4899f01f426749b98096041204dc46d0137179c04dc09b0be116562ca8bfc89cb13944dcc46d1373317429b47378e5e1cde6438736936f0bb44dbc13109c1256e3008bfc92370bac48dc0eb05d91a7e7c8869f92363e3a2f7c16d0d3d0c165f5830583be0c165b183048177067c26740a597c6029605d80a59186029622180a5814a2392219c0e1086717bc219c43312b70224080491d82b6247616f823e886717bc44a414b97fa052e5f4814b8fbe052e58e814b829610ca3d9c6570ccd1e863d987a0921708242194877845221de38a887781ae1f7a081c0ab02072134081c02d10ed00a65f480298e2a00a60818029909a00a601482ba8cf719d433d48c7818a1f7a44ac10b112b02644bc45ef807e11f602187be811717bc045c5f10117159c045447b88f6225214bc47d052d225623e909080330064727473d8032393203fc07f12391cd66ba87359aee1cd6487873585a22fa2135c26b0e6b095c39a417d82ee05f65f1817d8e7a05f60be8bec911b27b444a468b911a2ff2060c3f70d150046060801082ab05545f147eb81ea1faa2c9c5ff0b2519ee33d8be28ef302ac3bc43f387e62f9a279c4f317cd227e449890a832f012c0cb4891959e2242329c653118d1fd64fc87f48163))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c22746f7867e1bde381870a8cc31c0c33046178e06185a0e5c7030395013e1a3804f9112013e19f804e84ff0d1c13fc88904fd18561a38615911218522ccc8890b31037e44480de877b1c0c1de43a591120e92160c88905810ad644482b480170cfc0054691867e1a461a3869191121a4234dc33f0d350a0e1a3828391120a0a09bc347026f222409b42f9867e0be21b7c34706df22241b7438191120e061a3838084fb0d1c13ec88904f91af619f86bc81fb222407ec34701f90db61a3836c834b069437bc3470ded1bd61a386f5834a1bd24e6c3471d5d272e19f8f6a93771c0c7f340198032399a03fc07f1c65266600c8e68932f0d1c759498f868e3ada4c6c33f1ed925f619f8f6e92df1c0c7f4496d8e063faa4b1c07f1c61250e2a0874a8c932fdc324c9af0c9124b67cd892d9efe21ee7db887a8fe736a43f9c7e50fe517fe2ff8bfc8b1f071c2c747d589961f565f687d582ea0cd2376c98912f919260f186498dba19921d8c7d517d9052e5f4814b910e052a199c70306673e24199cf8506673e84199cfb506671b9c199c2f306671bb4199c64906673fa4199c69f06650ea61d883a9875224b61e18068923f095c48acbe7122b02ac14947b7940626a233fc25705f9134e3db82bc8577280c26941538156054e5f5815384ae054e15e81538576054e48b81538cfe054e06d81538246054a47fcbf711ff410c47fc8790d0d07660ec8e2491d705f4475c74111d70c6c05248b59efe21ee7cb868689cb180427246878e061a1a3e8c07d047d1dfe0cf84ce87231dfc1c8473d80fe1cf6444873d868e1cf619f873d8e061cf6718873d9c921cf6731873d8c4a1cf6759873d9d9a1cf634e873d89121cf6245873d92d21cf6716873d9c8a1cf672f873d8c361cf6757873d9d921cf634c873d87661cf6365873d9eda1cf65f5873d9e061cf63f2873d8d7e1cf605a873d8d921cf615a873d9ed61cf6349873d9f0a1cf6368873d9f361cf61b6873d9f6e1cf636f873d85e61cf61cd873d85f21cf67cb86879f66263a2fccbeb0bf309842a3cbeb0a8f046427040dd81ba2fa2246c8ff17e5069600c81a5891a06960d2854797d6151e34385478fa239ba0d2c019034b20b4246401980fe006600c81a59c6206962a381a597d2069639e81a5834a38ea2a3c07f0a8f00642a3ce310b490d1e2a3834793322f9a19fc5f9067f2fcc19fc33f068f0d1c5fa448d9cce123241ac83510f5227e11d889f847e227e028839289f7109c27dc4fb171101fe03f888982fa37aa405c4891017122c405c39f10173704405c7e50169201e5f388078ed2107a1b3c70306cf2f9c1b3c54706cf3afc1b3ce5f06cf0dec1b3ceb306cf3b341b3c69d06cf1b0c1b3c6cb06cf3db41b3c64906cf3dac1b3c6c906cf1afc1b3c6d106cf1a641b3c37712290d1e1b38347868e2f8203cc07917c1200673188019cca200672b88019c8a20063ec880191ea38b2394c4b70e532a6444541c597ea07167de81c5838a1ca22c7c1ad046d082e112820b8416163a25dcbe109771dc425d47fba0661fee21a90348fe71c1c5f541ed83da1f0a3d0c37b0f4320b472f479f8de21e7e1dd879fa09625b21f8ca9d07e3202c1f8c76907e11ce60cc873983661ce6124873988da1ce624b8536869f24b41a747298e061ca617c87299fd61ca67ce87298c221ca67d887299f5a1ca637187298dc225ba381cfe30e070f547f046e9934e2fca372c943049519ee3ba87c68ce32b0c338cad70ce31024338c9630ce326343e4451b8a822e02197c25f065d126e257849b89de1fca248cbf709232f24332442d97c610b6057842c8863221c475441d882e107622187fa84072e04101c203170d0d0e3b883438d56272a1a0c89d0f410cce7bf83338dc60cce7ce8fb085f719c420e42bf97a62e0215cc1d30e8d09365f6824d849a0ae619982b997d20ae617b82b985722ff202bc17d00af015c3c2417b82f6100a15ccbbd0a350a1e5e4828794122d2a113c17d044f1b94113c0430681015e02b822797b62fda051cbe901470afc051cc4f0571015e4d980578a82015e11380579352015e5f980579126015e5a5805782fa015e5a8805787ee015e3e78057908e015e051805797d2015e2da80578502015e14280578a96015e14380578a92015e17d8057857a015e15d80578ffa015e54c805797c6015e02b834386960d0e33f83438e2a0d0e4688343887e0d0a02bc00f00af13ac02bcbe300af275c02bc80900af015c218c053086308ec218c127086314d4218c067086301bc218c5bb08630f14218c80102ad0bee5f182fb89d60bee44982fb85f610c64eb8431901210c602c8431847610c6033843180de10c62488431909a10c6218849b854e201a248cbf70e8110c6426843197c610c65488431909610c638a84318bca10c633c8431887e10c61e2843197d610c615084318c8e10c63ff84318eb610c62fe84318eb210c6412843197fa10c65b4840285f72f8c17dca9905f722d417dc34b05f70bec218c4b308632fdc218c3d308630f14218c74108632134218c71508631794218c43f00290d4e01082368687055c1a1c97913290aae1e28bfe844f089c155c28705571244155c17d0557041c155ca0917ed089e051822797d2089e44982278502089e2a58227850e089e1a9822782fa089e15382278556) (ReplayFast.packedGroup 6 0x192c0e5483789161c2a2e9d0330ba740d42e9c7fb0ba717642e9c5d3106f09cc41b4a2b8c9628ae13987fa8d6f122435b4329865228ae07c82be94532b3415f4a27848a289e16a815c88af115c0ad4a1d9376287209ec13d144f05243ad4a258e7e28965178618920f2ff4483c261120f0b0c483c4c713291b8e5fa86e395ba241a0f8c6d103e31b8c3f940978a1a025e468809785d2025e2698097810a025e069809783e2025e48b8097812e041250fc147090521ce5fe8873826621ca50ec96f143b25b44af456997d615a6186856989c215a62a38569824615a20e5c0ef0397072c124448d814e1232018c0310a8d286e10882548dc71b8c1cd4a198f560cca50bcbed142f224c1a548b99aea175e6bb85d781ae175a0e4c74b03932d4c0e4c81f03911e36244878d89161e36385878d9c5a1e36722878d9cbe1e3634b878d9cae1e36349878d91721e3615a878d9b5202d20b2cbeb02cb2d740b2cb1902cb23440b2c24b02cb05943c64079815e01e63ba8079990601e2477c8ed11df0d64477c2a911dd28564da8a1591b628560ad8a1597ea2856566868483572ff40d5c1e30355284e4268a1381862202508c73d0de5283e3558be0941b1c6c506cb87141b109c503c58f140f1044503c3d5092112062408a0785fe281e0578a078cca281e4d38a0797ea281e21e8a078886281e46d8a07917e281e4e38a07915e2faa2adc3e3169506ae5fe81ab8ab606ae3ab81ab96b606ae59582368043248c010c02103571cbc0d5c1ab046d281601b8a05819a042a015c84d005700ac4404a018aa228062ea874a938f10544e3c41909d100fe4e3803f807e280620c889489c708a4271cbeb09c713a4271c2ff09c702bc271c2e909c7138c500c2611403180c500c74b140300fc500cc8317c127f629b89fb884e0afa4f3c9e7046d01a628880698a1e01a22ebcd750baf35dc2ebc8bd0baf25ac2eb49898c96262600187fa84d32fac134c30d04d11ace3dc86b3807e1aca380c71906311b8e1b686de8d6f122c35bc39f0d6f370c35bc70101691ace4358be08d5f1b8c4b746a5856a1a4a192ca87064b19b43df42ff815e0bfe35782ff85fe0c965fa83258d660c965f0832580ee0c964fd8325864a1a9622386a582ea1342192c9fd064b322c192c6b7064b1a94192ca01064b0c944c4cbfd13132624502c237140b2d6c5c3432593fa0c96500832599160c964fd83258d4a0c9635b832597ee0c96504832596a20c961928a058c0a281638d8a05970e28162138a058b1e281625f849094032f245fb49fb97da27ea4fec9fd14032fdc500c60f13ff05f44ffc741065527f65f689fd8e822fda497c92f17d527ee3a08bf693eb2d6c5c548f78f7e23de3e488f782d623da4f3cb5b170d0e665f6874081df3efc077cbf501df03bc1ccc39913cf14644f349f38e822fb2235cbed08d72ee4235496992d21a1a134cbeb04d309a417449f180ae1d2a4f7c1cf06650bfe5fb82ff85fe27be0be89ef8e821e1244cc9cd113322644e5426984d208a24f5cf8913d73e144f5cf9f0fe527a65fb874093cf0ccc37944dd80ea13723f9c2f90fe73e743f9c6110fe73edc3f9c2f30d0d09d66d3827590f609d63f9827493cb1fcc11b47cb800e09221b3c07506cf0d9c3e549e38dc226ea4f0c5dd13c307f44ab49df96ca1eea3ecce5f0fb31a5c3ecce570fb339543ecc6930fb31f6447a49dd8d3a277635089dd9db6277676489dd8b4a27764e689dd8d26277634b861a93b71b2c4c649d99cae27663ff8e5493ab2f2421b49d39796274e22d89d39046100a43dcda910f7046c6d346f78dee21ee17c887b8d3e21ee7ce887a935f186c4e649699f2e25a64e58f7e83f307e439548898ebe1e323eacbb90fab2d745c347cb8a7a1282381c6c913951bb662885f68dbb0f9c36ec6490dbb066c122464987ce1926124864989b608fa17fcbf705ff2f2417f442b8222056a19fcebf067f122419fc48b067f1c2c19fc07f067f392419fc999067f38b419fce45067f399419fc37f067f263c19fced1067f069419fc6ad067f0edc19fc6bd067f2fac19fcf03067f1f9419fc82d067f1b1419fc0b5067f1b3419fc2b5067f25f419fc693067f1bf419f43878d2e0e1e30d8387939a0e1e76483878d320e1e1d983878d960e1e4c6838786660e1e4e583878d920e1e35f838787460e1e78083878dbe0e1e41683878da20db217fc6a505ff1adc17fcc8b05ff0bfc1c3c42b070f2fdc1c3c3870c932824324c71b0c932e1c324c3250c932d44324c4b70c93163c324c6650c930f5409643878c920e1e0be83868db710240de464997ee1d022e8c4270ba32b742e8c5370ba31744256c075047510ae5fb842b979210ae21584ad97ee12b65c384ad8e8212b65f684ad8c0a12b63768bfc88572fdc215c60f08572fb43a04367836e08ea1a3c8a70e950c6620487ca85ff2fdc17fcbd505ff10ac17fcbf705ff26bc17fc7d505ff322c17fc6af05ff1adc17fc6a505ff02bc17fc64905ff2ff417fc30705ff0c6417fc2f705ff0bfc1a3cbeb068f2fa41a3c81d068f05f41a3c6dd068f1b6c1a3c15b068f17741a3c665068f06b41a3c237068f1c1c1a3c1c709590c665f68318867f0cfc1b341c5867e0712009c70300270cfc009c88900270d1c0094611867e1842385c88912d11bee38186fa889f)) (q (ReplayFast.packedGroup 6 0x1b1c09fc6bd027f370c09fc0af027f2ff409fcd8f027f243c09fc84b027f1adc09fc84d027f1c2c09fc0c3027f031c09fce2d027f391409fce5f027f186c09fc9cd027f3b3c09fc6b1027f1b1409fc6cd027f25f409fc6fd027f21bc09fcb87027f0fdc09fc95f027f04fc12acec104ab0ad412acec904ab1a4c12ac9dd04ab1b4412ac6c304ab0db412ac6cb04ab1dec12ac98d04ab1afc12acf8904ab1b2412acf9f04ab272c12ac6eb04ab3e1412acf9b04ab3edc12ac6e704ab26a412acedb04ab0a9412ac2b104ab0ab412ac91504ab0bf412ac1bb04ab08a412ac46304ab024412ac10104ab134412ac01504ab03dc12ac22b04a926a67cd89a99e0226a65f589a98d6e26a638589a99c5a26a672289a99cbe26a630d89a9939a26a676489a9827e26a615a89a98d2626a636889a986da26a63bd89a98d7e26a636489a9939626a600c89a98c4e26a64c789a98dea26a64b189a99c9226a673189a98c4a26a64cb89a99da626a636389a98d7a26a676789a98d6226a636289a98d9a26a64be89a98dfa26a636f89a9809e26a61cd89a983ce26a651587f2932b06c4256495f8d82257e355858e8f172ff43c5c6050f172fb43c5c6010f1722745a54637820218de02187c287232ff41c8c0b30c6d04de1e4813789de14d2027c96d009f013c09bc13707233e641c8cfb307230f1c1c8c3910f1725bc3c5c9bb12bd1bee7c486fb9f0a1bee7d08a2e8c6f181431bcbed11f913ee5fe84fb8c0a13ee5f684fb8c0213ee4d48bf285c72274171cbe705c7116c171c95105c712dc171cbf305c72224171c40305c7274c171cb6305c72fd4171c3c905c713ec20840b397d602ce5fe80b38c0a02ce5f680b38c0202ce44e80b397ee02ce05780b3871602ce0bb80b3869602ce28680b3919602ce5f480b381660b8e3db82e390de0b8e5f982e387ee0b8e0dd8a1285b70b6c171c2e3132902ce5fe80b38c0a02ce5f680b38bfa02ce5fb80b3857e02ce05780b397d602ce5fe80b38c6a02ce2fe80b38c0a02ce5f680b38c0202ce44e80b382ee02ce5fb80b3871602ce1a580b3919602ce5f480b38c6e02ce54280b3952202ce54f80b397e602ce71d80b381661bee5f386fb90961bee42686fb9e721bee76d86fb9e021bee76086fb834a1bee37c86fb8d7a1bee7c886fb9b1e1bee48786fb8d6e1bee38586fb80fe1bee72486fb93321bee4ec86fb9cc61bee1bf86fb931e1bee76886fb8d5a1bee36286fb8d9a1bee4be86fb8dfa1bee06186fb8a1a1bee6e186fb890a1bee2df86fba17e1bee85886fb8e121bee4ae86fba0861bee07486fb9cde1bee31286fb932e1bee76686fb8d3a1bee36186fb8d961bee4c686fb9f121bee7cf86fb90de1bee5c386fb84061bee1fb86fb915a1bee20186fb91ea1bee0dd86fb9b521bee3c686fb88c61bee30d86fb8e3e1bee4e686fb8c461bee76486fb809e1bee13f86fb8d321bee35f86fb8d921bee4e586fb9f0a1bee09b86fb9f361bee30886fb9f6e1bee7d986fb878e1bee1c886fb85e61bee1e58a1c867b010419e40e9818603a621380e995ba03a65fa80e9918603a61e480e980fa03a60ac80e9874e03a61d580e9867203a607487148c6f2ff431bc6050c6f2fb431bc6010c6f22745a541bb81ce06ee4ca81bb81d606ee06d815681672ff4059c60501672fb4059c60101672274059c7e701672fac059c5fd0167116c059ca8501672764059c86f01672fdc059c95101673e44059cbf3016718dc059c1e5016723d4059cbfd016718d4059c60501673ce4059cf0101672fb4059cbeb016717f4059c60101672274059c34b0167232c059cedb0167363c059cbe90167243c059c6b701671c2c059c07f01673924059c9990167398c059c37f0167263c059ce2d01673914059ce5f01670dec059c99701673b4c059c6ad01671b14059c6cd016725f4059c889016702bc059c17701672134059c0c301671bd4059c6f901671af4059c3f701672334059c50d01672fdc059c38b0167370c059c74301671cc4059c485016716fc059d0bf016742c4059c70901672574059d04301672e1c059c4f901672d94059c8ad01672654059cda9016702d4059c2b501671a4c059c6d101670ddc059c9cd01673b3c059c69d01671b0c059c6cb01672634059c0e701671c54059c463016702cc0ddc273037704040ddcbe10377188c0ddc65f03771aac0ddc0fd03771e2c0ddc7890377174c0ddc23703773b2c0ddc2bd037706ec37dc6990df70a0437dcf770df71afc37dc41d0df71b2437dcbf50df73ef437dc9cb0df7073c37d40e7817a039e07381568c6f227431bc45b0c6f080c201463597fa18d631a86378c0a2fb231acbf70c6b28cc31aca370c6b227431ac1770c6b0bec31ac0af0c6b280c31acbf30c6b290431ac1010c6b010c31ac0410c6b199c31acbe10c6b1dd431ac76b0c6b18d431bc6371473187451cc4cf0e4128de5fe8a37946e28e63028bec946f2ff451bc601146d19463288be8946f2a6451bc89d169528ce0be8a33946628de0578a3787c62fda519cbfd146718045194a35882a22fa519cbfd14671814519ca9914672fb4519c89d169528c65ae8b8c945f2fd4517c41d03951a0e56686838d0628be5fa8a2f85aa236a516cbe7145b24fc47d464b863623920e5cfbf03971bac0e5c51903971bcc0e5cbf50397) (q (ReplayFast.packedGroup 6 0x2fb409ec255027b202409ece6f027b280c09ecf91027b2fcc09ec2fb027b2fac09ec89d027b3ce409ecf01027b363c09ec4f7027b05f409ec713027b28f409ec1c3027b370c09ed035027b38ec09ecb53027b0e2409ec391027b0afc09ec203027b04ec09ec147027b079c09ec13d04332f8410cc427043335dc10cc48304330b0410cc6ab04331adc10cc0df04333b0410cc70b0433069410cc07f04330e9410cce490433391410cc9990433399410cc6970433189c10cc6250433186c10cc98f0433265c10cc9cd04333b4410ccecd04333b2410cc6c704331ac410cc9dd04331af410cc6c504331b0c10cc6cd04331b2c10cc97d0433263410cc6fd04333e2410ccf9f0433205c10cced904331f2c10cc1990433086412148179d82205e71d88179b1e205e057881789e6205e113881783ee205e3e588179db6205e152881790da205e42487c28f97037c3e5c6990f971afc3e5c6c90f97272c3e5cf850f973e6c3e5c7f30f973edc3e5c39b0f970bcc3e5c6df0f971a1c3e5c36d0f973e5c3e5c6d10f9716643e5cf7f0f9739543e5c8f50f970d943e5c2230f9513de5fe84f78c6a13de30084f78bfa13de30284f797ee13de82184f7890a13de2df84f7a17e13de85884f78e1213de4ae84f7810e13de09f84f797da13de12a84f7901213de50184f79f2213de5f984f785f613de5f584f7913a13de79c84f7a12e13de6c784f7815e13de28684f7919613de5f484f7921e13de35b84f78e1613de27b88178ca2205e1c48817828e205e0f388178722205e241881797c2205e16088178d56205e3538817873a205e4ba88179d82205e27988179b86205e06f881789f6205e71d8817833e205e4dc88178096205e25a8817922a205e14e820c89f72fac27dc6b709f71c2c27dc07f09f7232c27dcedb09f739bc27dcf0109f7392427dce6509f7189427dc69709f7265c27dc61b09f73b3427dc9cd09f71a7427dcec909f71b0c27dc69909f71b2c27dc6bf09f7263427dc6c909f7272c27dcb8109f73e1427dcf0109f739bc27dcbeb09f71adc27dc70b09f701fc27dce4909f7266427dc62709f7263c27dced109f71ab427dc6c509f71b3427dc97d09f73e2427dcf9f09f71bd427dc6f909f71af427dc6fd09f7109c27dc4fb102f001c40bcad5102f1a3c40bc1cb102f2fd440bc339102f110c3c5c3c9074d13ee73784fb9f3613ee7db84fb879613ee78084fb97d613ee35b84fb8e1613ee03f84fb9c9213ee4cc84fb8c4e13ee4c784fb8dea13ee37c84fb8d7a13ee76884fb8d5a13ee36284fb8d9a13ee4be84fb8dfa13ee17984fb970e13ee10184fb915613ee47a84fb9cae26a21e5c6e707970f2c27dc8511f610e464ca8391884e0afa1c4c96107032d945c34255940609567c8825597e6095617d825597d609565f68255913a095679c82559e0209566c78255815e09561c5825582ee09561a58255947a09566e18255838609564658255a06a095671d825597d2095676d8255921e095642582558d6e0956264825583ee095638f82558e1609565f0825580fe09567248255933209560b18255950a0956548825593b2095615f8255970e095610182559cc60956074825596ca095645682558806095647a825586fe0956737825592c209566d482558c4609561c082558f1a09564c782558c4a095635582558736095630d82558dea09564cb82559d8209564e682558df2095676982559d9a095676482558d7a095635682558d3a095634c82558d8a095636182558d7e095636682558d960956364825592fa09564c682559396095637e89ea82c705dc0b1c36902c7058c12ac7bf04ab1ddc12ac203102d04fe5f5813f815e04fe5f3813f940604fe5f9813f85f604fe0be813f970e04fe5b2813f92c204fe355813f97c204fe02081008167065c080408797fa021e302808797da021e3008087913a021e0598087810e04fe3dc8474810f2ff4043c635010f1814043cbed010f02cc043c601010f17f4043cbf7010f3ce4043cc71010f38ec043c4fb010f0e44043c713010f1cc4043c78b010f2e04043cf01010f2024043ce6f010f2a44043cbeb010f2a14043c9d9010f0064043c627010f263c043c6f5010f1e94043ce25010f258c043ce49010f398c043c625010f265c043ced3010f1b1c043c6bd010f12dc043c137010f3ef4043cbf5010f2a7c043cf91010f370c043cbfd010f2fdc043c2e3010f2274043c17d010f2044043c805010f1214043c5bf010f42fc043d0b1010f1c24043c95d010f410c043cd8f010f109c043cac1010f1044043c403010f0f54043c3c5010f1244043c995010f2f84043c623010f04fc043c389010f2fa4043ced9010f122c043c82f010f1ab4043c70b010f1d44043c0dd010f1b14043ce2d010f04ec043cb87010f1b34043ce45010f163c043c95f010f25f4043ce5f010f09cc043cec1010f1bf4043c61b010f3b34043c9cd010f1a74043cec9010f1b0c043c699010f1b2c043c6bf010f2634043c6c9010f3e24043c9cb010f3e7c043cf85010f1bac043cf9b010f3edc043c6e7010f0314043cd75010f26a4043c04f010f021c43d40c58dae03160628255839e09565158332827f3c0409fce6f027f2fac09fc9d9027f006409fc627027f263c09fc6f5027f258c09fce49027f398c09fc625027f265c09fced3027f) (ReplayFast.packedGroup 6 0x118c053c3c9014f0424053c385014f0e0c053c0a7131509a678182699c7609a654882699f2209a644e826982ee09a6057826985c609a613482be85c705dc17144e39c76138e7c884e382ee138e5c084e38f92138e13484e380860862241c0af09072fa4241c257090719fc241c84901810cfe5f9833f8a1a0cfe44e833f82ee0cfe057833f867e120e50984838386120e5f484838826120e20b84839196120e4d284e2867f211419fcbf3067f143419fc89d067f05dc19fc0af067f0cfc241c28109070304241c8cb0907218c241c7c90907010c241c10109070264241c08d09070ba41acc4f9170d03061fb80c18ca2030648b80c188c603062a680c182020306060835980861f2219fc019067f1f9419fc767067f370c19fc48b067f1c2c19fc07f067f38ec19fce49067f398c19fc37f067f263c19fc6f5067f02bc19fc89d067f05dc19fc845067f2e0419fc427067f0fdc19fcf91067f2fcc19fc50d067f363c19fc33f06b316941acc86906b323541acc8cb06b3219c1acc86306b338b41acced906b33c0c1accd7706b31f241acce4506b31be41acc0b506b3010c1acc7a106b3397c1acc6bd06b30ad41acc21906b3265c1acc69306b32fd41accfbd06b33b4c1acc6d106b327541acc6ad06b30ddc1acce6f06b31b141acc9cd06b30db41acc6cd06b33b3c1accecb06b325f41acc69d06b31a641acc6fd06b31b0c1acc6bf06b31b2c1acc6c906b326341acc9cb06b30d541acc6ab06b31b041acc64d06b31fec4f7435597c20d560d8835580ea08ea19fcbe9067f095c19fc2bd067f194419fc917067f118c19fc41d067f040419fcbf5067f010c19fcac10aad0b8e05782e384320b8e02182e391e61f22154cf03055319fc154cbe905531694154ce3b05532a7c154cf9105532a14154c4b7055302bc154c26905530864154c043055323cc3e442698fca09a63b382699b8609a624582698e1609a671682699c8a09a641682699cbe09a633f82699db209a603f82699c9609a64cc82699cca09a61bf8269931e09a63d08269932e09a676982698d5a09a636282698d9a09a64be82699d8209a676682698d3a09a636182698d9609a64c682699f1209a67cf8269834a09a637c82698d7a09a6367826997d209a66c7826997ea09a67de826995ba09a656082698dd609a67378269849609a630d8269939a09a676482698d3209a635f82698d9209a64e582699f0a09a67cd82699f6e09a61e5826984a209a63118269809e09566ba82559aee095645e80c484a306c4128c1c9051508665f982198792086620e821991ca086620982198a6604220e4c0750393056c0e4c2d5048906265fe81898c0e06263008189913a062654c8b4a830f2b340c3c833030f01dc5fa413d85f604f644e813d84ae04f6424813d8992199a03bc7c700ef20f403bc7c100ef1dd403bcbe100ef010c03bc07709f9021e44e808797fa021e3038087890a021e2df80878026021e6c78087815e021e5f38087810e04f60c6813d85f604f6501813d93da04f65f9813d9f2204f6300813d8bfa04f6302813d98e204f6858813da17e04f679c813da08604f6384813d827a061e40981879012061e4ae8187857e061e5c381878406061e21381878372061e32e81878e96061e4b081878712061e3fd81878baa061e002818783a6061e7d4818791fa061e0be81878e46061e6e181878312061e47a8187830e072625b81c99672072620181c98f72072609b81c9903607261ec81c99c7607267de81c99db60726487833e830f2f9c0c3c74b030f19740c3c331030f07240c34189884e0626003818995aa0626347818997ea062611f81898ff20f9a0c3cbe9030f04040c3ca13030f010c0c3c7c3030f05ac0c3c1fd030f0d540c3c251030f1dbc41c413d97ce04f6501813d97e604f617d813d913a04f60bb813d840604f609e8187880604fe3af813f8e9604fe09f8100827b2f9c09ec1970201021e44e808797fa021e30380878026021e30080878bfa021e302808798e2021e24e808792a2021e21c808790de021e3e780879532021e5f98087810e04f63d7813d8cba04f6171813d826e04f65fa813d857e04f65c3813d958204f6506813d89f204f6201813d830e04f60c4813d903604f6128813d86b204f61548b30810f2f9c043c86f010f0fdc043c89d010f2544043cbf3010f1274043cbfd010f02bc043c985010f05dc043c34b010f0e2c043c13d010f06ec043cb87010f080c043c4f9010f100c043c81b010f1d7c043cbe9010f1d2c043c087027f05ac32f413d91622e1a043c101010f104c043c41704d1004e780801397d6004e5fe80139b1e004e24280138b7e004e31a80138c02004e2fe80138c0a004e6388013a162004e85f801397da004e79c801397ee004e82180138e12004e4ae8013810e004e501801397e6004e7c88013827e004e12a80139012004e7378013827a004e25b80138f5e004e54280139522004e3dc80138f6a004e09b801393b2004e71d80138712004e1c8801397ea004e7de8013828e004e0f3801397c2004e15f801389da004e24180138d56004e35380139f52004e76080139b86004e0098219a06a28f209ecbfd027b18d409ec601027b17f409ec605027b2fdc09ed043027b121409ec5bf027b42fc09ed0b1027b1c2409ec95d027b021c09ec13f027b)))) (q (q (ReplayFast.packedGroup 6 0xbac000c71f00030124000c19700030b8c000c11d00030494000c2110003087c000cbe100032a44000cb390003100c000c32d00031794000c789000305b4000c8ef000323b4000c0010433074c10cc8f10433300410cc76d0433093c10cc66915c506264228189815e06260bb818987c60626501818997e6062621b818995ae06265fa818991b606260918189831208665f4821988120866387821985c6086625b821989ee08620c4c43703132fd40c4c0af031305dc0c4ca0303132fcc0c4c84b031301f405240f597fa03d630380f58c0203d644e80f5831203d612a80f4807b05cc01e40c59aea03166bb80c5917a031636a80c48587095c161c30d05870b0c48a42558f722d2a07ac18901eb202407ace6f01eb2ff407ac60701eb004c07ac82d01eb006407ac62701eb263c07ac6f501eb121407ac5bf01eb17f407ad0bf01eb180407ad0b101eb1c2407ac81301eb257407ac81101eb201407ad04301eb181407acf3901eb31c407ac08701eb227407ac7e501eb1d9c07acd8f01eb02bc07ace3b01eb2d2c07ac7b701eb10e407ac86f01eb1f3c07aca9101eb1ebc07ac7a501eb2fcc07acf9101eb04dc07ac3f701eb389407ac39101eb2fd407acfbd01eb258c07acbe101eb0afc07acb8701eb392407ac20301eb109c07ac4f901eb398c07ac24b01eb14d407ac62501eb188c07ac3d501eb0f4c07ac3c501eb26cc07ac99701eb121c07ac49101eb370c07aced301eb0e7c07ac2b501eb05f407ac73101eb257c07ac70b01eb0e7407ac69301eb3b0407ace4501eb1a5c07ac6d101eb3b3407ac61b01eb0db407ac6b101eb277407ac9cd01eb3b2c07ac77b01eb0edc07ac3b501eb0ecc07ac6bd01eb1b3407ac6cb01eb25f407ac98d01eb1bf407ac0f504ab0c4412acf0304ab1afc12ac6c904ab272c12ac3bf04ab3b6412ac25500610efe12b83bf861a0efe27083bf85d60efe4a083bf823a0efe10885e4862302bc188c8bb062322dc188c91d06231cfc188c07b062318ac188c6190307060c3a340f597fa03d65f480f581ea0c46186831191760c4645b8311944a17b2161c22d05d5036602580d988fe036612f80d9833e036634480d997fa036663880d988ae036608180d9909a036604c80d980de036604080d98376036607380d9801e036640680d98622036618980d9858603665ff80d981b20efe2d683bf878a0efe1df848389ce120e26d848386c609221afc3f706bf2ff41afc0af06bf095c1afc30d06bf21b41afc84d06bf21241afc1bb06bf030c1afc7c906bf118c1afc043020100c67818031834a00c600c80318c4e00c64c780319da200c636380318d7a00c63b38031891600c6385803180fe00c672480319cc600c63128031932e00c676680318d6200c636280318d9a00c64be80318dfa00c671680319c8a00c672f80318c3600c64e680319d9200c635080318d8600c63658031931a00c67c480319f3e00c634c80318d7e00c63648031939600c67c280319f3600c67db803185e600c61e580318e7a00c619f8031809e00c68198031831600c61af80318bb200c62e78031806228aa07ac82d01eb3b0407acdc301eb1f9407acbfd01eb363c07ac0af01eb2fa407acedb01eb095c07ac90f01eb0c3407ac67f01eb212c07ac91501eb02c407ac65101eb06ec07ac22901eb03d4241c2730907116419f43559aea0d566bb8355917a0d564b583558bae0d5636c835594560d5611b8355883a0d565fa83559f7a286219fcf03067f069419fc019067f189c19fc98f067f3b4419fc6c7067f1af419fc767067f122c19fc70b067f01fc19fce49067f398c19fc625067f265c19fcecd067f1ac419fc6c5067f1b3419fc97d067f1a7419fc6c3067f1b2c19fc98d067f3e2419fc6cf067f38b419fce45067f397c19fc61b067f273419fcec9067f1a6419fc6bf067f1b2419fc9cb067f3e1419fcfa1067f3e6c19fcfb7067f0bcc19fc3cb067f1cf419fc04f067f287c3fd42698a4a157a0c4cbfd0313181c0c4c485031316fc0c4c5fd031342fc0c4c601031342c40c4c70903130624134c95d04d3410c134c60504d33ce4134c01304d3021c134c89d04d302bc134c17704d30d2c134c38b04d31434134c16104d31d0c134cb4b04d31edc134c43904d321bc134c7cf04d32a44134cbf304d30fdc134c82d04d306ec134c33f04d309a41aac10308fd09a65488269905a09a619f82699d8209a60d28269803209a67c8826997e609a63f282698ece09a66e18269891609a6385826980fe09a62868269913a09a60bb82699b1e09a605782699c7609a672482699cc609a61bf8269931e09a67688269890609a62d2826990d209a646a8269919609a6433826990c609a671682699db209a678182699aee09a672282698d5a09a637c8269816a09a63d082699cbe09a636282698d7a09a615a8269932e09a636682698d2609a6766826992fa09a636882698d3a09a637e826986ee09a63618269939a09a636582699d9209a64c682698d3209a67c482698d7e09a67cf82698d9209a64e582699f0a09a67cd82699f6e09a61e5826985e609a6134835585c60d5627b835597ea0d564ea8355857e0d56737835584060d562138355809e0d56125835586aa13f631184fd8ec213f631987c889ef236c27bc119014d0b8e32f82e38406100a053cbf3014f) (ReplayFast.packedGroup 6 0xf603a803d8d1200f6122803d842200f6043803d802600f6291803d8a4e00f6273803d870a00f636e803d807a0d8a043c16f085500c62cf82ea802706c4256400181ea0006501800197e600065fe8001a08600062fe800198e2000630280018c0200063038001802600060438001913a00060578001800200c64098031901200c64028031902200c67378031827a00c65fa80319f7a00c615f8031872200c62138031849e00c671d80318062051e6e1871280632ff4018c5fd00632b54018c6070063080c018c8f500632f84018cb87006313e4018c013006320b4018c485006316fc018d0bf00631804018d0b100631c24018c95d0063280c018cf9100630634018d04300631814018cf3900631f94018c14700630754018c4090063092c018c62300631d84018c16100630864018cec10061093e501824f97e6093e17d824f87c6093e0cf824f9372093e25a824f8096093e2d6824f82e6093e0b7824f8d12093e29a824f841a093e108824f878a093e0078bfe80633c0c018cbfd0063181c018c013006320b4018c0190063189c018c98f0063258c018c7e500631d9c018c48b00631c2c018ce2d0063392c018ce6300631894018c99700633b4c018c6f50063363c018c6230063121c018c2b500631a4c018ce470063397c018c61b00632734018cecf00631ac4018c3b700631af4018cec900631a84018c3b500631b34018c97d00631bf4018cbe100631d84018c6d100630db4018c77b00630ecc018c6cb00632634018cf8900633e7c018c6bf00631b24018c9cb00633e14018c0c500631854018c031049f0e6c127ced9049f1fcc127c257049f0c34127c7fb049f249417542198712061e45d839482c300640b0c62702c3263c0b0c96302c31d9c0b0c48b02c31c2c0b0ce2d02c3392c0b0ce6302c318940b0c99702c33b4c0b0c6f502c3363c0b0c48702c30ad40b0c69302c3391c0b0ce5f02c3186c0b0c9cd02c33b3c0b0c6b102c30edc0b0c6bd02c3280c0b0cf9102c306340b0c0af02c31aac0b0c96102c30e240b0c7fb02c31eac0b0cf0302c31b140b0c6cd02c325f40b0c6fd02c305840c3c019030f189c0c3c98f030f258c0c3c767030f122c0c3c70b030f38b40c3ce4b030f398c0c3c625030f265c0c3ced3030f363c0c3c487030f0ad40c3c693030f391c0c3ce5f030f186c0c3c9cd030f3b3c0c3c6b1030f1b140c3c6cd030f25f40c3c6d1030f0db40c3cecb030f1a840c3c6c3030f1b2c0c3c98d030f0ccc0c3c9cb030f1b240c3c6bf030f1a640c3c36f030f243c76c414797fa051e30381478026051e41681478032051e3138147931e051e2fe814795aa051e101814791ea051e4b181478fca051e3b381478916051e38581479c5a051e72581479cc6051e3128147932e051e769814797c2051e37a8147890a051e2df8147a17e051e3008147a162051e384814792ba051e50181479f22051e17d8147831a051e82181478c0a051e79c81479b1e051e057814797d2051e76d814784ae051e48781478d5a051e05a81479092051e1db8147856a051e35e814792ea051e34981479cbe051e30d8147939a051e76781478d3a051e1da81478d9a051e4be81478dfa051e0c381479d82051e2bd81479c76051e19f81478712051e0be8147828e08662648219947a08662768219a06a08667d48386830f3b6c0c3d043030f18140c3cf39030f17f40c3c607030f02bc0c3c6ab030f25840c3c389030f174c0c3c7ab030f3c0c0c3c6c3030f1b2c0c3c98d030f0ccc0c3c9cb030f1b240c3c6bf030f1a640c3cecb030f0db40c3c6d102c338ec0b0c3e302f904f6277813c829304ec0a4c1490e9904f6267813d80fa04f63fc813d836604f60cc86488003280c000cf9100032fcc000c2fb00031214000c5bf000342fc000d0b100031c24000cf3900032274000cbfd000302bc000c17700030d2c000c38b00030f8c000c50d00030584000ca3d00031d0c000d03500030afc000cb870003080c000c4f9000322c4000c001027b3b0409ec13d030f39bc0c3c82d030f08640c3c187049f2a44127c403049f1024127c65f0201061e78181879c76061e3f281878ece061e6e181878916061e385818780fe061e72481879332061e3138187931e061e76881879cc6061e3128187932e061e76681878d62061e36281878d9a061e4be81878b4a061e71681879c8a061e72f81878c36061e4e681879d92061e35081878d86061e3658187931a061e7c481879f3e061e0d281878d8e061e35e81878dfa061e5fe81879b1e061e057818796a6061e0c3824f90ce093e1af824f92ba093e6bb824f9db21cf210ccbe90433095c10cc67f043315a410cc91504330bac0c4c091031308ac268413d970e04f6458813d89f204f6101813d857e04f6286813d913a04f60bb813d815e04f6282813d886e04f656b813d92ba04f65fa813d91b604f6091813d823204f609e818991aa06263388189881206263ee8189855206260218189896e029a09ecbe9027b095c09ec915027b08bc1754001815e000644e800182ee00061f1800185f60006422800183120006000813d939e04f6548813d899218ea000c8b1000313e4000c42700031434000c0af00032274000c17700030f8c000ca0300032fcc000c2fb00032fa4000c257000304f4000c1010003231c000c4e10003)) (q (ReplayFast.packedGroup 6 0xc04035c00100d701ac0bdcbe902f72c740bdcbb302f704d40bdc89702f723640bdc87102f720540bd406b800201ae5d9806b826601ae035818d880206360ba818d866a06365fb818d80d60636307818d826a0636035818d800206365d9818d82660636200818d82ea063644b818d815e06363db818d97e60636425818d86520636457818d970e063638d818d89f206365ad818d884e06360dc818d8cba06363a5818d832206362ea818d84e60ba2035c13500d7225c035c00100d72ecc035cbed00d701ac0c6cbe9031b2c740c6c8d9031b0f640c6c815031b2fdc0bdc89702f72e1c0bdc20302f72d6c0bdc40302f725845ab406b80d605f20b4c11d02d3086c176406b97ee01ae0b4806b826a01ae5f6806b912e01ae000806b976601ae099806b815e01ae0c6806b901201ae402806b902201ae5c3806b8e3601ae101806b96b601ae213806b837201ae154806b8b1601ae2c6806b8c0201ae083806b820201ae069806b808601ae157806b97e601ae020806b809201ae5f0806b8d5601ae360806b83c601ae4b0806b93ce01ae248806b963601ae47e806b8e6201ae1ea806b8eae01ae5ab806b8a6a01ae201806b8a2a01ae28b806b82f601ae2f2806b80d62fd2157c0af055f2e1c157cb5b055f225c157ca03055f0dbc157cb1b055f2e44157c481055f10b4157c2af10190aa65f682a9815e0aa638d82a9884e0aa60dc82a9970e0aa65ad82a984060aa640882a9900a0aa644b82a98f6e0aa65f982a98e620aa615483118f6a0c46201831186220e16080838580820e165f083858d560e16360819086230bec188c4170623104c188c949062313a4188c8db0623056c188cbf5062301d40bd42a988b60aa6154831185f60c464b083118e3e283a0c6c135031b2fb40c6c897031b00040c6cbb3031b04cc0c6c0af031b0ffc0c6c45f031b0d2c0c6c18d062315dc188c58d06230404188c04306230c441c2c36f070b2fcc1c2c8c5070b065c1c2c041070b2a441c2cbe1070b1dc41c2c7c9070b28041c2c2bd070b080c18b436f953e0dbe5018b5686232e4c5c3418d815e06363db818d97e606361b7818d90de06360c6831185f60c464f6831193ce0c46188810086df2e4c5c34169826a05a65f68169912e05a60008169976605a60578169953205a60b4836f8b1a0dbe083836f81860dbe069836f97ee0dbe514836f97ea0dbe461836f92e613420b4c81302d305a45fb41358c1a04d20b4c7b702d32d2c0b4cbf302d30bec05941358c1204d60008135976604d609981358b7a04d60b48135826a081633f8be6826b04d4389416997da05a644e816997d205a646c8169963a05a640a8169886205a62fe838c826b2fb409ac89d026b000409acbb3026b04d40b4cbe902d323640b4cb1d02d3117c0b4c43102d321c40b4c4c502d306340b4c40302d31e940b4cbf702d317f40b4cb5902d104d60be813597da04d62e18135913a04d60008135976604d60998135815e04d633c813582ae04d62688135823204d6092813580f604d65fb81358f6e04d65f98135942604d62318135820204d60218135808204d65f081358d5604d636081358ee204d60c8813583c604d65ad81358e8a04d65c68135840a04d60a8813597ea04d64b2813592ee04d64bd813589da04d63a181358e6204d61b78135900a04d609a83858c320e1620187c286df2fb41b7c34b06df1f241b7c8dd02690d7e425880c867f01b42f2432f836610ea196c45914210a865f382a183660a862a48470840f2f9c103c79b040f16ec2b54191846e06464b0856482cb2fdc0b2c2fb02cb106c0b2c6e90cc904ce0998165800205965f5816596ba05963048b8682672fac099c00102672d74099c13302cb18345c34133800204ce099816597d605965ae8b8682670004099cbeb02672fb4099c713026705f4099cb5d026702bc099c5c10267170c099c5fd02670544099c4d102672fdc099cbf5026701d4099cbe102670594099c133171905965f5816597da059644e81658e260596468816587f205965ae81658d82059619681659386059607a816582ca21ca0bdcbe102f725fc0bdc98302f726840bdc6190c7d04ce5f5813391a204ce0578133826605ee197817b82f606460a5819197d206462188191963a06460c6887282971edc0a5cbf302972f9c0a5c17d0297212c0a5c14b032325040c8c27303231c540c8c43f054105ee3ac817b88d205ee103817a829722740a5c17d02972f9c0a5c941029706440a5c14b067f08dc19fc263067f001419fc2fd067f152c38a432f97d60cbe468832f82660cbe5f3832f913a0cbe0be832f815e0cbe5a5832f96a60cbe0c6832f963a0cbe0a5832f97d20cbe131832f85fa0cbe2a5888c865b2fac196c8d1065b02bc196c83f065b004c196cbe1065b1b04196c6ab065b052c196cb6b065b2584196c237065b2c6c437414b913a052e0be814b97d6052e0c8814b88d2052e11b814b82960cb6383832d800a0cb60ab832d928a2502188c6ab062301045f04135826a2fd2154c429055319744b041358e8e04d631f8135826a217a12ac32f17cd08665f382198cfe08662a28219945208663258bf482c312dc0b0c043028f1234084400197fa000600081478c0a2fb2000c00117ed00c61f380318062092207aca9101eb2b5442d403d97e600f6020803d8362) (q (ReplayFast.packedGroup 6 0xebe7c283af9f360ebe7db83af87960ebe0d283af8df20ebe00583af8dfa0ebe04183af8c460ebe3cc804e83cf369c0f3c1e713c90076243801d803a0eba12fcbfd04bf2da412fcbfd04bf238c2ce4195832a097e12f8292895b27dc38842f382fa0bce39d82f390962032041c6eb01070bcc041c8511f6902060408083810612b60568880891b22f4246c237091b35d4246c6d91aed120e4b08b508903181c240cbb317f901c60388bec878f0be41e3c611078f3e741e3cfb3078f3eb41e3c3c709031b84240c96f090326ec3cf445d97da1d02038c88308b9011e038804688f32fb423cc87d08b9025e46c809688d31cf4234c33308d31eac39a409797d2025e055809791a2025e2a8809797d6025e17e8097922a025e2a580978b56025a22fc9c702b505865f98161909605865f481618ce205860b089ce885712dc0a344299f6e0f2a203c5ef08050e6617d8399940623a2000c3990003183c000c001080f101c214ca0917ed101e214840797d2101e203842b963a10ae5d9886e88530004214c2ff085302bc214cbe708530e64214c8a10853101c214cbb308531834214cbf7085310a4215cbe108571a8c215c6b508570644215c9f5085705f407c442997ce10a60d88429852610a612b842997d610a65ae8b86880f0e64203c60517f90e66000839997ee0e621ecc19907b306cc1ecc4d707b31bcc1ecc1b107b32f841eccf0307b339bc1eccbeb07b320b41ecc01907b3189c1ecc98f07b33b441ecc80b07b31c2c1ecc07f07b339241ecce6307b31f941ecc0b507b30ad41ecc39d07b325d41ecc7a107b3265c1eccecd07b31ac41ecc6c507b31b341ecc97d07b327741ecc6c307b31b2c1ecc98d07b33e241eccf9f07b306941ecc6c707b31af41ecc6fd07b30cb41ecc73d07b303d41ecc1d907b32fd41ecc4db07b308743e8432d9e060cb65f5832d905a0cb600c832d8c4e0cb64c7832d9da20cb6244832d89160cb6385832d80fe0cb63f2832d816a0cb615a832d873a0cb6725832d9cc60cb6312832d932e0cb6766832d8d620cb6362832d8d9a0cb64be832d92ea0cb64ee832d8d860cb6365832d931a0cb67c4832d9f3e0cb60d2832d8d8e0cb635e832d8dfa0cb60d9832d83320cb626b832c877f2f9c1dfc995077f109c15f438d8eea235a1c3c19f07e50e1620d8385938e0e1650a8bf286230064188c6270623263c188ced106230694188c6ad06230edc188c6bd0623258c188c7670623122c188c70b062338b4188ce4b0623398c188c6250623265c188cecd06231a74188c6c306231b2c188c98d06233e24188c6cf06233914188ce5f0623186c188c9cd06233b24188c69906231afc188c6c90623272c188cf8506230ccc188cfa106231fcc188c39b06231b7c188c36d06231b44188c69306230ad4188c0b5062335d4188cd7706231b54188c6d7039d0abe56082af95aa092a154c23f05530bac154c4270fc5054e48b81539236054e115815281b70c6c06dc4e901b7095c06dc80d01b7056c06dc0db055308ac154c7d505c904d63258135886e2fd2099c4f9026716bc5c4407380e628d2035cbed00d720241a5400180d600065f38001826600060008135976604d60ba8135826a0aa607c8b8082671c4c099c13302f9071605a81c5856a071634981c58da207161b681c59f7a07165f681c5913a071679c81c58dbe07161cd81c585f207167ce81c58c2207167db81c5879607167d981c5878e07164b681c5838a0aa64b782a9854e0aa623c82a98e4a0aa631182a993760aa602782a98dc20aa634f8690854f092c153c4030f5104ce0998bf682f70c3c0bdc8d902f706240bdc0d3118d04ce5f68133913a04ce0008133976604ce099817b80d605ee5f3817b826a05ee057817b970e05ee0bd82a78b020a9e2c682a78c020a9e33f82a7851e0a9e08382a797d20a9e13182a78aa20a9e45182a7963a0a9e203818d880a24420bdc00102f704d40bdcbb302f72fb40bdcb8702f72d6c0bdc89d02f705ec0c6cbe9031b2c740c6c8d9031b10c40c6c81512c105ee5f6817b800205ee5d9817b8f6e05ee7c8817b97e605ee858817b9e7205ee035817b9d8205ee0bd818d90120636737818d82660636416818d80320636313818d931e0636768818d834a063609a818d815e06365f3818d970e06365ae818d9e060636363818d8d7a063627c818d90f20636409818da12e06363f2818d8ece06366e1818d89160636385818d80fe063685f818d890a06366c7818d921e063633f818d84ae06362bd818d89e60636425818d816a0636426818d922a063671d818d856a06360d9818d9c9206361ce818d92ea063626b818d9cc606363d0818d932e0636766818d8d6206364ee818d8d8a0636361818d8d9a0636365818d92fa06364c6818d8dfa06367c4818d9f3e06360c4818d861a0636156818d854e0636377818d9db60636711818d8e120636379818da0861cf20c4c2eb03130624174417b97da05ee44e817b800205ee5d9817b826605ee035817b97ce05ee09a817b88be05ee1a5817b97d205ee2a8817b8cfe05ee48a817b97da05ee44e817b88be05ee5f4817b869605ee187817b815e05ee2a8817b918e05ee069817b88d605ee5c3817b89f205ee175817b85d205ee048817b84561342035c71300d72fdc035c00100d72ecc035c13500d7) (ReplayFast.packedGroup 6 0x1d9c018c48b00631c2c018c07f006338b4018ce4b0063398c018c6250063265c018cecd00631ac4018c6c500631b34018c97d00631bf4018c57700630114018cbf30063410c018cbf700631804018cc7100632f9c018c0ab0063363c018c481006338ec018ce450063397c018c61b00632734018cec900631a84018c6c300631b2c018c98d00633e24018cf9f0063020c018c0ed00632d4c018cb51006312dc018ca0b006327e4018c03d006314d4018c15300631dd4018c1b300630664018c279006305a4018c031020b0d94082cf83020b3e6c082cfb7020b041411eced9047b1a6411ec04f047b1afc11ec8bd047b1b2411ec7fb12d1041643281058ace04163e48105808604160808105820a08f60b9823d82de08f6158823d86c612520a9cf0302a73b040a9c1a502a739bc0a9cbeb02a720b40a9c01902a7189c0a9c98f02a73b440a9c6c702a71af40a9c7e502a71d9c0a9c48b02a71c2c0a9c07f02a738b40a9ce4b02a7398c0a9c62502a7265c0a9cecd02a71ac40a9c6c502a71b340a9c97d02a71bf40a9ce4502a7397c0a9c61b02a727340a9cec902a71a840a9c6c302a71b2c0a9c98d02a73e240a9cf9f02a7020c0a9cbe702a7045c0a9ced902a71a640a9c6bf02a71b240a9c9cb02a73e140a9cf9b02a73edc0a9c04f02a722f40a9c8b902a712340a9c7fb02a702440a9c09302a715340a9c68702a715940a9cf9702a71eac0a9cf7f02a70ccc0a9c36502a73ef40a9c07d02a713bc11e404f9e06013e00c804f8c4e013e4c7804f9da2013e5f5804f8fca013e3b3804f8916013e385804f80fe013e716804f9c96013e731804f8c4a013e4cb804f9d9a013e358804f8d8a013e366804f92fa013e722804f9cbe013e30d804f939a013e764804f8d42013e361804f8d96013e4c6804f9f12013e7cf804f8d32013e35f804f8d92013e4e5804f9f0a013e7cd804f9f6e013e1e5804f834a013e363804f8d7a013e37e804f8106013e39e804f809e054e24387fa822f247c5f340ed9f2203b619480ed9e7203b678180ed9d8203b673780ed97d603b641680ed803203b631380ed931e03b676880ed9b8603b63f280ed8ece03b624580ed8e1603b603f80ed9c5a03b672580ed9cc603b631280ed932e03b676680ed8d6203b636280ed8d9a03b64be80ed9c8a03b672f80ed8c3603b64e680ed9d9203b635080ed8d8603b636580ed931a03b67c480ed9f3e03b60d280ed8d8e03b635e80ed8dfa03b65f980eda08603b65fb80ed97ce03b62bb80ed815603b66c780ed90d203b643380ed9db203b66bb80ed8d3203b639e80ed8d7e03b681980eda06a03b636480ed8b9e03b622980ed939603b62fc80ed88c603b67c280ed807a03b67cd80ed885207c2022cbeb008b2fcc022cbe7008b02ac022cbe9008b19fc022c57b008b095c022c4f3008b2454022c775008b06cc022c031008b03b4022c499008b159c022c2bd008b054c022c045022f045c232c08d08cb024c232c7c908cb010c232436197e60d867c8836186c224b22cfcb5909b1162e0af851c86c7286c1b145778aa215de5fb874083b306940ecc01903b3189c0ecc98f03b33b440ecc6c703b31af40ecc07f03b339240ecce6303b318940ecc99703b33b340ecc6b103b31b140ecc6cd03b325f40ecc69d03b31b0c0ecc6cb03b326340eccf8903b31b3c0eccf9f03b3020c0ecc0ed03b30d940ecc1d90aef3e0c2bbce2d0aef3e6c2bbce450aef3edc2bbc8ff0aef397c2bbcf970aef186c2bbc8991efd054e5f5815384ae054a2b2cbf50acb01f42b2c4ef0f15155e281824886532fdc194c55106532f9c194c481065318341944551890215461e0830086ef0ddc4e6426997ea09a6134883c8a6b3c0c29acec10a6b069429acbe70a6b2fac29ac67f0a6b3b6429ac6f90a6b0e1c29ace3b0a6b258c29ace490a6b266429ac82d0a6b398c29ac37f0a6b263c29aced10a6b1ab429ac6c50a6b002c29ac6050a6b3ce429ac6cd0a6b25f429ac7e50a6b1d9c29acdc30a6b122c29ac70b0a6b38b429ace450a6b1e8429ac9970a6b3b3429ac69d0a6b1b0c29ac6cb0a6b263429acf890a6b1b3c29ace5f0a6b39bc29ac61b0a6b273429acec90a6b1a6429ac6bf0a6b1b2429ac9cb0a6b3e1429acfa10a6b020c29ad0430a6b02ac29acbf30a6b3e4429ac3550a6b3e6c29ac73d0a6b3edc29ac3cb0a6b1fec29ac9890a6b013c29ac4170a6b00f4243453397ce14ce2a882fc8a4f2fac293cb630f59148e5fe8523963a148e48584248a33202428cc79d0a33265428e4387870e2f9a0f8c0b503e33e6c0f8c08303e3013c0f8c2b503e3121c0f8c69303e328ac0f8451584c614562a887de89fb1dd427ec19f0f850b5e16b890681732f9c05cc1b1017302e423842518172094227bc26309ef0a6c06e44c98dce25b2262c6cd12f9121e3108be081df3e24077cf9f01df020c077c51901df1bcc077cf8501df03bc243cf9b090f0924243cfb7090f0d9445a43af80320ebe31383af931e0ebe76883af8d5a0ebe36283af8d9a0ebe4be83af8ece0ebe24583af8e160ebe03f83af9c920ebe73183af8c4a0ebe4cb83af9d9a0ebe34e83af8d860ebe36583af931a0ebe7c483af9f3e0ebe05a83af856a0ebe1ce83af9c8a0ebe72f83af8c360ebe4e683af9d920ebe34c83af8d7e0ebe36483af9396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36663880d98156036600080d98fca036641680d9827a036612b80d9861a036605a80d99cc603665fa80d99f7a036615a80d98c4a036641180d981ea036615f80d9970e03661ce80d992ea03663ec80d9932e036645280d991ea036621380d989f2036630d80d99d9a036636680d98d2603660be80d9939a036634e80d992fa036636880d9909a036648e80d99d92036637e80d986da036606180d980f6036611580d98d32036636f80d985de03661d180d98766036609180d98d92036636580d988c603664e580d9931a036608080d99f1203667c280d9808603667cf80d99f3603662d080d992f603667d480d9889e036619980d99f2e03662e980d985f20366243827c81ab0ca406acf3901ab3b0406ace6f01ab15dc06acd8f01ab243c06ac48901ab122c06ac70b01ab01fc06ace4901ab266406ac62701ab263c06aced101ab069406ac6ad01ab0edc06ac6bd01ab2f8406acbe701ab02ac06ac4f301ab2fdc06ac55101ab180406ac48101ab1edc06acf9101ab2fcc06ac89d01ab410c06ac4cf01ab045c06ac91501ab2fd406acf0101ab096c06ac82301ab03d406ac2bf01ab2e1c06ac6c501ab23d406ac42701ab1e3406ac6cd01ab090c06ac61b01ab25f406ac80101ab273406ac6fd01ab189406acec901ab265c06ac69901ab3b3406ac6bf01ab1a7406ac6c901ab1b0c06ac9cb01ab1b2c06ac98d01ab3e2406acf8501ab3e7c06acf9b01ab3edc06ac3cb01ab030406ac7cf01ab27b406ac9f901ab0e2406ac1e701ab121c06ac1f101ab395c06ac7cb01ab28f481a40c19f3603067db80c18796030624480c18916030638580c180fe030672480c19332030631380c1931e030676880c1834a030635680c1876e030635e80c19e02030636280c18d9a03064be80c18dfa030604180c193b2030612580c18c4626a201ecbe1007b15dc01ecbe9007b243c01ecbe7007b3b6c01ece6f007b2fdc01ec551007b180401ec481007b1edc01ecf91007b2fcc01ec477007b425c01ec6f3007b410c01ecc71007b363c01ec329007b3ce401ecec1007b2fac01ec82d007b045c01ec13d007b06cc01ec3d9007b2fd401ec5d3007b03d401ec18b007b1164027403197fa00c65fb80318c0200c6638803197ce00c62bb8031815600c619480318aa200c62408031913a00c63db8031871600c65f9803182fa00c601e8031814e00c65f58031806203060cf80c1896a030602580c187c603060e180c1826e030610680c18afa03065fa80c193aa0362053c8cb069500c65fe80318c0200c624080318aa200c644e8031807a00c60ea80318b4a00c65fb803197ce00c62bb8031815600c60be80318f6e00c65f98031865200c61c5803188ee00c684b8031890a00c62df8031a17e00c685880318e1200c6379803197d600c60538031941600c61a58031857e00c610180318a1a00c601880c187da03064ea80c18ce203064e780c197ea030602180c1896e03060b080c18706030619c88e4814f3c0c053cbeb014f2ff4053c601014f1204053c551014f2274053c03d014f0754053c5a5014f2fdc053cbe7014f15dc053c0ab014f05f4053c731014f1d0c053c7b7014f2fcc053c329014f0e2c053c477014f425c053c485014f16fc053d0bf014f42c4053c709014f1bcc053d043014f3ce4053cb4b014f2d44053c439014f2a44053c3f7014f0d2c053cb87014f080c053c50d014f218c053c8d5014f13e4053c403014f00c4053c1bb014f0b8c053c5f9014f1d74053c9d5014f138c053c0a717e900f65fe803d97ee00f65f3803d8aee00f6055803d82fa00f62a8803d8c0200f6240803d8f6e00f65f9803d865200f644e803d871600f65f4803d869600f6286803d807a03061f180c18386030650980c18afa06ea01ecbfd007b154401ec601007b227401ecbf7007b120401ec7b7007b2f9c01ec577007b02ac01ec17d007b030401ecbeb007b2e1c01ec329007b0d2c01ec8a7007b22b401ec203007b2fa401ecbf3007b213401ec0d5007b000401ec03d01d3282c074c39901d3089c074c10101d32f84074c16301d30e24074c40705c503065f480c1865203065fb80c18716030624080c1861a030602280c1869603064588b86807b38ec01ec329007b154401ecbfd007b2fdc01ec601007b227401ec38b007b370c01ec577007b363c01ecbe9007b243c01ec489007b122c01ec70b007b2f9c01ec0ab007b05f401ec481007b1edc01ecbf3007b213401ec0c3007b13cc01ec84b007b3e4401ec477007b425c01ec485007b16fc01ed0bf007b42c401ec709007b1bcc01ed043007b3ce401ecec1007b2d2c01ecb51007b2a4401ec3f7007b00f4060cbeb01832e04060c34b01832e1c060c203018303a4060c50d018322b4060c403018323d4060c1bb018336a4060ce2d0183118c060c0b501833914060c71f01830ad4060c62301831a4c27d403d8aa200f65fe803d8c0200f644e803d890200f65a8803d87ee00f65a5803d952200f65f3803d8aee00f65f4803d97ee00f63db803d97e600f6194803d871600f6055803d8cfe00f6186803d84ae00f608b803d837600f63ba803d81820d2a018c32900633ce4018cf0300633b04018c1a5006339bc018cbeb006320b4018c0190063189c018c98f00633b44018c6c700631af4018cf910063370c018c7e50063) (ReplayFast.packedGroup 6 0x120400ec89d003b202400ec03d003b0074060ce3b0183067c060c7b901830354060cb4b01832fac060c9fb049d00f65fb803d8aa21cea00ecec1003b154400ec031003b202400ece6f003b00f400ec5a5003b258c00ece49003b266400ec627003b263c00eced1003b2f9c00ecbfd003b2fdc00ec601003b120400ec7b7003b2fcc00ec391003b2f8400ec89d003b075400ecf91003b11dc00ed097003b121400ec5bf003b42fc00ed0b1003b1c2400ec6f3003b410c00ec577003b363c00ec329003b3ce400ec1a5003b000400ecdc3003b0074060c2bf01832e1c060c20301832d94060c0c501833b64060c6ad01830edc060c6bd01830354060c775018306cc060c199018303a4060c9ed018327e4060c389018328f4060c1e701831234060c0030183121c060d03501831adc060c78d01830b04060c0df01831664060c70b0183186c060c39d0183391c060c36d01832734060ce6501831b7c060cec901831894060c6990183265c060c8a501830e8c060cecd01831b34060c6c901831a84060c97d0183272c060c3b301831bf4060c6cb01832634060cf89018303bc060cf8501833e7c060c0f501830abc060c0c101b310240c340d58aa203565fe80d597ee03565f380d58c02035644e80d58902035601e80d5857e035621380d58406035601880d5901203561c880d597c203560ea80d58002035626780d58476035612180d597ea035634780d58ffe035615780d5881203563b080d5872a03561c480e8818b1544062cbfd018b2fdc062cbe7018b15dc062c0ab018b1804062c89d018b1204062c03d018b05f4062c2bf018b00c4062c809018b1edc062cbf3018b0e44062cbe1018b0754062c001018b212c062c84d018b0a94062c2ad018b030c062c2b3018b2454062c2fd018b06ec062c775018b08a4062c0e9018b0244062c093018b0e24062c227018b1594062c51d018b187c157401d9d8200762a8801d80620076404801d9cde007601e801d8b4a00764b1801d9c9200764cc801d8c4e00764c7801d9da200765f3801d97fa00765fb801d8c020076240801d8f6e00765f9801d872200765f0801d913a00760ea801d9f220076408801d900a007623b801da12e0076242801d8b7e007685f801da1620076384801d8de60076821801d98e200762bb801d9b1e0076194801d9e7200760d2801d97d60076781801d8fca0076416801d827a0076363801d8ece0076731801d97ea00767de801d8d7a0076245801d8c4a007615f801d970e007607a801d8e1600764cb801d84060076157801d89f20076716801d9d9a0076204801d8ec20076311801d9c8a0076358801d803a031672f80c58d8a031615a80c58c36031636680c58d2603164ee80c5939a03164be80c58da2031636180c59d92031637e80c586da031636580c58ef603164c680c58d7e03167c480c58d9203167cf80c59396031606280d59f0a03561d780d58c2a035676c80d58736035612b80d5861a03563f980d585d603562fc80d5924a28aa01ecbfd007b2fdc01ec551007b180401ec031007b2fa401ec0d5007b38ec01ec03d0e7503565f380d58aee03562a880d5890203563db80d597e6035644e80d5815603560cf80d58f72035625a80d58096035648a80d59696035610680d59416035614e89b8807b15dc01ecd8f007b2fa401ec90f007b122401ecdc3007b122c01ec70b007b01fc01ecbe7007b2ff401ecbf7007b154401ec031007b202401ec601007b120401ec7b7007b2fcc01ec485007b16fc01ed0bf007b42c401ec709007b0e4401ec0ab007b13cc01ecedb007b39bc01ecf91007b11dc01ed097007b1bcc01ed043007b0ca401ecf39007b3b0401ec1a5007b000401ece49007b266401ec627007b263c01eced1007b1ab401ec3b7007b1af401ec03d01ab035406cc77501b306cc06cc0d901db3c04076c6c501db1b34076c97d01db1bf4076c0e901db27b4076c9f901db0e24076c1e701db000c076c48701db0b04076c0df01db0e94076c97501db1a5c076ce6501db186c076c62501db2734076c99701db3b24076cecd01db1a64076c69d01db0ecc076c6bf01db1b2c076c6c901db2634076c9cb01db3e24076cf8501db3e7c076c0ed020b2fd4082c6fb020b072c082c07d020b13bc082c3c9020b0244082c093074d03b67cd80ed9f6e03b61e580ed891203b624580ed8e1603b603f80ed9c9203b64cc80ed8c4e03b64c780ed9da203b60d280ed8d5a03b61db80ed8d7a03b636280ed8d9a03b64be80ed8dfa03b65f080ed904603b607a80ed91ea03b61ee81f081d32f84074cbf701d31804074c48101d31edc074cbf301d32274074cc7101d321bc074c43901d31f3c074cb4b01d304dc074ca9101d31ed4074cbf501d31474074c82301d30afc074cb8701d31624074c24b01d3109c074c61f140d03665fe80d988ee036684b80d98902036624280d98b7e036685f80d98c02036685880d98e12036637980d9806203662a880d9901203665f480d99db603665f380d997ee03663db80d997e603661c880d99b86036601e80d981aa03663ba80d98652036679c80d99d82036673780d98aee03666c780d9921e036624480d98916036638580d980fe036672480d99332036631380d9931e036676880d9834a036635680d9876e036635e80d997c203667c880d9a086)) (q (ReplayFast.packedGroup 6 0x6600c82ac85e7266415642a580320a92177c999054901fe03f8e4885c7258c72442c185820e7215ac2b507390ac6160869285070a0c4e54291852225f2146c28d13190ab61bf898e854b189c4c7429d86f6265a13cc625132d096e1cf870a839307245f142518ad22fa2127c68317c508f639d88ea84330ea45fa4207976618c20fbc25117cd025e04b85508117022c5fe41f199560e220edc04b0d65026e04d8bfc8023003400841cb84f21faa0cec73b17ed029e0538bec832b06545f3418d8ac22f9a0c5ca09073106262308bec810f021c5f1418791122f9a0b4c6a90859058e0ed830482c31dd424f404782e6011a0a8c16917d504ce240813282970eb45fe4147815a107209bc73717e5041629d8be681df05445f140ed8d821fd2074cbf701d31204074c55101d30354074cbe901d3220c074c0e901db1edc076c36f01db2c744ad40e98aa203a600e80e997ce03a60bb80e98a0a03a624080e9865203a640980e981aa03a65f480e9910603a605380e997d603a606d80e997ea03a603e80e9871603a605280e98aee03a65f980e9882603a606d80e997ea03a600e80e997ce03a605580e98aa203a629680e9899e03a60a380e98eea03a6021891280ef154403bc0d500ef2fa403bc8d900ef2ff403bc01d00ef204c03bc88300ef2a6403bc48100ef036c03bcbf500ef2f9c03bc0ab00ef2fcc03bc07701d3218c074c60116a5036e06d8bf681bf3c0c06fcbeb01bf1f9406fc76701bf122c06fc70b01bf38b406fce4501bf397c06fc61b01bf273406fcec901bf1a6406fc6bf01bf1b2406fc9cb01bf258c06fce4901bf266406fce6301bf0dfc06fc98f01bf3b4406fc6ad01bf1b1406fc6cd01bf25f406fc62501bf265c06fcecd01bf1a7406fc6c301bf1b2c06fc98d01bf3e2406fcf9f01bf069406fc6f901bf1af406fc6fd08d1036e06a80db97d2036e00e80db8aa2036e06d80df81be03a654c80e9910e03a624080e9963a03a63048b5281bf036c06fc5fd17f9036e00e80db9452154206cc4f90c89035606a80d9865203661c58bf681ab2fdc06ac0d501b32fac06cc0d901b7182406dc0d501b72fac06dc0d901b7007406dc55101b728a406dcbf501b705f406dc07d01b72f9c06dc57701b702ac06dc31b01b7134406dc43d01b7110c06dc8c301b722fc06dc57f0a7503662a880d9803a036640980d997ce03662bb80d98156036619480d98902036654c80d9913a03661a580d982ee03665a580d991a203661cc80d985f603661f180d9844e03665fe80d997c203662fe816281ab2f9c06ac01d01ab02ac06ac55101ab120406ac57b01ab045c06ac67f01ab1dd406ac0d501b331cc06ccbe701b315dc06cc48101b3154406cc0ab01b3007406cc57b01b3045c06cc77501b3035406cc21902ed035654c80d5913a035633380d5844e2d2a00ec01d01ab17f406acbfd01ab2fdc06ac60901ab31bc06acbe701ab02ac06ac32901ab154406ac48101ab000406ac89d01ab035406ccbe901b3236406cc43101b32c7406cc07101b30fe406cc17d01b328f406ccb5301b3265406cc2df01b3054406cc52301b32a4406cc7b501b31ebc06ccbf501b3037406cc40301b305fc28e40d5803a03565f380d58aa2035630480d58aee035624080d58bfa03565fe80d581aa03665f580d991a203660be80d997ee036616f80d9840e03665f080d9815603660a880d997ea03662de80d98b8603665ae80d985fa03660ab80d990b20366382814a81ab2f9c06ac57701ab02ac06ac01d01ab182406ac55101ab2fdc06ac48101ab1edc06acbf301ab19fc06ac5bb01ab152c17940c597fa03165f480c591b2031644e831e807b050c172401d803a00f65f3803d8aee00f6055803d8aa200f6240803d807a03160be80c5818a035630080d597ee03565c380d597ce03565f480d591b2035644180d5890203562c080d58b1a035658e80d5851e035608380d58a2a035645180d58da60632062c481018b1544062cbe9018b2364062c329018b220c062c071018b10c4062cb1d018b2d4c062c7a5018b053c062c755018b0674062cbf7018327e44f3403d803a00f6240803d807a03065fb80c1818203165f580c596ba2e1a060c55101831cec060cbe7018315dc060c67f01831514060c57f0183045c060c0ab01831544060c17d006100f600e803d890200f601e80c197d603065ae8b86807b2fdc01ec551007b227401ecbe7007b007401ec0ab007b120401ec03d01830304062c8d9018b2c74062c431018b05f4062cb53018b27b4062c9f9018b07dc062ca91018b1e94062c9e7018b080c062cc3d018b20d415340c18aa2030639d80c19db603062a880c1803a030644e80c1807a030640480c1890203063db80c19f2203065f980c190f203065f380c18aee030605580c18af6030671d80c18cfe030612b80c1822e030685880c1921e030685f80c1a12e03066c780c18652030679c80c19d82030624280c19b8603060be80c1909603065c380c196ba030627c80c18312030618680c18dde030638480c1a0860f6201ec577007b2f9c01ec67f007b095c01ec117007b02ac01ec329007b154401ec481007b11ac01ec34b007b0e2c01ec177007b26940bd403181b622fa00ec031003b2ff400ecbf7003b180400ecc71003b2f9c00ec577003b02ac00ec551003b) (q (ReplayFast.packedGroup 6 0x72e461870c817713bc05dc07d01772f9c05dc0ab017713cc05dc0bb039700740e5cbfd03971ce40e5c4e50397084c0e5c221039717940e5c17d0397041c0e5c73b03970c6c0e5c4d10397160c0e5c105118504be5f0812f8faa04be5f4812f97ce04be055812f89e604be05d812f803a04be5fe812f88da04be09781c5940607165f981c5895e27f2097cbfd025f11b4097c48f025f12bc4fe4077807a01de3a0807797d201de5f38077815601de5f5807788a201de10280778a8a01de5f5807784ae01de055807782fa01de39d8077863601de5c3807789d201de27c807680632f9c018cbeb00630814018c545006302ac018c4510063161c018c17d00631cec018403d97ce00f6055803d803200f65f4803d82fa00f601e812f816204be5ae8b8681d31404074cbff01d3142c2ab40b1901202c65f380b18e8202c627980b1877e02c65f080b1803a02c65fe80b180fe02c623880b185fa02c60d980b188da02c605880e997ea03a627780e9824e03a63db8bf281632ff4058c46d01632504058c29901630a8c058c22d0163179c058ca03016313e4058c1cb17e501fe5f3807f89e601fe00e807f8f6e01fe5c0807f97e601fe213807f909a01fe093807f88e601fe063807f819a01fe287807f8a2201fe236807f87a601fe5ff807f836601fe033823a807b05f401ed0b1007b2f9c01ec019007b202401ecedb007b2fa401ed0bf007b007401ec3cd007b2fac01ec257007b132c01ecd8f007b243c01ec117007b13cc01ec0b1007b06cc01ec7b7007b2f8401ecbf3007b3e4401ec84d007b071401ecbfd007b1bbc01ec709007b01fc01ec88b007b00f4074c0f517e901fe62c807f893201fe074807f8c9201fe124807f8a0201fe033807f80de01fe28185e4807b21e401ec01d007b2fac01ec2f1007b3ce401ec88b007b3ef401ecf03007b3b0401ece6f007b2fac01ec82d007b38ec01ec7e5007b1d9c01ec0b5007b096c01ecbe7007b06cc01ec459007b38b401ece45007b397c01ec9af007b3b2401ec699007b1afc01ec703007b01fc01ece63007b09e401ececd007b1a7401ec6c3007b276c01ec4d7007b425c01ec6f3007b0a9401eced1007b1ab401ec6c5007b131401ec1a5007b1be401ec6bd007b1bf401ec257007b410c01ec661007b076401ec32d007b3e9c01ec649007b0f9c01ec249007b370c01ec12f007908d65f5823597fa08d618689c8845b2ff4116c46d045b123c116c22d046b049c11ac4f9046b136c11ac3df046b159c124422d891e072e4df81cb884e049a0e2cbe7038b06cc0e2cbe9038b2fac0e2c257038b00740e2c30d038b11b40e2c127038b08d40e2c22d055105ee03e817b89de227a074c53101d315c4074c4990c9100665f380198156006206dc3e70489035619e8be0812f0bec04bc165012f28fc435401997d200665f380198032025e05d809789e6025e00e809782ee025e04b80d5970203563ea80d5970e035607c80d597fa035627c80d58aba03562f380d5860e035644e834a81772f9c05dc1b30177150c238409782ee025e5f4809797ce025e00c8097803a025e5f5809784ae025e2288097851e025e2a2809785e2025e4f980978636025e2748097970e025e27c80978e7601de17280778456056a022c4e9008b2fa4022cbeb008b095c022c2ed008b26dc022c22d008b072c29b401997ce00660bb801997d200663db801997e6006600c804580fa01165c0804581f201161c58045933e011646d804589a2011607080458886011638a884c80331edc00ccbf300332f9c00cc17700332fa400cc01d003301dc00cc4f30033213400cc097003306cc00cc019008b1f54022cb81008b2ff4022c427008b11b4093401982ee00665f48019803a00665f5801985e200663db80199f22006676d80199d8200660d2801997ce00665f48019913a00660bb801997ea006603b801989e600665f98019909a006604b8019836600660d8801997c2006607a801987ba006671d801988b2006617180199cc6006600c80459da2011635680458d76011678180458d8a011600580459b1e01164878045891201165f580458fca011605a804584b6011671680459c8a011672f8045853a011676680458d3a011636180458522011637e8045840a011612b804589ae01168588045a12e011685f8045803a01161e680459e7201161c5804593b601166e180459f12011635280459f3e01163688045810601161bb80459d92011634c80458d7e011638180459f0a011602280bb97fa02ee37780bb8e1202ee37980bb8176035603580d59cde035682181c481772fac05dc35902f501165f5804597d201161868044812f007404bcbe7012f245404bc117012f11c404bc2a3012f0a6404bcbeb012f1f5404bcb81012f2e1c04bc0f9012f13e404bc38b012f179c04bc1bb012f153438a407797ce01de0bb8077970201de07c8764803b2fdc00ec0bb003b01dc00ecbe7003b15dc00ec481003b007404bc551012f204c04bc329012f035404bcbe9012f221c04bc763012f025c06dc5fd17f901de00e80778aa201de05d8077902601de06a807797d201de1948077890201de44180778ec601de46c807797fa01de2fd80778f6e01da05dc01d0177154405dcbe7017703a405dc0db01772fd405dc07d0177141405d43059532156a156c3bd0771) (ReplayFast.packedGroup 6 0x9161d98245898a09164ed82458dfa09167c482459f0a09167cf82458fe609161cd824584fa09164168f008307109c0c1c1d503072d440c1cb4b030725540c1c7a503071ebc0c1c0770307100c0c1c647030712fc0c1cbf5030709b40c1c82f0307037c0c1c46d030706cc0c1c23b0307090c0c1c07b03071ffc0c1c39503071cfc0c1c58f030718640c1c931030502c600c80b197ce02c644180b1814e02c648c8b8080e300f4038c01900e301c4058c221016108b6185822d88da06aa06fc3d5092102965f380a5803a029603e80a589de029626780a58fa2029646d80a5814a037e0d980df8596037e16e809a816342c4058d0bf01630074058c3cd016316fc058c7090163425c058cbfd016311dc058c6f301632f9c058c7410163363c058c73b0163370c058c07101632434058cf3901632024058cbeb016300f4058ced901630064058c5a5016338ec058c7b701632e04058cbf301633e44058c4270163049c058c0b101bf072c06fc9f901bf001c06fc1b301bd038e40480e397ce038e00e80e3932a038e09380e397c2038e0e580e38366038e25280e3899e038e11d80e38516038e23780e38a5e038e5fa80e380f6038e071822d926a08b6560878284432364110cb1d0443220c110c43104432d4c110c9ed04431e94110c14f0181084e21389be83b306cc0ecc4e703b3133c0ecc99503b32fd40ecc48f17c1072e28381cb926e0fa2058d04301630074058cbe701632654058c127016324e40584153894a196205dcbff0177004408440b197ce02c605580b19e0602c676080b197d602c641680b18fca02c63b380b1906e02c671680b19c8a02c672f80b19cde02c64d780b19d9202c634c80b18d7e02c638180b185c602c673180b185e602c676880b18d5a02c636280b1898a02c60d280b18df202c600580b1853a02c676680b18d3a02c636180b193b602c67c480b18d9e02c2038cbe700e301c405dc919170101c600c807180e202ee05d81539e06054e01e81539db2054e76081539c76054e00c81538b4a054e5f58153905a054e3f281539e72054e3a081539b1e054e8588153a17e054e00e8153879a054e5fe81538b7e054e384815392ba054e0a981cb9406072e51e81cb97e6072e81a81cba086072e25281cb9116072e5fa81cb9f7a072e0e581d991060d2a0e5c2e30397398c0e5c2f303973b440e5c6ad03971b140e5c76703971cec0e5cdc3039720dc0e5ce2d039739140e5ce5f03970a740e5cecd03971a740e5c6c303970a440e5c743039723540e5c311039710dc73741538176054e273815397ce054e0d98153800e054e3a081539b1e037a097c9350f05037e5fe80dfa162037e85f80df803a037e1e680df8b7e037e38480df92ba037e78180df807a037e76c80df9d82037e71d80df8032037e2d280df85c6037e5f580df905a037e73180df85e6037e76880df8d5a037e36280df8fca037e3b380df8e76037e6e180df906e037e71680df9c8a037e72f80df853a037e76680df8d3a037e36180df8522037e0d280df8df2037e00580df9e72037e4ed80df9f12037e36780df97ce037e0be80df9106037e3db80df83aa037e5a580df96a2037e5f980df9f22037e25b80df80ee037e2a980df8c8e037e25f80df87ee037e7cf80df97ea037e7de80df8a22037e82180df87a6037e24880df8106037e09780df80d6037e73780df8d12037e00980df935e037e76480df8d32037e35f80df8e06037e7c280df9f36037e7db80df81be054e18981538bd2054e1ae8153a06622d206fcf0301bf3b0406fc2e301bf398c06fc2f301bf3b4406fc6ad01bf1b1406fcbeb01bf1f9406fc76701bf370c06fc83701bf38b406fce4501bf397c06fc29d01bf3b3406fc69d01bf1b0c06fc29101bf069406fc6f901bf002c06fc9db01bf3e2406fc6cf01bf26bc06fcec901bf1a6406fc6bf01bf1c0c06fc61701bf2ff406fcbe701bf02ac06fc1bb01bf037c0a9c73502a740cc0a9c04f02a717840a9c45502a709cc0a9c5f9045104be39d812f9b8604be00c812f9c7604be00e812f9d8204be433812f840604be5c0812f886e04be6bb812f849604be2e8812f9cde0eba05dc019017701c405dc0190177220c05dc34b01772ff405dc01d01772f9c05dc50d017702ec097ca03025f2fcc097cb81025f2e1c097c427025f13e4097c127025f20ec23640bb8a1a02ee00e80bb97ce02ee00c80bb910602ee5c380bb96a202ee27c80bb87ee2722058c15301630d54027403d97ce00f601e80b1817602c605580b182fa02c6058812f96ba2e1a05dc0190177232c05dc8830177007405dcbe70177029c05dc17d017705e405dc0f9017719045c44077953e01de3948bf2807b2f9c01ecbeb007b006401ec883007b007401ec0ab007b045c01ec4f3007b06cc01ec7b7007b2fcc01ec03d00ef2ff403bcb1d00ef236403bc43100ef2d4c03bc0770177154c05dc30b017728f42124077884e2e0201ecbe7007b2fac01ec117007b06cc01ec0ab007b13cc01ec01d007b11b401ec127007b109c01ec7e30585006600e801997ce00665f48019803200f6404803d807a01de3a08077815601de03b80bb877e02ee09780bb97ea02ee03e80bb89de02ee26780bb921202ee3e880bb878602ee1e780bb8176072e5ae81cb91a2072e0be81cb8636072e2aa81cb820a)))) (q (q (ReplayFast.packedGroup 6 0x280c007c16f001f05cc007cbf3001f12d4007c9b9001f012c007c781001f0834007c0c5001f003c068c0d101ff139c07fc41101ff14dc07fc0650fb5034630580d1878a06fa040cbe7010311fc040c2610103067c040c8fb0103221c040c19501030074040c847010310c4040cb5101032ff4040c3f701030204068c4e701a31534068c41101a316b4068c3d501a30b5c248408197fa02063c0808188da0206305808181a2020629b808187aa0206213808189220206263808182fa020604080ff812203fe51380ff8d0a2fca06bc03101af035c07fc3e302ed035e5f380d797d6035e01b80d78062035e18080d7910e035e00e80d78862035e5fe80d781ae03fe0d480ff894e03fe27380ff852603fe23880ff882203fe13080ff8a9a03fe5a880ff886e03fe5c380ff87aa03fe5fa80ff89f203fe3c880ff892203fe0be80ff898e03fe46d80ff858a074206bc03701af0c0406bc43101af2ff406bcbeb01af00c406bc19501af11b406bc03701af007406bc88701af035c07fc42101ff12dc23a40d793aa2fd2068cbfd01a311b4068c6ed088102162658085803a093201bc0d1006f2fac01bc031006f05f401bc8c5006f061401bcbed006f00dc042cbe7010b060c042c195010b0074042c4b1010b067c042c781010b0924042c277010b2fcc042c77f010b2fd4042c9a7010b11fc042c73b010b1cc4042c743010b0724042c457010b2f84042c07b010b1a14042c657010b248c042c427010b0abc042c747010b14dc042c5ad010b0d44042c787010b1d84042c4ed010b0c2c042c0ff010b087c042cbfd010b280c042c20d010b2364042c72f010b076c042c181010b099430c4037830a00de5f680378e7600de462803797e600de0c2803797da00de5f38037832a00de2588037803a00de0428037834e00de1f9803797c200de0d480378dc600de2108037808e00de46d8037823a00de0888037938e00de0748037806e0402042c01d010b2f9c042c545010b04dc042c93f010b0714042c135010b2ff4042c08501af105406bc8d901af041c06bcb1d01af280c06bc88701af081c06bc0d703b31d540ecc16b10ed07162a281c5886e07164728bf4830b2f9c0c2c175030b24640c2c01d030b0afc19540d181a206165f68740826f150c09bc46d13f903460ba80d197ce034607c8b80806300c418040b18e3202c609b80b18c7e02c60c28618814b1cec052c17d014b220c052c41b014b271c052cbf3014b236c052c15b014b2fd4052c075014b269c052cbe1014b1a14052c86b014b194c052cac1014b2b54052c719014b10242254031807a00c65f380318062029605580a5940602965f980a5803202965f580a5803a02965a280a5895e029612a80a58306029605280b182fa02c650180b197e602c644580b197ea02c646c80b1941202c650580b1910602c65f380b1820202c638f80b1808602c65f080b181ea02c605880d18a6e034640180d1914603465ac80d18526034620484fc8163109c058c4db01632e2c058c24901632d64058c2770ca902965fe80a597ce029605580a58442029600e81c480630064018c0a500632364018cb1d006300f4018c88300632f9c018cbeb006305f4018c74100631cec018c0ab0063234c018cb5700632f9c018c0ab0063060c018cbeb00630954018c01d006312dc018ca8500632a7c018c0770063095c018c2bf00632fcc018cbf500630abc018c12d00632134018c03101631e9c058c3d30163032c058c0d101d1029601e80a597d6029605880a5901202965fe80a597ce02960be80a591fa029639d80a58156029612a80a58442029605281d997ea076600e81d984ae076600c81d9910607664fe81d9857e07665ab81d9895e076621381d995aa076659181d884af12dc4fe422184aa0886236818397ce060e0d981838a8611c2058c03d01630064058c88301632f9c058cbeb01630074058c17d01631d04058c0ab01630afc058c20301632e1c058c0f9016313e4058c34b01630c3c058c0b103072d5c0c1c3f70307218c0c1c9c9030720f40c1c1b30307150c0c1c5e317c102c60be80b1910602c654f80b1952202c620180b197e602c620480b18836210a038c2f7066d00f601e8071803201c603880b18162060e110818283b32fcc0ecca9f03b32f9c0ecc1d904af202412bc88304af265412bcbe104af123c12bc65704af2fd412bc65504af133c12bc7d104af029412bc52704af217427e41d990120762122cbe7048b14bc122c2cd048b1294122c393048b06641e8418397fa060e8588183a17e060e00e8183879a060e2df81838e12060e4ae8183807a060e76c81839d82060e0d281839c76060e00c81838b4a060e171818380e2060e05881839012060e737818385de060e76881838d5a060e35d81839022060e402818397ce060e44181838f6e060e5f981839f22060e1c8818397c2060e48681838e62060e39d81838e82060e79c81839b86060e6c781838d7a060e5c08183970e060e1018183884e060e5b28183824e060e0c1824593f209164f68245947a09160f88245891a09160f38245a06a09168218245890e091605a8245891209163c68245856209162cc824584b6091615a8245935e0916723824586da091676482459cca091636f82458d32091613c82458746091676682458e06091634e8245876a) (ReplayFast.packedGroup 6 0x661508019803a0066026801997d2006612c8019913a00661a5801996a2006623580198a1a00661fb85e6801f003c00cc387003100c617c8610805f047c0ac400f801e00be2c2802f805e00c600c8031896a00c65f987b6801f05f4007cbe7001f00bc007c00f006303e415f400f97ce003e00c800f8062003e007803d805e00f602c803d899600f601e8061815601864438061809a01861f1806196961ee201ecbe7007b2fa401ec00f007b00bc01ec03d00c31f54030cbfd00c300c4030c0ab00fd016617a82be809b221c0534047913a0c1201ec02f007b10dc01ecbf5007b00c401ec019007b007401ec03d008f109c023cacf008f12e4023cbf30f6d00f615f802e806b000c4b04031801e00c60178031803200c600e803197ce00c60188035833e00d601a803d884e00f617a803d848600f63ea803d97fa00f609b803d80aa00f60558292806b0afc0174031806200d6017880880632f9c018c0190063003c018c02f00630074018c031006b067c01ac035007b2ff401ec0ab007b0a4c01ec03d008f109c023c2f5008f090c023c055026d00f65f3803d815600f6516801880632f9c018c543006300bc018c00f00630074018c03d00630134018c42700632b5c018cacf006314dc018c031008f2ff4023c7ed008f11ac023cb41098500c600c8031801e00c60178031807a00c621b803197ea00c60268031959e00c60238031884e00c600e80318a6e00c60c4803197d200c62ba803197ce00c62a18031838200c628880318a1a00c2026c51b17cd00f65f3803d923200f628d8be680632f9c018c00f0063267c018c0ab0063109c018c43700632fd4018c58700631514018c01900630074018c34b006305f4018cb4700632d24018c62d0063070c018c10700632814018c8bf00630134018cbf3006300c401ec0c7007b0dac01ec43d007b086401ec34f007b085c01ec3d5007b224401ec069075500d65ae855480632ff4018cb5d0aa900be017803182ea2fb2017c01d065500660be8019803200be0178031913a00c6007803197ce00c60188035807a00d64098035814e00d63b28035871600d65f48035815600d65c08035959a00d65fa803580fa00d646d803589a200d60708035888600d638a84f080632f9c018c0f9170100be5f6802f82ea00be5f3802f97da00be07c8b80803305f400cc02f003300c400cc019006b2f9c01acb81006b2b3c01ac427006b004c01acbe1006b187401ac775006b2f9c01ac0ab006b194c489403197da00c600e803182ea0caa017c00f005f0074017cbe7005f00c4017c0d7005f204c017c883005f232c017c809005f2e04017c427005f004c017cbe1005f04d4017c0ab005f05f4017c183005f1cec017c02f006b133c01ac293006b11c401ac3a1006b08ec01ac243006b2fd401ac555006b1a3c01ac2d9006b149c01ac055006b240c01ac7d5006b2d9401ac409006b0f5401acbfd006b00d402cc13700b30a6c02cc4b700b312bc02cc58300b31d4402ccbf300b321ac02cc10700b31b4c26a402f81ae00be007802f910600be5c0802f97ce00be018802f902600be465802f901200be09a802f923200be39d802f884e00be009802f97c200be055802f82fa00be329802f830600be00e802f8eea00be0cc802f82de00be147802f805e01665c3805996ca00d6131803596ba00d627c803597fa00d62f38035924e00d6236803587ee00d629b80358be200d62ee80358af200d6073803585a2041a017cbe7005f0a3c017c427005f004c017cbe1005f194c017c2c9005f0a6c017c02f006b01f401ac68f006b2fd401acac101fd00be0ad802f847e00be01a802f805e016602c806184de0186030831c82df2f9c0b7c19902df003c0b7c88302df1cec0b7c17d02df02ac0b7c18302df00740b7c54502df15540b7c20302df2d740b7c4f902df2ff40b7c13702df11b40b7c4b702df15cc0b7c58302df13f40b7c5f702df041c0b7c40902df25e40b7c68f02b504d65f38135935604d60ba80f881ff102407fc4f701ff2cec3e140d7803a035e5f680d782ea0caa068c19901a306cc1164031801e00c65f380318062034644180d1919603461a580d182fa034607c8b8080630074018cbed006305d4195400f97d6003e5f3800f8062003e055800f801e034606880d788fe035e0cf80d782fa035e39d80d7849e2e02068cbed01a30074068c175065502162778085867602160d98085894a11ba018c00f00632f9c018cbeb006300c4042ca99010b0214068c89d01a3034406bcbe901af02ac06bc11701af1dd406bcb4b01af199c11340d1801e034654c80d1810a034644e80d1902603465c080d18c3a0346419867a810b0074042cbed010b05d41954031801e00c65f3803197d600c61808031806202165f4808597020216566808597ea021603e823c8063003c018cbeb00630214018cbe7006302ac018c3010063204c018c0d1006300c40be40d1801e034618080d1910603465c080d18c3a0346419838c814b05d419b4085803a27fa018c04300630404018ca0b0149003e5f3800f8156003e018800f97d6003e00780858af62fa2040c993069500de00e803782ea01c2007cbeb001f00c4007c037001f0214007cbe7001f0654007c01d001f0c04007c0d7001f067c007c57b001f1a24007c081001f282c007c3e3001f)) (q (ReplayFast.packedGroup 6 0x1a6401ac6bf006b1c0c01acf85006b00d406bcf9b01af257406bcfb701af1a5406bc4c901af184c06bc29f01af035c072c55f01cb1494001ca0b00072fa4001c1d500072e34001cb6300072d94001c24b00071954001c961000720bc001c0430007000c072c75101cb21d408440d78b4a035e5f080d79c76035e56080d783aa035e12580d78caa035e4ec80d78c46035e32680d784fe035e0e783c68173172400740a797da029e03080a791fa029e5f380a7801e029e05580a7808e029e21f80a7888a029e5f680a780c2029e40480a789d6029e00980a797c2029e02c80a797ea029e18180a797d2029e33e80a7891e029e05c80a6819f072c067c1b3019f0a2c067c2d913ad02e65f380b9864202e620d80b9851e02e608380b784c621da053cbed014f0184053c809014f2f9c053c00f014f13ac053c013014f2f84053c059014f2fd4053c0ab014f0074053c813014f123c053c9d1014f011c053cbfd014f13fc053c083169502966d480a59b4e029643d80a5822a029609080a58826029607b80a597fe0296067810881072f9c041c73908cd01865f68061808e01865f38061803201860078061803a01860418061814a018603080a797d2029e05380b7816e02e603580b98c7202e627585cc816f282c05bc541016f2d4c05bc763016f218c1b440a797ce029e00780a797da029e00e80a78cfa029e03580a78c72029e27585cc814b020c052cbed014b011c052cbe7014b02ac052c019014b003c052c01d014b10fc052c445014b0294053ca0b014f280c053cbf3014f029c05bcbe9016f062405bc0b9016f035c05bc50d016f14cc05bc639016f17e405bc229016f027405bc109016f010c05bc0410369027604e80b7816e267206bc08301af011c03540b997ce02e600780b9814a02e650580b9814e02e65f480b9808e02e65f380b9801e02e62a080b996a602e658e80b987ee02e62d980b98a9202e60c480b997da02e600e80b9939202e6286834a814f02ac053c947020d029600780a5888a029621f80a5808e02965f380a58156029600c807e81070164041c04701072f9c041c01901070184041cbe901070294041c083014f0e2c053c56b014f035c5f04083814a020e00c808380c2020e5f4808380b2020e02380838106029e5f580a7814e02e605c80e597c2035a027d097009f0b8c027c2ef009f3b44027c6ad009f3c0c027c6c5009f1314027ce63009f09e4027cecd009f1a74027c6c3009f276c027cf89009f3e7c027c489009f2fac027c7e5009f02d4027c25b009f38b4027ce45009f397c027c9af009f3b24027c699009f1afc027c703009f3e14027cf9b009f3edc027c4c9009f013c072c6a501cb1b44072c36d01cb1b7c072c39b01cb2574072c3c701cb0a7c072c6130d29035e5f680d78e62035e3a180d79482035e41e80d78f0e035e3c980d797ea035e07a80d7855e09a205cc38b03ed029e2e4800e81070184041cbe90107011c05340359f0a00d650180359f2200d67c480359f3e00d604180359f7a00d65fa8035866600d61b080358f5600d601a8228814b0184052cbe9014b003c052c4eb014b011c052cbe7014b0074052c67d014b029405cc3b10b99029602380a597ce029600780a58156029600c80a5887e0296222807f97ce01fe33e807f8cee01fe147807f8c0601fe3ba847c80c3003c030c04700c32f9c030c0ab00c30064030c01d00c313cc030c2a100c3018403fca0b00ff040403fc10700ff010c03fc0d300ff1efc03fc77500ff0a4c03fc11700ff0a2403fc2a300ff0a6403fcbeb00ff11ac0724061801e01865f3806181560186150806189e6018602c806197ea018602380618032018600e80618cfa018633b8061840a018605c8061820a018617e80618eea01865f5806197c201863df806192820186247806180860186151806185320186316806188c6018623580e480b32fb402ccbe700b302ac02cc00f00b303bc3c84047801e011e44e83c0803305f400cc01d00330cac00c403d8a8210c200ccbe70033067c00c4037910e00de2a08037908e00de218803789422ff200ccbe7003302ac00cc3e30033003c00cc019006f2fac01bc195006f007401bc467006f0fcc01bc293006f063401bc549006f2fa401bc887006f10c401bc847006f2d4401bcbfd006f0fdc01bc597006f011c01bc46d006f179c01bc2c5006f14dc01bc73b006f17140ab4019803a006600c803797da00de0ba832a80332f9c00cc0ab0033006401bc3e302f900665f38019803200de02c803797d200de0cf8037919600de4438037807a00de5f38037815600de0078037803a00de233803787e600de1d0803788ea00de2a480378b8e00de4238037886200de5fe8037953200de29b8037806e0186236806182c60186136840280b3006402ccbe700b305d402cc0f900b3003c02cc7fd00b319045c6403d97ce00f60ba803d81f200f6055803d801e00f600e803d833e00f61c3803d814a00f6150803d88ce00f6149803d8d0200f62e3803d971a00f65fa803d848600f611d803d96ba00f6320803d881a00f602a803d97fa00f65f4803d8d0a00f6442803d97e600f654c859280332f9c00cc0ab0033003c00cc19f0033119c00cc019007b241401ec4750f7100660078019870e00662da801997ce00660558019833e0066149801988ce) (q (ReplayFast.packedGroup 6 0xde2c98037861600de01b804997fa0126212804993f2012659c8049831601260f1804997c201261cb80498416157a023cbe7008f02ac023c199008f0a4c023c055008f180c023c247008f019c07b4035803200d664b834a805b02ac016c947109900660be8019801e006601a8019803200b61e0890c80332f9c00cc0350033011c00cc0ab00330064016c00f005b0074016c059005b2fa4016c02d0093282c024ca030093062c024c62f00930da4024cbf300932f84024c043009300e4024c04900c31e54030c7bf00c31dd4030c76b00c31ddc030c49300c316a4030c47100c3119c030c29300c30fbc030c06700c308c4030c54900c30154030c7fd00c30024030c17100c32d4c030c01700c30924030c0e900c30fdc030c35b00c3126424a402d80b200b65f4802d97ce00b601a802d808e00b6055802d803200b6007802d8cfa00b633b802d851e00b63ba802d8f7e00b6021802d8c5e00b6085802d805a0186030807f97ce01fe055807f803a01fe275807f8f3601fe2e6807f97c201fe32b807f8ca601fe5f9807f864201fe2ca846280c32f9c030c0ab00c310fc030c44500fd01665f38059806a016602380598156016600c8059801e016602c8061941601863178061820e018602180618f7e01863ba8061922a018614c87fc80b32f9c02cc03500b3011c02cc0ab00b3006402cc00f00b319f402cc67700b30bf402cc77500b31efc02cc04300b3042c02cc2990ff900d6023803597ce00d60558035801e00d600e803597da00d602c803597ea00d60308035901200d6409803589d600d6009803597c200d60528035817200d65058035940600d65f9803593a200d6071803581fe00d65f48035806a020e5f580838106033e2e680cf8b2e033e0728bfc810713ac041c54101071524041cb530107072c32d4035801e00d65f38035815600d600c803597da00d60308035901200d605c8035941600d6501803597e600d600e8035902600d64e88035814a00d6071803581fe00d65f4803593f200d64f6803589d600d6009803597c200d67378035900a00d6408803580b200d65fa8035808e00d61e6803583ce00d606b803582ae00d6268803580f600d608280358b9a00d6067803587d600d6095803581d600d6170803597fa00d60418035948200d68218035806a04561fd81158f62045649a811590060456390811584da04560ea82ae820b02e4082ca03020b2fb4082c061020b2024082c00f020b2f9c082c0ab020b282c082cbf3020b0074082c813020b2744082c0a5020b038c082c0ff020b2fa4082c047020b13ac082c013020b2f84082c059020b2fd4082c541020b1524082c1d5020b2d4c082cb1d020b2ff4082c46d020b09b4082c0f5020b0abc082c24b020b2d8c5c640ff89e603fe08080ff821a03fe15080ff909a03fe02480ff818e03a2071c06701c70574071c0230ac502e605280b997da02e603080b9901202e65f380b9801e02e627580b9802602e65f080b9902602e602c80b997ea02e602380b9815602e600e80b98cfa02e624780b98b9a02e64e880b987d602e609580b981ea02e605380b997d202e605c80e381062d2a05ccbe7017302ac05ccbfd0173136405cc3210173060c3f640a793a2029e09580a789d6029e27980a78542029e42680a78492029e28080a78ab2029e06680a7818e029e28580a787a6029e5ff80a78f220052052cbed014b0184052c809014b2f9c052c00f014b13ac052c013014b2f84052c813014b0164052cbf5014b011c052c0ab014b0074052c43f014b1114052c303014b2fa4052c0a7014b280c052cbf3014b2744052c0b9014b0294071c8d901c7033c071cbeb01c7038c072cbe901cb2364072cb1d01cb03d4072c40501cb053c072c78701cb1024072c4c10b3d038e40480e39026038e5f380e38396038e00380e2819f2fa4067cbed019f2364067cb1d019f0074067c813019f003c067ca03019f2fcc067c9d1019f27e4067c9ed019f13ac067cbe7019f033c072c68b01cb2054072c14f01cb20c4072c7a301cb1f7c072c14d0a31033e5f680cf91b2033e28980cf96ba033e51e856e814b011c052cbed014b0164052c061014b0064052c809014b2f9c052c00f014b13ac052c013014b10fc052c0ab014b1114052c0a7014b0074052c813014b280c052cbf3014b2744052c0b9014b282c052d043014b0f34052cbfd014b0914052c4ff014b143c052c511014b0f54052c3d3014b3164052c083014b0294067c0cf01cb2fac072c1cb01cb06cc072c46f01cb0a2c072c7e101cb0dd4072c26101cb0424072c22901cb0044072c0c917fd033e5fe80cf97da033e40480cf89d6033e73780cf900a033e40880cf9026033e5f380cf806a033e0678f00806b2ff401ac0350b7d035e5f6873a806b280c01acf91006b3ce401acbe1006b2fd401ac303006b3b6401acec1006b38ec01acbe9006b169401ac2e3006b0bbc01aced1006b1ab401acd8f006b27e401ac8b9006b122401ac0b5006b096c01ace2d006b391401ace65006b09e401acecd006b1a7401ac3b5006b131401ac6c3006b276c01acf89006b3e7c01acbed006b232c01ac1a5006b0edc01ac6bd006b1bf401ad0b1006b262401ac477006b425c01acfbd006b03d401ac73b006b1cc401acdc3006b1a9401ac697006b26bc01acec9006b) (ReplayFast.packedGroup 6 0x2963e480a58c76029618b80a582d6029615e80a589a6029642980a587ee029617480a58d5602960f8886e81372a640cb408b97ee1eda007c00f17ed020e54e866280ff2fcc03fc1df00ff2a1c03fc1f901b901864358bf480b311ac5fe40358b7e00d202ac6ef0069011e2988047808e14ba024c42700930abc024c12d0093090c024c26d009312941c9404789ce11b2022c1fd055d00f65e5803d8faa00f6411803d97fa00f625e8402806f0bec5a54035879a00d62408484801f2f24007401d89a200760ad801d887e007622285a2801f003c0be4015831e163a007c015001f1e14007401996c61eea00ac40b002b05f400ac00f002b0f0400ac019002b2a7c00acbf3002b2a6400acbe7002b02ac00ac00f002b007400ac9d1002b005401ac035006f14cc01bc03717f900d600a8035806a00f6404803d97ce00f6007803d89d600f6009803d97c200f600e803d803200f625f803d953200f654f803d97e600f64e8803d8f4a00f6548803d992e00f6055803d808a00f62e6803d87d600f601e804797fa011e053804797d2011e58e80478b3a011e3a780478fda011e131804783660a2a01ec597007b00f45f54045802a011600c8045801e011654f804597e6011664b804597ce01160558045887e0116222804580920116007804597ce011600c8045953e01165f98045802a011600e8045953201164e880458156011601b8bfc807b2a6401eca9f007b2fcc01ec9d1007b01dc01eca91007b2a1401ec4b7007b2f9c01ec03d008b11b4022c26d008b0664022c403008b0a2c022c9d7008b098c293403d97ea00f6404803d89d600f65f3803d836600f6145803d93ae00f611d803d88de00f6131803d8ffe00f603d803d926a00f63a9803d96fa1c8201bcbe7006f11c401bc2a1126d005600c8015801e005654f801597e600565f38015815600562a58015806e00565fe8015802a00f6468803d91b200f6023803d97d600f602c8be8802b006400aca91002b007400aca99002b00d400ac00f002b2a7c00acbf3002b202400ac9d1002b2f9c00ac549002b00dc00acbfd002b1fb400ac4eb002b191c00ac3c5002b02ac00ac055002b038c00ac045002b1ff400ac84d002b017c00ac015007b215c01ecbe9007b282c01e4045801e01165f380458156011600c8045953e01165f98045803a011601b80459522011654c804593a201162a4804597fa01163f6804580aa01162a580458a820116022806197d601860628059953e01665f9805986be26ca022c00f008b2f9c022c0ab008b00d4022c809008b0064022cc97008b2a7c022cbf3008b0074022c4eb008b00dc022ca91008b2a64022c9d1008b1524022cbfd008b1fb4022c055008b038c022c54b008b004c022cbe1008b191c022c3d3008b01dc022cbf5008b2a14022c0d7008b055c022c059008b2fa4022cb1d008b097c022405997ce0166055805989e601661818059909a01660898059819a03a202acbfd00ab00b402acbe900ab00f402ac425147900de01a8037803200de5f38037801e00de2a48037953e00de5f98037803a00de54c803793a200de055803788da00de0cc803793ae00de02a8292806b2f9c01ac00f006b00d401bc03700b314cc02cc01900b32a7c02ccbf300b32a6402ccc9700b312dc02cc0ab00b3007402cc4eb00b30164030c5cd00c30fac030c34b00c31ff4030c47100c30a3c030c2a100c32134030c29900c314dc030c199132101665f38059801e016601a8059806e016629980598032016654f805997e6016664b80598156016621f8059888a01265f38049851e012605b884c808b2fa4022c953049500de5fe8037806a00de00c8037953200de25b803797ce00de0558037801e00de00e803789d600de2388037854200de49b8536806b2f9c01ac00f006b152c01ac019006b2a7c01acbf3006b2a6401ac4b7006b02ac01ac01d006b00d401bc50d006f1ff401bc037008b2344022c8d9008b2fac022cbe9008b045c022c84b008900de286803797ce00de2a580378a9200de0558037803a00de024803797d200de31c8037919600de5f58037907600de2fc8037871600de33c803680932ff4024cbe70093152c024c549009313cc024c84d009311b4024c08b00931c54024c38b01cd011e286804797ce011e2a580478a92011e00e8047887e011e2d98047805a011e5f4804791b2011e46580479076011e2fc8037813608a201ac00f006b13ac01acbe7006b152401ac019006b2a7c01acbf3006b2a4401aca99006b12dc01ac0ab006b007401ac035006f00dc023c047009312cc024c7fd00932134024c537009317ac024c7ed0093017c024c01500932fa4024c03d0093109451e4015953e00565f98015878a00561e980158bca005600a873a808f0064023cc97069500de007803797ce00de2a48037803200de54f803797e600de54c8037896e00de5fe8037806e011e25980478ffa011e2c980478792011e136804797ea011e2018047909e270a01bc019006f325c1a54035801e00d6275803597ce00d62a580358a9200d600c8035953e00d65f98035952200d654c8035950a00d664b8035896e00d60558035803a00d62238035887e00d65fa8035805a00d65f48035806a00de15b8037923200de25980378ffa00de4268037878a00de01d80378a6e00de02f8037808e))))) (q (q (q (ReplayFast.packedGroup 6 0xc612d8031852200c659c80318c8e00c62548031858200c615880318dfa00c61b880319b8600c672280318d2e00c637f80319eea00c613f803181fa00c64d780319f0e00c634d80319d9600c67cf80318efa00c634c80319f6a00c635f8031899200c61418031851a00c67c280318dee00c601880359f3600d67d980359f5a00d6357803593c600d63788035877600d61568035a09600d68248035a08e00d614b803588f600d614f80358c2600d634a803580aa00d601a811f8a26047e5ad811f9442047e47e8bb0822f04fc08bc403022f065c080404f8072013e08a804f97ea013e56a804f9582013e47a804f959a013e7de804f9b1e013e014804f8172013e040804f97e6013e5fb804f81aa013e5f5804f905a013e71d804fa086013e007804f9126013e7c8804f9d7e013e858804f9cde013e423804f81ce013e40d804f8ebe013e5f4804f9db6013e3a5804f8cba013e080804f921e013e0b5804f82fe013e021804f8082013e32f804f89da013e5f0804f9f52013e076804f8952013e4d6804f8ff6013e6e1804f81be013e486804f83c6013e79c804f97fa013e01a804f88ee013a08ac0b9022b020408acbf3022b2fdc08ac00f022b224c08ac115022f282c08bc72908b5045605c8115810204565f98115822603c61e480f1911603c6078817a8227003c089c89302272a64089c81301ff065c08040d5801e035644980d5830e035607380d59412035650580d481cf109c073c00f01cf224c073c45b01cf1f3c073c40301cf0abc073c20301cf2fd4073c40f01cf03bc073c64f17c1035600780d5912603560c380d5884e035606a80e797ea039e56080e7855e039e20180e796a6039e0fe80e78202039e02180e783721f0a06ac00f01ab224c06ac18701ab01f406ac0d501cf0394073c0ef01cf193c073cbe101cf010408040e59126039610180e583e20396201845a81ab197406ac34301ab1dd406a40798e9201e603c874a814b2084052c0a5090500e60148039817200e6040803997e600e601c80e5814e03965c080e5971a039607f80e597d6039607280e7811a039e20980e78f222032072c0e701c903fe2e380ff97ee03fe00780ff912603fe05c80ff96c603fe5b280ff820a03fe4b080ff908e03fe5a880ff81fe044e1fe811389ba044e1e4811381be044e5f0811397ea044e076858e820b05a449d40ff801e03fe44980ff87ae03fe41280ff8b621e42073cbf70e810396025810080732fdc01cc00f0073224c01cc029007302e401cc08100732fcc01cc0e50073023401cca0b00731f3c01cc03901cf033c073c0e701ff2fac07fc2df01ff104c40640e7801e039e44980e7884e039e25c80e785be039e5fa80e78b62039e41282ae8073003c01cc893007300a401cc0b900732fdc01cc0e50073282c01cc95500731f3c01ccb510073116c01cc08d0073109c01cc08100732fcc01cc5c90073080c01ccb870073092c01cc4f90073039c01ccbeb007300e407fcacd01ff2c1c07fc0ff020b2fd4082c665020b1e44082c401020b1f44082cb91020b236c082c095020b0b541744039801e00e65c38039840600e64498039908e00e626e8039935a00e65f080398072037a07fcacd01ff2fd407fc38b01ff10f407fc8db01ff046423140e7801e039e01480e78172039e2e480e78406039e21380e79126039e41280e78e96039e33980e797c2039e03a84de81cb02e4072c08101cb2fcc072c40b01cb012c08040dd801e037606e80e58342187206ecbf301bb012c08040cf801e033e44980cf8c3a033e56680cf8956232205ccbc917ed02de4578bea81030cac04040a78b922e02052cb25014b208411b408b80ea022e5f0808b80f609c2022c16b008902065fb87b6807319cc019c95f0e6500a6007802980ae00a6142802997ee00a65e48029970200a6213802981f200a6014803397da00ce4498033811600ce5f980338c3a00ce4ca8033847600ce1218033899e00ce0938033881600ce5f0803380ce00ce037803397ea00ce02d8033909a00ce0768033809a00ce5f58033806600e62098039811a00e639d880c8067003c019c05700672f24019cb810067109c019c12700672134019c05b00670134019cbeb00670854019c62d00670294019c039006700cc040cbff010303a4040c065010100a6048802997ee00a65e48029801e00a602b8029850200a61428029884e00a607c802997da00a64498029970e00a6045802997e600a630e80298052029e4ca80a78476029e12180a7899e029e09380a797c2029e0a080a780ce029e03780a797ea029e07680a78816029e0dc80a7814a029e50580a788b6029e5a880a78f6a029e25f80a78cca029e4af80a78b1e029e2c58852814b016c052cbc9014b003c052c057014b2e1c052c4f9014b0a04052c84d014b0134052cbeb014b07ec052c215014b215c052c065014b1404040c0f1135901365e4804d970e0136457804d96ca01361a1804d97fa01364b0804d846e0136287804d96a2013659285f480532f24014c00f00532fb4014cb87005313e4014c2030053224c014c38b0053267c014ca1700531434014c0a50053282c014c41300533074014c57d00530204014c2e9005306ec014c04d0051029600780a58386029638f80a58c5a02965f080a5808602960cb80a58ee2029620180a59522) (ReplayFast.packedGroup 6 0x2d631480b590822faa022cb39008b0fdc022c9ed008b0bec022cbcb008b224c022c101008b010c022c7c3008b011405ac853016b1aac05ac1f1016b030405acbeb016b0cbc11a4085810a02d61e4817a813b0274084405397ee014e00780539126014e5e580538f9e014e00a80538052014e2138053806e014e22d80538e52014e5fa8053855e014e3af805384da014e25b805396a2014e02980b5824e02d609680b5802602d61b980b581be02d65f080b581da02d604480b5970e02d601680b597d202d606280b5900602d649c846e80a7003c029c89300a7116c029c4b700a72f2c029c7cf00a72d44029c02900a700dc029c42700a70054029c053016b2fd405ac2af016b09b405ac75f016b049c05ac12d016b004c05ac4bf016b037c05acbe1016b06b405ac0ed016b022405acb87016b00b405acbe9016b031405ac81f016b200c05ac939016b214c05ac23b016b11bc05ac6ab016b01ec05ac93506a502264af80898b1e01e6415885280a72f2c029c14700a70214029c3c900a7111c029c43d00a7080c029c8bf00a714e40624037979600de0078037912600de0898037953200da015c0790057014c015c02900572fdc015c4270057033c015c4b5005712e4015c12d00572fd4015c3e300572b04015c42700571374015cbe100572f2c015c00f0057224c015cb5100571f3c015c0df00571e44015c673005706b4015c15700571a34015c005005501e60298079814e01e60148079979601e60078079912601e603c8089896a02260968089816a022617d808996a202263e78088816b00a405ac04b020101e60258079979601e60078079912601e65668079957a01e65fa8079887a01e603c80b5942602d65f480b5903e02d606e80b585f60f5a029c02900a72fdc029c04b00a7109c029cbcb00a7003c029c89300a70054029c1c300a703e4029c19f00a70f8c029c29500a7116c029cb5100a7040c029c4b700a702d4029c0cf00a716b4029c12700a704b4029c20d00a70dcc029c1f500a502d65e580b5801e02d621f80b5817a02d65c380b5934602d650b87b8814f2f2c053c7b717ed02365c0808d971a02362e5808d858e0236332808d806a023626e808d835a02360e3808d8eea02363468be081130f54044c42701131374044cbe101132f2c044c00f0113224c044c089011b2fdc046c665011b00cc046cbf5011b2b04046c0ed011b0abc046c673011b1ccc046c74b011b1974046c95f011b2094046c81f011b078c046cb87011b2fac046cbfd011b16e4046c5d504a100ce0078033899e00ce22380338eea00ce0198b8681032e04040cb8d010313ac01cc3eb0b9900d62678035857e00d6045849280532fcc014cbcb00531edc5fb401586560056007801591260056014801597ee005601a8015802a00e617f80398e6600e633782be802b003c00ac029002b02e400ac035002b029c00acbf7002b020400acbf3002b005401ccb8d0073023401cc413007302d401ccbeb007326cc4064015801e0056014801581720056040801597e600565fb80158072005601a80159362005602a8015a12e00560538015912600567c88015a16200567378015970200565c680158b8e0056078801597ea00567de8015816a00565f580159e0600563f28015905a005609380158372005639980158e96005632e80158baa005607e801581c6005600a810592c204163d5810596c204165ad810597fa041628881058a1e04160058105809e001e5f4800783aa001e1258007800e041607a810588da041629e8be0809f2fac027c101009f0c34027c0f7009f0444270400b83ba002e47a800a802b224c00ac45b002b2d4400ac04f002903f644980fd8cba03f639980fd827e03f600a80fd92c203f65b080fd880603f60cb8100802b224c00ac45b002b2d4400ac647002b12fc00ac403002b037c00ac0150999013e449804f8ebe013e399804f8202013e323804f8082013e02780de816b224c05ac187016b041405acb63016b2d9405ac403016b25845a54055801e01564498055953201564098055969601560cb80559416040201acbf7006b003c01ac893006b00a401ac0b9006b020401acbf3006b00d402ac2ff00ab282402ac73300ab1d2402ac16701cd00d60148035817200d6040803597e600d65fb8035807200d606a803597d600d62138035801e00d64498035806a0156046805594160156209805588b601565a8805581ce015627480558ebe015639980558c8e015606f805593660156406805582b601562e4805580ea01565c3804f92be2f8201ac039006b045401acbf5006b2b5401acac1006b23d401acacd006b425c01acfbd006b00a401ac0b9006b020401acbf3006b2fdc01ac0d5006b2fac01ac82d006b1f9401acf03006b109c01ac00f006b224c01acf91006b42c401ace6f006b013c01ac117006b049c01ac1b9006b197401ac961006b1eac01ac00b006b100c01ac24b00632d4c018c1fd0c6d002e5fb800b93f2002e32e800b8ff6002e4b0800b8e96002e75f800b834a002e152800b9da2002e363800b9c76002e171800b9cc6002e13c800b9d9a002e358800b8d8a002e00580319b1e00c63b38031a08600c640d803182d600c65f480319db600c60808031921e00c634e8031808600c60208031816a00c636180318f8600c65f080318c46)) (q (ReplayFast.packedGroup 6 0x5e5fa80179702005e5c680178102005e2e58017805a005e5fb80178026005e0dc80178a5e005e5f4801797c2005e06f801781da005e4af8017838e005e0528852802300a4008cbcb0023003c008c89300230054008c427002300ac008c011002f00c400bcbf7002f005c01bc2fb006f00dc01ecb7d007b173401ec0d5007b06e401ecbeb007b1d2c01ec65d007b165c01ec961007b2ff401eca21007b040401ec043007b010401ecbe1007b12a401ec157007b134401ec0ef007b049401ec68f007b2fd401ec959007b1d1401ec2a7007b05fc2764037805200de0158037806e00f6213803d802200f65fb803d802e00f6093803d93da00f617d803d814e00f67c8803d979600f6007803d912600f6858803d9cde00f606a803d837200f65f5803d9e0600f632e803d840600f60268b86802f00a400bc037002f00c400bcbf7002f004400bc427002f2f2c00bc00f002f224c00bc015002f116c00bcb51002f1f3c00bc4b7002f1ca400bc647002f2fd400bc9b3002f0abc00bc0df002f061c00bc75f002f2fac00bc733002f197400bc4d1002f005c01ec075007b2e1c01ecbe1007b173401ec6c1007b165c4144031802200c60148031805600c601b8031a12e00c605380319f2200c62138031979600c60078031912600c685880319cde00c601e803185f600c60228031824e00c60298031888e00c65fb803181aa00c60dc803197ea00c67de803197d600c678180318cba00c63f28031905a00c64b08031822e00c63d58031801600c2029cbf700a700a4029c02b00a700dc029c01100a700f4029c9ed00a72f2c029c00f00a72e1c029c42700a70bec029c04500a7049c029c0a700a73e44029c89300a742c4029ce6f00a70354029c1b900a72fac029cf0300a71974026c7e5009b20b4026c961009b0304026c1d3009b2ff4026cfa9009b141c026c049009b2fd4026cfbd009b03f4026c04d0063100c018c031055d0136093804d85f6013684b804d9796002a024c07d009303cc4454045958201161008202807b109c01ecbcb007b003c01ec893007b116c01ecb51007b039c01ec4b7007b0fdc01ec187007b1d7c01ec81b007b2fac01ec733007b2fa401ec729007b191c01ec713007b2fd401ecbf7007b037c01ec1ad007b005c01ecb87007b16e401ec03d008b1a34022cbe1008b01d4022c041008b25c4022c413020100f6511803d944200f61ed803d861a2ff200bc00f002f257c00bcb91002f2f8400bc5d117f9004601480118056004601b8011884e00465e58011801e00464498011802a004607c80118022005e5fb8017809a005e17d8017824e005e00980178372005e042801797c2005e5fa801795aa005e01e80178b9a005e0228017802e01265f48049818a01260ea80498b2e012649c804997d6012612e8796802f2fdc00bc101002f005c024c303009304b4024c37907f5011607580458e46055a01ecbf5007b109c01ec127007b2fdc01ecbcb007b224c01ecb87007b13e401ec045007b2fa401ec0c5007b075401ec939007b0abc01ec049007b08ec01ec26d007b207c01ec3d5007b316401ec07b007b11b401ec853007b11bc01ec16900790116560804585f601165fb8045884e01165e580459126011602280538662014e20180538c8e014e00b8053800a014e4b0805382d201e2026c029009b00dc026c011009b2fdc026cbcb009b109c026c00f009b224c026c015009b116c026cb51009b1f3c026c955009b004c026c1b9009b0214026c647009b2f84026c73b009b2fd4026c0df009b055c026cac1009b0abc026c0ed009b0224026cb87009b1734026c0eb009b0134029c30300a7105c00b404d97960136449804d97d20136062804d8812013631c804d903e01362cb804d8f1e01361f281ae802f040400bc303002f0dd41fd401197ee0046029801185f600465e580118052004601b8011814e00462138011801e00464498011802a00460938011810a00465fa801195aa00465608011802e00460168011888a00465be8011887e00465f48011818a00460ea80118a22004649c80118a1e0046125801184760046024801184da0046033801180de004662c801190060046237801186ea00460848011802201365ff804d817e01360648228802f005400bc029002f00dc00bcbcb002f014c00bc085002f2fd400bcac1002f2b5400bc427002f004c00bcbe1002f003c00bc1b9002f049c00bc2fb002f224c00bcb87002f013400bc331002f12dc00bc403002f12fc00bc26d002f005c05acbe9016b031405ac409016b207c05ac939016b11b405ac74d016b214c05ac23b016b11bc05ac13b016b01ec01ec935007b0ae44b040178c8e005e1e98017878a005e25b80178202005e4268017821a005e1ba8017818e005e00b803d836600f601e80b5889a03a200bcbcb002f2e1c00bc4f9002f10ec00bc295002f11bc00bc017016b02dc05ac2a30bcd01365e5804d801e01365c3804d89f2013600a804d80520136015804d806e0136029804d810a01365fa804d9582013656a804d884e0136009804d97c201360dc804d824e01364fc804d85f60136449804d96720136022804d97d20136062804d83aa0136204804d8a22013649c804d8496013632a804d84760136121804d903e0136021804d80ce0136037804d90a60136084804d809a) (q (ReplayFast.packedGroup 6 0x1e026800780a6001e02a8007930e001e1738007828a001a02ac00f00ab005c02ac89300ab2fdc02ac71700ab19d402ac73300ab2f8402ac18b00ab2a6422d4007801e001e4498007930e001e497800785d6001e3a580078502001a029cbeb00a70004029c5c300a7012c029c5bd00a71ccc029c15d00a708bc029c2d5052900c65e88031801e00c600b8031959e00c65f58031809e00c6407803197ee00c65c6803189f200c638d8031808a00c62008031912600c615d803197e600c60188053807e014e4b880538996014e04d8098807f2e3401fc4f9007f00fc007404f801e013e4498778809b0114026c00f009b2fac026c401009b2b3c026c80f009b2f44026c07b009b01f4026c143009b261c026cbf5009b0364173404b801e012e000804b8266012e4978852808b003c022c017008b224c022c80f008b2f44022c177008b2fdc022c2bb008b1174022cbf3008b026c022c779008b0404022ca0b008b116c54c403f808a00fa023c095013901160a0804584660b9a01fcb8d007f13e401fc4d1007f08cc01fc239007f24bc01fc2eb007f002c01fc2810e9500c60078031800200c62e1803190a600c62688031846624ba00bc00f002f224c00bc177002f003c00bc03f002f1de400bc031002f1da400bc017008b0404022c043122500fe5fb87408063005c018c031007f19ac01fc779007f2f8401fc8c5007f2fcc01fcbf7007f1b8c01fc07d007f00fc022c4d10e7500fe223850480632fdc3a04017901e005e0078017807e005e3b48017808a005e20d80178ef2005e5f980178062005e3c88017953a005e5f0801780ea005a022c03f008b003c022c3f1008b106c5f9403f808a00fe20d803f8ef200fe5fb803f8f2200fe5f9803f807e011e5f080478dc6011e0778504808b2fdc3a0403f80ea00fe054803f82b600fe268803f81c200fa01ec347069500e607f800e806b1b9411b4031911e00c63b880318cae020a00fca9d003f003c00fc427003f2b3400fcabd003f2b2400fc833003f206400fc08f003f2fd400fc87f003f20f400fc043003f09dc00fc775003f18f400fcbe1003f007c018c34d07cd00a60148031815e00c60558031815200c65f089c08053003c014c89300532a64014c02900630bec018c031006b204c01ac197020100c654c8031805200c65f9803194062fda014c00f0053224c014c015005300a4018c41b0063204c018c197020100a6409802997e600a60188029805200d601c8035801e00d6449803597a200d65ab803597ee00d64da80358e3a00d638d8035806a00f65c6803d8cca00f63c8803d83e600f63ba803d841200f60d6803d838e00f6077803d8e9600f632e803d91ce00f611b803d97ea00f60b5803d86ae092a01cc031007300a401cc00f0073224c01ccbd100732d5c01ccbf70073003c01cc89300732f4401cc9b500731a1401cc73b0073023426840298c3a00a6566802997ea00a6409802980fa00a60078029912600a63ba80298e6600a65e8802996ae00a60148039927a00e622380398cca00e63c88039970e00e60ad803992be00e62198be0806300e4018c031007b1dd401ec03517ed00c601c8031801e00c6449803197ee00c601a8031833e00c60d8803080732b3401cc3e10073003c01cc8930073109c01cc8e100730bd401cc01300731dd4018c7b317c100a62688712802f056c00bc43309a100561958015801e00564498015800600560578015815600563998015815200565f0877080070cac001400b80162e02008c2bf001700e45c640038006002e5fb874080070054001c0110007000c003cbcb0101000e00b800385f6000e00180078022001e01480079796001e00780079126001e85880079cde001e01880079702001e5c6800797ee001e22380078b96001e22280078b72001e3db800793f2001e5fa80079f7a001e02a80079f22001e84b80078372001e4e880078e96001e32e800781fa001e4b0800784ea001e5b0800796ca001e5ad80078f56001e5f580079e06001e5fe8007905a001e2ea80078a1e001e28880078016001e003803d97d600f6186803d82a2013a01bc041006f065c01bcbe1006f100c01bc2250abd00c600b803185f600c601480318096040200bc003002f004400bcbcb002f003c00bc893002f005400bc45b002f2d4400bc081002f2a6400bc4b7002f2f2c00bc00f002f224c00bcb81002f2e3400bcbf7002f172c00bc4bf002f06e400bc665002f1ccc00bcb91002f257c00bcbfd002f0d9c5f040038022000e01480039796000e00780039126000e00a8003802e000e17d80038386000e5c08003971a000e0408003888e000e2e58003805a000e222800397ee000e21f800397ea000e00980038372000e5f4800393f2000e5f0800381ea000e1a08003800600c659c8031897e00c62af8031844a00c60e98031881200c64b08031814a00c60a4885280072f2c001c08100072e04001c5cb0007049c001cbf5000703d4001cbe900072d4c001cb1d00072ff4001c507000724e4001c23b0007090c001c07b0007000c018cbeb00630fa4018c21500631294018c46f006304bc023400397d2000e5e58003971a000e465800396c6000e20480028057273c50b40178022005e01480179796005e00780179126005e00a801788b6005e5a88017896e005e39480179532) (ReplayFast.packedGroup 6 0x1ccc040c16b010307a4040c24b01030abc040c203010324fc040c9470101022e007808b80ea022e5f0808b8ee2022e037808b80fa022e5f5808b8a1a022e5fb808b97a6022e003808b80a6022e045809f80f2027e355809f884e027e096809f8a6e027e032809f97fe027e108809f8a22027e02e809f8a2e027e5fe809f9402027e0f1809f85d6027e2ef82bc802f034c00bcbeb002f2f4c00bc971002f2e1c00bc2bf002f13e400bc427002f099c00bc23f002f087400bc211002f240c00bc7d3002f009c00bc0170a6d020e00780839416020e20d808388be020e5f9808380f6020e03a808380fa020e029808397c2020e5fa80838d82020a00dc00f003705dc00dcbe90037143400dc0930037013400dc8c10037006c04fc097013f12dc04fc4b1013f125c04fc4a3013f040404fc043013f1f0404fc7bf013f1dd404fc773013f1dc404fc89b013f2f8404fc2bd013f01d40944093801e024e05780938156142200dc8d10037230400dcbe90037027400dcbf700372f4c00dc00f003705dc00dc50d0037013400dc0070037025c00dc5910037040400dc107003726b400dc0270037006c049c07501272f84049c337012706ec049c77101271c54049c545012714fc049c03d170d006e063801b97a6006e4d6801b91a2006e5fe801b9182006e286801b85b6006e38a801b8a8a006e29f801b8126006e4fe801b8a1e006e5c3801b89f2006a04bc8cd012f233c04bc09d012f2fdc04bcbd3012f003c04bc177012f282c04bc41b012f2fcc04bc09f012f01ec04bc075012f01f404bc089012f2f8404bcbf5012f1dc404bc923012f194c04bc743012f059404bc9a7012f02c404b409f882a027e20c809f91a2027e460809f82ee027e286809f85b6027e114809f8a9e056a04ecbf70e75026e27c809b8c722e12023c04712e1023e03a808f92022f82030c4af00c32fcc030c4a300c3125c030cbf700c3003c030c0f300c30184047c6dd011f109c047c4eb011f13bc047c49b011f2f84047c213011f1aac047409596c602565b286da811f157c047c1d309a902365f9808d80f6023603e808d80ea02365fa808d97c202364d3808d8cae0236491808d84e202363e1808d8c7e0236395808d958202360b681fe80c3128c030c49700c312bc030c4b700c303cc030c6dd00c313bc030c49b00c301845f0408980fa02265fa80899582022a041c1650107269c041c65301071aac010405997ea01664738059864a016604580598f0e0aba029c00f00a701d4029c5db0f7901365fb87408097100c5ab40458366192201cc00f007300e4022c1b9008b2d64022c427071d01060bf80418202010638f80418086147201cc00f00731d7c01cc77100731dcc01cc1b900732f8401cc24b0073139c01cc075007309dc36e401b97fa006e447801b8a1a006e453801b87be006e3a5801b8a22006e28f801b8eea006e3b8801b80360902003c00f000f224c003401f80a6013200bc0650bc9002e21a8664800f05dc003cbd1000f2fdc003c00b000f0aec003cbf3000f001c00bc741002f003c00bc813002f2a6400bc09b002f127400bca0b002f18b400bc001002f003c00bc0450e65002e5fb800b8e82002e39d800b80b2002e5f5800b802e002e00f800b97c2002e003800b8002002e5e8800b801e002e3b8800b8e66002e0058039833e00e630e893e803f19ac00fc0a90709005e02c801797d6005e00380178002005e5fb80178e76005e5e88017801e005e4098017802e007e00f803997c200e63b880398e6600e64298039815600e62ea80398ca600e647b8039957a00e61018039927e00e60258039810600e61158294803f204c00fc059003f2fac00fc007003f2fdc00fc741003f1cec00fcbd1003f01d400fc0a9003f020c00fc4d1003f056c00fc385003f28a400fcb81003f048c00fc119003f2fd400fc8c3003f01cc00fcbe9003f007c01ccbf30073010401cc42b0071020e2e184d080b3001c02cc00100b32fdc02cc74100b32f4402cc00f00b3204c02cc05901070aec041ca9901072fcc041c49d0107065c041ca0b010718b4041c101010702a4041c9c117c101660038059902600a630780298c020162003cbf7000f1d04003c007005101e636084ac80ab0e0426a4035970e00d6101803596ca00d2029c0ad00a7110c268404f8476013e27380da809b0554026c4e9009b027c0ad40458a5206e2018c19b006306dc12440178a1a005e193834a8017003c005c7330017214c005c0ab0017067c005c2630529001e003800b801e1da2003c177000f003c003cbd1000f2b3c003c017000f0114003cbf7000f001c005c0310017224c005c2bb00172fcc005c80f00170134005c00b009f1c6c027cb8d009f1114027c43f009f2d8c027c4cb009f026c027c04f00a71fdc029c07b00a722540ad404f8f9a013e459804f87ae013e3a5804f941618ba005c04d001700c4005c00b09a101365fb873a8017003c005cbd100172b3c005c04500172fdc005c00700170134005c8930017203c005c07b001701f4005c23900171fdc005cbf5001710dc005c7bb0017002c027c8b313e10136518804d8bfe1c6a018c00f0063224c3bc400782ee001e0278007808a001e007800797d6001e200800797a2001e449800797ee001e5678007901e001e38d8007971a001e27c80078062)))) (q (q (ReplayFast.packedGroup 6 0x2ff4018c8af00632d74018cb8d006300c4045cbf5011703bc045c0d701171c4c045c9190e6500c65fe803180a200c65fb8031801e00c60be8031812600c649080318062022e0c3808b904a022e3eb808b8362022e18d808b9302022e25d897080632ff4018cb5d00632f4c018c2af00631304018c277006323e4018c4c3006300c4045c249011706b4045ca2101172f84045c1b30d1900ce11d80338a5e00ce1ea80338a6e00ce224803386ce00ce49c8033940600ce391803397c200ce268803386de00ce2478033892200ce0198bf4805f010c017c0a1005f19b4017c099005f042c017c419005f230c017c5e5005f00bc38a403597d600d63968035842e00d60c780348103106c040c37d02010166007805997ee016602781b8803705f400dc01b11f90096007802580ea00965f080258ee2009603e8025811a2fd200dc00f0037024c00dc01b004b232c012cbeb004b009402cc06900b301d402ccbe100b31dc402cc00700b32fdc02cc04f00b3236402ccbfd00b3013402ccbd300b3194c02cc08b00b3024c02cc10100b3041c02cc00d00b301d402ccbe100b3194c02cc00f00b31dc402cc07d00b32fd402cc06700b301ec02cc52f00b3024402cc3d500b3031c02cc0cb00b30164040c8c501032fcc040c08901032484040c92301031c04040c40901030c64040c63f010305fc040cb3b0e990166049805980ea01665f080598ca6016600780598ee2016603e805997ea016602c80818f8a02063e4808197e602060f780818f0e02061578081806e2e32034cbf700d32f4c034c73b01050096012817c808f232c023cbeb008f2364023c50d008f2fdc023cbd3008f2e04023c09b008d00960128069901201a60078069810201a6034808f896e023e257808f8962023e5f9808f8cda17ca034c08100d3006c034c8d900d32ff4034c8cb00d32fac034c09300d30134034cbf700d32f4c034c00700d30404034c10700d301a4047c00d011f1344047c15b011f021c047c11d011f023c048c52f012314dc048c0271379023e213808f8b962e02040c01b0103232c040cbeb0103024c040c9c70103056c034cbf70e7500965fb8025801e0096049802580360096465802597d600960038025809e009646c802597fa009602680258372009611f8025847600960308025843a009610880258436009610a80258e72009629780258a6e00961b3802588da00963a580258e660096032802597c200960d1802590aa009635c802589a200960ad802588be009604380258246009647e802591ce00963e4802597e60096021802587a602ea00dc0250037006c034c17700d32024034c00f00d3024c034c04d00d301a4040cbeb0103023c040c1010103010c040c0970103006c040c025010301a4040c8090101023e5fb808f82ee023e39d808f8126023e20d808f8832023e20a808f811e2fca034c02500d32fdc034cbd300d3006c034c17700d32024034c00f00d31da4034cbe900d3024c034c04d00d3001c034c8c100d32344034cbfd00d30244034c10100d3041c034c04300d3031c034c0cd00d301a404bc4b7012f12c42f940698b2201a6034809797ea025e21b80978f76025e453894280d301a421040918126025a012c02501232fdc048cbd30123006c048c17701232024048c00f012312c4048c4b7012317cc048c4af01232fcc048c66d012315e4048c76901231434048c09301230294048cbeb01231cec04840a5801e029600d80a5804a02960bb80a59012029625880a5896e02962f980a5895e02965f980a58cda02960498096813b034c04ec0c3013b251c04ec8c3133502462688091801e024620c8091882a0246048809d92e2027621e899a81232fa4048c715012308a4048c4f5012319443a5402597ee00965e98025803600960bb802597d200960498025809a009604e8025804a02465f5809188be0246268809182b602460838091928e024621b8091823202460698726804b001c012cbf7004b013c012c537004b14bc012c01b004b2fa4012c09d004b2f4c012c177004b1434012c093004b0134012c8c1004b2344012c097004b1644012cbfd004b0b6c012c101004b041c012c511004b22fc012c027004b0244012c53f004b055c012c4370049013e213804f89d60afa022c04f008b066402240618946018624b806180c2029632480a592521cca04fcbe1013f1aac04fc853013f057c321401b803623f2046c4b7011b12bc046c4b1011b2fcc046c9210119006e5f4801b8a1a006e007801b8126006e026801b97ee006e5e9801b800e006e0bb801b813a006e00d809f97d6027e469809f8106027e080809f820e027e021809f802e027e03a809f97c2027e3b8809f8102022e25b808b89621efa040c00f010301d4040cbe101031dc4040c07d01032fd4040c06f010301ec040cbe901030134040cbf701032f4c040c1770103024c040c09d01032fac040c0830103041c040c0cd0103031c040c1010103010c040c8d30103001c040c08b01032fcc040c8c50103065c040c7c90103020404fc6c1013f1aac04fc09f014b1574052cbfd014b078c052cbd3014b2d14052c0df014b14bc052c12d014b13ac5c0409f8b22027e4d6809f968a027e1e2809f81be027e5ff809f83c6027e21a809f97fa027e28887f0810307bc040c00f0103214c040c5a10103) (q (ReplayFast.packedGroup 6 0x86013802184a6008601d8021819600860bc80219022008601a802197e6008646280218042008e40f80238f0e1d42010c02300430084028c1ed0ea900d6007803580a600d60448035907e2532019c5e500670acc019c05b00671644019c285048500c6006803180fa00c6297803180ea00c65f08031804e00c629b803180ca00c61ea803180de00c60338031801e00c640d80318e6600c601180318d8200c63c9803183ae00c60d580318a2200c604880318bca00c6065803196461d52013cbf5004f01ec013c68f004f24cc3c1402380fa008e5fa8023855e008e12580238ada008e1128b8c804301f4010cbf500431e4c010c52500430abc2b6400b97ea002e217800b903a002e1a1800b90a6002e329800b8d82002e010800b81a2002e121800b80b6002e2f2800b8046002e5f9800b8016009e490802785b2009e04a80278aaa0a52011c81d0047106c011c101004703dc011c0cb00472784011c95700471774011c78700470fdc011c2af0047146c2c8400b8d82002e40e800b97e6002e490800b9246002e04a800b80fe253a004c01d00132fdc004cbd30013003c004c01b001305f4004c09300130134004c00900172024005c06b00171cec005c17900171344005c15b0017002c011c40117d5002e070800b80d6002e007800b8ed2002e0be800b8126002e403800b903a002e169800b92ce002e0b1800b9702002e223800b888a002e44a800b8086002e1fa800b8be6002e548863a80130074004cbf700132f4c004c01b001305f4004c09300130134004c0070013013c004c031001308ec004c23f00130144004c9030013002c004c00900472fac011c06100470844011c21b004714dc011c06500471cec011c0830047021c011c1010047041c011c0270629005e5ac89c2801308fc004c23b00130144004c90300130f54004c17d0013024c004c00f001310bc004c81d0013004c004c19f0013214c004cbe100131aac004c6b900131b04004c6530013056c004c91d00130344004c94b0013049c004c537001306f4004c23700132fcc004c4b700131f4c004c7930013064c004c009002f24ac32a400b800e002e5fb800b809e002e11f800b97a6002e0be800b8126002e026800b802e002e026800b8036002e018800b800e002e007800b97ee002e027800b803a002e11f800b8476002e028800b9206002e1ea800b97a6002e0be800b8126002e217800b903a002e011800b8362002e18d800b90a6002e257800b80c2002e3e9800b8a42002e5f0800b8d72002e5f9800b8262002e111800b89a2002e0ad800b9302002e3ad800b8236002e0a5800b888a002a018c00f00632fdc018c04f0371007600e803197d200c65fb803197a600c600d8031806200ce404803380d600ce0bc80338c8200ce3dd803380fa2fd2018c01d006301ec018cbe900632fdc018cbd30063003c018c01b006305f4018c09300630134018c0070063013c018c075006301f4018c067006301bc018c025006314bc018c53700632f84018c1b900630f54018c0650063194c018c09f00630084018c5e50063017c018c05b00631444018c05d0063145c018c3370063090c018c723006300c4019cbeb0067020c019c02f006713e4019cb870067166c019c5b50b2100be175802f925e00ba018c4c300630fdc018c34900630af4017c27b0e9500865fa8021909a0086083802197e60086505802182ca008603c8020803b2fa400ecbf7003b2f4c00ec01b003b05f400ec093003b0074017c809005f01ac017c73b005f05e4017c4d1005f1904017c7bb005f08045c3401d97d200765fb801d97a6007600d801d82fa0076049801d809a0076027801d80b20076018801d80c200765f5801d8476007611f801d80a200763e9801d8446007600e802f97fa00be457802f96ba00be3ac802f91be00be21f802f888a00be039802f823600be0ce815a803b003c00ec007003b2fdc00ec04f003b08fc00ec031003b08ec00ec051003b1f4c00ec131003b002400ec4a3003b227c00ec521003b125c00ec20f003b05f400ec093003b12bc00ecbf3003b016400ec061003b12c400ec4b7003b013400ecbe9003b157400ec449003b1c8c00ec4d1003b056c00ec0e1003b01cc00ec02f003b251c00ec01d006703bc019c10b0067028c019cbf50067010c019c92100670c5c3e1402f97ee00be1ea802f97d600be5f9802f801e00be027802f97a600be0be802f812600be026802f970200be457802f8bee00be031802f801600be5f0802f932a00be32e802f806600be02a802f924200be0f5802f97ea00be10b802f879e00ba005c343001701e4005c055001500ce5f5803397e600ce0c380338cba00ce399803380aa00ce3328033806a00ce21a8033808600ce139889480630164018c00700632fdc018c04f00632fa4018cbd3006305f4018c09300630134018c23f0063008c00bcbeb002f0bc400bc21b002f1c8c00bc15b002f020c00bc2cb002f040400bc017020d008e003802397ee008e02780238a6e008e11f802380b6008e297802380ca008e0be80238126008e02680238062008e5f98023909a008e1e980238bca008e011803382b61cea018c00700632fdc018c04f006308fc018c423006308ec018cbd30063006c018c17d0063024c018c537006314bc018c04d00630204018c0330063) (ReplayFast.packedGroup 6 0x7e076801f81ea007e5f4801f8a56007e429801f8006007e5e9801f8f6e007e5f9801f8126007e5c3801f8406007e27c801f8046007e5fe801f861a007e2db801f84a2007e00f802984ce00a60a8802989c200a61088029882e00a60b98029827200a611d8029808a00a624c8029867e043a011c2a700472d6c011c82b0321007e5f4801f861a007e2db801f84a2007e133801f82a2007e270801f843a007e108801f882e007e088801f821a007e00f802382a6104200fc3d30555000e007800397ee000e0048003809e000e00d80038372000e5e980038f6e000e5f980038126000e5f480038046000e404800382ee000e1ff80038006007e5fa801f803e00a6000802985fe008603b8020803f214c00fc8b7003f22a400fcb87003f1ff4035400397ee000e5e980038046000e0bb8003801e000e0048003809e000e00d80038372000e04980038f76000e00f8003800600a64588029800200a65fe802980e201aa011c00f0047001c011cbf700470024011c04f0047006c011c1b900472f4c011c7b700472fcc011c02300532fd4014c3c900531f44014c2d900530b3c014c02500531ccc013c001004f169c0244025899e009609e8025836603ea011c0090047007c011c001004700540be401f97ee007e007801f8012007e027801f8372007e049801f97a6007e00f802397fa008e0be800280431274010c1970043282c080401b801e006e5fb801b8012006e027801b97d6006e5e9801b8f6e006e049801b97e6006e010801b96ba006e0be801b8046006e001801b97ea006e03e801b8792006e00d80258fd200965f080258686009601280278e66009e25480278002009e077802780ee009e0f8849c804b05f4012c4d1004b2e34012c91901ad000e5ae8003801e000e3dd80039386000e5c680038006009656a8025800200960f082a6804706e40074021801e0086004802197ee00865e980218f6e00865f98021812600860038021809e00865f5802197fa008601080238792008e2088023896e008e2528023850e008e24e80239416008e00f80238002008e0bd80239012008e0bb80b280432ff4010c00f00430024010cbf700432f4c010c7b700432fcc010cbeb00432fa4010cbf50043007c010c00100430bfc010c021004710dc011c76900472024011c17700472b74011c7bb00470044011c44900790046007801197ee0046027801197a6004602b8011805a0042010cbeb00432ff4010c01f00430024010c0010043024c010c00302f9007e007801f8012007e5fb801f97a6007e3db801f97e6007e049801f800e007e027801f803e008642980218e6600861318021904e0086412802181ca00862fe802180ae0086093802192720a5200fc00f003f2fdc00fc04f03710026007800997ee0026004801f97a6007e307801f8c02007e5fe801f803e008623c80218c120086000802180460086404802197d6008601c802190a600864108021903e00861018021970e00865ad802192c2008658e804a803f008400fcbf5003f2fa400fc009003f183c00fc001003f2fdc00fc025003f0d1400fc01f004f05dc013c765063500960048025804600965f58025804200965fa802580fa00965fb802597d20096300802597fa009630480258002009601c80258e6608f2011c00900471804011cbfd00471824011cbf700472f4c4574021801200860078021800e0086300802197fa008630480218faa00865f5802197ee00865e98021970e008627c8021857e008621b8021809e00865f4802198da008600080218126008601c802190a60086399802184d60086010802380a6008e5f980238836008e01180258876009612180258a8600961f3802582fa009613b80258e82009602082ae80472fcc011c06f0047019c011cbeb0047003c011c22b00470664011c2e5004700bc011c06d00470444011c13900470c24011c10d17fd0086007802197ee00860048021809e0086300802197fa008630480218faa00865f5802197a6008621b80218002008601c80218e660086009802197c2008642980218126008615f8021808a008613b8021855e00860bf80218a3a0086329817c803f002400fc07d003f2fdc00fc809003f05dc00fc029003f2fac00fc73b003d0076057801d81561cca00dc447115d0036213800d8b960afa005c77900172fdc005c4d10e7500265fb800997a6002600d800980160026035800982fa0026004800d866e0036049800d809a0036003800d809e003603a800d80fa0036033800d804a0036297800d8a6e00365f0800d80ca003602f800d8dc600365f9800d8836215a005c01b00170074005c009001701ec005cbf700172f4c005c00f001705f4005c09300170134005c0070017013c005c075001701f4005c067001701bc005c025001714bc005c537001706e4005cbe100172fd4005c3d500170194005c00b001b2fac006c069001b194c006c101001b041c006c09f001b0034010c02100472ffc011c0910047145c011c0ed035500860078021803a008600d802180120086003802197ee0086027802180ce00860378021804a008629b80218a5e008603280218126008603e802197a600860be8021809a008603d80218372008603a802197c200861ea8021801600865f5802180d200860838021820200863298021813e008601880218066))) (q (ReplayFast.packedGroup 5 0x2fdc00ccbd30033003c00cc0090033000c00cc00500332fd400cc0110033202400cc7b700332fcc00cc17700332b7400cc7bb0033271400cc02b0033005c00cca910033010c00cc0370033079431d401797ee005e5e9801782ee005e3bc801780d6005e3b280178716005e2868017807e011a009cbf700272f4c009c00f00270024009c00300270014009cbf5002710dc009c01100272024009c7b700272fcc009c17700272b74009c7bb00271de4009c8cb00272074009c9df00270064009c41f00272d74009c18900271d04009c05700272ff4009c84d00271124009c7ef00270b44009c75100271e1c009c409002700dc009c7e70027282c3174011801e00463b4800597ea00160be8005801e00165fb8005801200160278005837200165e98005800600160ea8005802a0016000800590a600163998005903e00160098005855e00165f08005857e001600280118bfa0312001c00f00070024001cbf700072f4c001c7b700072fcc001c0930007006c001c04f000706e4001c0030023005c008c809002305dc008c01f00230004008c2ff00230084008c00f0023006c008cbf700230024008c04f002306e4008c0030023005c008c01f00230bfc008c0010023024c008cbd3002305dc008cbe900232024008c3ff00231edc008cbf300232fd4008c7bb00232b74008c437002313e4008c01100471d2c011c5d500471384011c5470047048c011c46301f9007e007801f97d2007e5fb801f97a6007e404801f87fe007e0bb801f8012007e3db801f97e6007e049801f8e66007e295801f803e008e5fa802380fa008e0058023887a008e04e80238886008e48b8023839a213200fc7bb003f10dc00fc4f9003f015c00fc2eb003f08bc21d40178036005e003801797ee005e0048017809e005e5e980178f6e005e5f98017802e007e5fa801f8792007e013801f801e007e003801f97ee007e004801f809e007e00d801f802e007e5fa801f8fa2007e267801f8372007e5e9801f8f6e007e5f9801f8126007e5f4801f8e66007e295801f82c2007e012801f810a007e193801f82fa007e165801f8e46236a00bc009002f005c00fc001003f00540be4017801e005e5fb8017809e005e0dc801797d2005e39980178026005e5f08017803e005e0be80058012001607a8005801e0016399800590a60016049800597ee00165e98005802a00162fe800597fa00160028017802e0a9a002c5fd000b2ff4002c0ed000b1edc002cbf3000b20ac002c191000b27a4002c00500470104011c4170605007e007801f97ee007e004801f800e007e027801f8036007e0dc801f8e66007e009801f97c2) (q (ReplayFast.packedGroup 4 0x2e03e800b97ee002e5e9800b83aa002e0bb800b90c2002e5c0800b888e002a008c00f00232fdc008c04f0371001e0028007801a001e03e8007801e001e003801197ee00460048011809e00460008011800600465e980118022004e2678013847e004e3db80138372004e0d980138332004e5f9801390a6004e40e80139042004e5f5801387ce004e09e80138a0e004e401801397fa004e218801396b6004e4fc819080231ccc008c775099d003600a800d80120036003800d97ee0036009800d8022003600e800d800a00365e9800d8f6e00360bb800d97e6003625c800d8e76003600680178472134200ac013002b002400ac011002b007400ac005002b000c00acbf7002b202400ac077002b127400ac7c5044d004e0048013802a05f2008c0050023003c008c7750023133c3b44005800600160078005801200165fb800597a600165fa8005800a00463dd8011886e004600880138026005e00080178bfa005e429801797fa005e41080178862005e5ad896080272fdc009cbd300272fd4009c005002710dc009c4eb00270024009cbf70027004c00bc4bf002f127452040138022004e5fb8013801e004e5fa8013800a004e56e80138006004e0bb80138026005e5f580178032005e1fa8017802e006e20083368033004c00ccbeb0033) (ReplayFast.packedGroup 2 0x2fa00060018001800200165f180058e762fda001cbed00070cd4001c32b00070c8c001c32700071204001c785060100060078001912600060078001800600060048001801a00060008005802200164298005903e00160038005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000010000000100002020000000000020001000000001101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000010000000100002020000000000020001000000001101200002000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000010000000100002020000000000020001000000001101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 60, 96, 113, 161, 169, 188, 220, 244, 249, 253] 0x2210000010000000100002020000000000020001000000001101200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
