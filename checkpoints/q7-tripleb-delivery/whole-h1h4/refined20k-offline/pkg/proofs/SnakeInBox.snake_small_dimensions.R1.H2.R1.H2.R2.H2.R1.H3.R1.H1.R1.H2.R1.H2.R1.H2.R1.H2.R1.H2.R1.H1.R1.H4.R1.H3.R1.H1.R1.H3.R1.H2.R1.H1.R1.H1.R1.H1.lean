import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x120810)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe3dc037e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x103145) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc59893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4d81f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd7da8248)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762b4558a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b454831) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd0d9a244)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe95cb252)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12689c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11e80c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x6a054)) (.fork (leaf 0x17e2c4578a7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf8dea25a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121892)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc6250)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846e8d1)) (.fork (leaf 0x108175) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdbdb024a)) (leaf 0x1181cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbdd742e6)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf4de2258)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd45a1246)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c53867)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xed5d3254)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3945a8a5)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16629c51883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a25449815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11f80e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfc5f13e0)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcad8e240)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1288a0)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x20238440861)) (.fork (leaf 0x10f1b3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd9dac248)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbbd702de)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023f478881)) (.fork (leaf 0x1762bc5582b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12c828)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd259d338)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1962ac45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xeb5cf252)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639471863)) (.fork (leaf 0x1021e43a869) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c48821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdfdb824c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c64869)) (.fork (leaf 0x1a62cc49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c868))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1cc29833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023c4778e9)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xced96242)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc8250)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc39867) (leaf 0x134838))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12d8aa)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (.fork (leaf 0x1e62d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd5da4346)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xeedd63aa)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021f43683d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1622bc568ab)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10e195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc758723e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x19222424809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc9d8c240)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239462865)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x142854))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd8daa248)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb9d6c236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 7 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe618c29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c244)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622a453889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xea5cd252)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b875) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc4b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x73066)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12e82c)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xea1cc31833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1de33c5786f)) (.fork (leaf 0x10d197) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcdd94242)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdc5b124a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf5de4258)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141852))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd55a3246)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x103153) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22e454889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xee5d5254)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239471865)) (.fork (leaf 0x104a07) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c578a7)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc658523e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfcdf23e2)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcbd9031e)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe65c5250)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x101147) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc52895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12589a)) (leaf 0x3943a86d0cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023f460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf3de0258)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x123816)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12a8a4)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe05b9370)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc4581300)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc4782f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfbdf025c)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122814)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129822)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d239c72869)) (.fork (leaf 0x12e25449883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xda19426845)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x124818)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb7d68236)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45588b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12b8a6)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2ec578ab)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe35bf37c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc7d8830e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfedf63ea)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x120890)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d2394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe45c124e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb956b236)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b45588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf15db256)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x105603262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd159b244)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb155b2b4)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15229c52889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe9dcc252)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc53837) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdedb624c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e88c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x72064)) (.fork (leaf 0x1622bc5388f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xf95eb25a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c4578a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xcd593242)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xe6dc638a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdbdb035e)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf55e3258)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1141dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd4da2246)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x101153) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x110a1f)) (.fork (leaf 0x1d22c454889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xeddd4254)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d2394718a5)) (.fork (leaf 0x102a03) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17e2dc578a7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11f88e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf225c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63746d8cb)) (.fork (leaf 0x10416f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcb58f240)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da39462865)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe5dc4250)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2d459895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0x13e25c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12581a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x2023f470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c8a8)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd2d9e33a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12a824)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f821) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc3d802fe)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xfb5ef3dc)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcf597242)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe7dc838e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdcdb2362)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5a034)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf75e725a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (.fork (leaf 0x1762dc598a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd65a5348)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11b806)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12b826)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3746d89b)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xca58d240)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239452865)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x128820)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e638c69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd95ab248)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xba56d236)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xf25dd256)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 18 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c336)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x19626c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb255d2b8)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeadce252)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc59897) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdf5b736c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc357f23c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7506a)) (.fork (leaf 0x17e2c45788f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x114a27)) (.fork (leaf 0x110197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xce595242)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe75c738c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd5da4246)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb6565234)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xee5d53a8)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da39471865)) (.fork (leaf 0x1021f43a83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc6d8623e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12f82e)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021c43786d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x121812)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe65c5388)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdb5af24a)) (leaf 0x1121cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x5)) (.fork (leaf 0x17a2c45688d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf45e1258)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132834))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10915f) (leaf 0x123896)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c63867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb4561234)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xecdd2254)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021e434859) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394568a5)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc4d82302)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xfbdf03de)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122894)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c718a7)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738e3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x15069928c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1298a2)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xdd5b3364)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc157b2f4)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102145) (leaf 0xea1942a845)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce19431843) (leaf 0x124898)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb8569236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b45582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf05d9256)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a472865)) (.fork (leaf 0x1021fc3785f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe3dc024e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc8589310)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcda1a0c7dd14ce1f6a0f0c1e113bd0ce62be8574866f0f2c4f3416f9c2e05bc70c43359462078207cc9d9040603e215cc0ed05710cce6f48deb11d223ac09e433181f22762197c33d13c503ce4ec8a1101e50cb617b8a4505e501f603e89d88657350c6ab416d9b5e05b46d843119c720c4218fc34f08590c6e523843486270d0c21742dd85ba390a188c2dd1c810c16221843685f723344f2419793ba065c4ed86830cf90bb6088810d0ba90bae2c1813c85cf18bc2ba42c181e20b02172cde9075a37aa170c91507950b7e3b28a5f0ec50b7671e81711c7d0b3641c87da8597277c0c581de858f17ec53c85fc858b175c53c85d485871c9c3ad42c1823e04f215cc12902790ade62c81bd18b50ad60f189de849f093c4f041df83be277a03ec07d0a222772159c34313d10ac621889e880e701cc27a89e0853f04cc1cc428b8e561f4a144c7db151a1f62143c6c50d8e27d2142c75f15161d8a141c9df032605840ef4281869e09ee22e842c84f3117c4cc89dc84df1f8c1374275905a20ac4fa4273861a0bd4138c2ab055a04da127c24f0f8209be3f3813c84c717fc12f89e5069e0fec1ea406f80de1942130c9dd08ba01ec0d6425f8c0a29d42ff425b869e27941a1835f13c625d412a425981fa03fc09d425792f210d212ac70f11b22242129c9dd036e289c0d94251861a275a127c9e10f7a047c3e0424d888e1942125c2a3053e04da124c2a9054e04da122c28d052604ea11fce5d1cd906660cc8cbc847b066465d423b833232e2118c199196d08ae0cc8cb4811f023c5ea4225811e2f4a111c08f17a108860478bce843f023c5e6417782ee2f1a10ec177178908660bb8bc2842f05dc5e0421582ee2efa0bcc179175108460bc8ba6841705e45d2420782f22e8a0fec179174107e60d18b4683eb068c5a241d583462d0a0e8c1a3168107360c18b248337066c58a41cb83362c4a0cec19d160d06960ce8b0482fb2bdc0d2817d15d107260d28ae48387273c11e404d93a601320ddc23b0e22278a0dcc30705e906be3028a5f0c0506ae4eb803d018d06a62c98602834f18242c085dc833f0504277878b09d506666588001196506165d58589175906064ee820d0b3a19d20bdc06d00cd0096132802504d905e65ce8143173d05de5dd8bbd026b167c2d089dd026a27920bacbab14462eb2072cbd70b7e2f62047cbc902ca2f2a005c00b17062dca005c1a7011e068c5a481a11676067c595819b163603940bb817902f606040ba800b1cd639a4555400b80162ae20bac175158d06060c28ad082f7060456f417982f62bba0bbc17715fd03960cc8b0c811f068c0d08183033606745ae8b5f16962d345a38b3716722cb45938b15160e03940be817915ce2ba45718ad7011e2b52072caf715e203944ec41a796c22dba0d2c1a515a604fc56a41a582f22b5a0d1cb3d028a2cfa0d0c183033e2ca20c1c1a10346060c0be817915f22bec5798ae715d22b8c56b808d15a9068e0ce8b088343066c58b419f833e06740cc8b0a833f066c58c419d9602000c581419b961e0504588419982ee060c57e417782f605dc576417b830205ec56e4181830a06045674185830a06647348e67155106660058ab6830b05d4562418382ee05f4575417782f605dc56d417b830205ec56641818302060c7338e65154d060e0058ab4830305d4561417d82ee05e456c417782f605dc565417b82f605f47328e63154905f60058ab282f705d4560417982ee2b240bc817b1cc2397c550417b80162aba0bcc175157905de0bb81791cc63984551417980162ac20bbcabf02eb274c55d400b939e2ab2004c00914b2002a0b9c00914ae002a0b8c00914aa002a0b7c00914a6002a0b6c0091492002a003c0091472002a002c005140a001a0b2c0051406001a0a2c0051402001a001c00513fe001a000c00113fa000a0a1c00113f6000a0a0c00113f2000a09fc00113ee000a09ec9d513a227c209dc9d3139e27ba09cc9d113aa27b209bc9cf13a627aa097c91f001504b648d800a8257215400541298e8a001a092c743000d048e3a0800682431cfc003411f8e7a001a08ec73b000d046e39b800682331cd400341178e66001a08ac5b5000d044e2d98006822316c4003410f8b5e001a086c5ad000d042e2d28006821315bc00140fb8a56001a078c525000d03be291800681db147c00340eb8a3a001a074c519000d038e272800281c3138400140dd89ba000a06dc4db000d035e26a800681ab134c00340c3899e001a060c4cd000d02fe26480068177129400140a98946000a048c49f0005023e24e8002811b126c001408b800e12640024089800e125c0024087800e12540024085800e124c0024083800e12440024081800e123c002407f8006121c000407780061214000406b8006120c000406588fe0022031c46d00110186208800880bf0ce4004405d866a002202dc2590009015e12b800480ab0954002405384a20012028c2230001012e110800080830504002403f82760012018c121000100b608f800080570464000402981160012013c0570009009602a80048047014400240218056000200fc027000100760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f6a20dcb7508332d3c5b141a595c6069211fcae1034907e611f81f90832394a0fcc1f91cb508fe11f841b0832394220dc1f91cb105be0b78e150836382a0b7c16f1c3d10862108e1308363822210c16f1c39105e20b8e110836381a20bc16f1c35103e20783291b59103e0b68db8847b08f41948daa847b05b46db423b84760ca46d3423b82da36ca118c2310476104c66d423b883a33a2118cceb19e9088e111823108263362118c41d19cd088e6758cf284430884111841319ad088e20e8ce4844333ac6784219843208842098cd484431074671421999d633ba0ccc199043210c46504219883e32ba10bc23d042e10c464f4217883e32b2103c23b040e10c464e4207883e32aa0e8c23103a210c464d41d1883e32a20e5c1cb044602745d98218839703945ef41c98392088410b8207176107260728bdc834b07442078417039606940e4842086ab00f44eb434986aa27941a4886313c512fe70683fb1c1d089e6cc830f1b2d014e000826d004a014c113445f88ba117c1d389e4897700043a487290e09100e304840288f7050404a807b00cd061e05a8187040605840f4433982860ce219fc001045e0cfc11341978316065a0c0c20303010a0614089e887970f2c4f3419f8a7218c40cf443793b61964530865682e70c2c0b983e508f510d621a89e881ef10dc4f440f381e603da049c145012510b621689e8897310dc4f444b38cf62772258c67713b912be32a89da8957194c4ed44a98cb2276a253c67913b9129633a89dc85a70b4c4f044a380021c12250c89113c5127e46489e4893b23444f2449b919627920b8c171134112660028746892f231c4f24495919e2792249c17308f5032e06589d689231acc4ef448f8d5e277a246c7c313c1122e3df89e08913000411344878f82278216ac2d513c10b5e16b89e085b70b6c4f042d985b22782242c1650b6d120e0a08066819f033c4eb40c7818e275a064c0c913ad033606689d6890304fc017437986f2278a1b7c36f13c50dd61ba89e280b3000c02c43cd879a279a1e7c3cf13cd086e0a18574836306c44ee41b383662772003c007043506d60da89dc88ff0f544f3447d9126278a23cc89513c511de44b89e288e705cc4dd4009801226fa238c6b513bd11be32889da88db22344f1442f885e27a20f2c1e513bd079e0f389de83c7078c4ef4447828213aa105c6b713bd075635689de833b0024240409d841602745c88b9317122e1c5b089d7020a2dc45bb8b65033a2d2c0558b4c813b07545b8844713ae2d845b2819d169602745a6446b840607a2234cd6f06ee35c2233c9df0d5e29f435940b3816602bc09b4465981218446054347868e04da22bc009090103d607a89d8835318240d4410b84be042c306813c88971fec3ff89f48843108457a41d583aa2dea1dac3b51c6511261da8e30888f07545be4417882e2c82207c40f16610a5668f82951a41111662c868918b510ce6b787e91ae10156132805504cd10c664b81a3192910ae6338c6918b2316c6278a35188d10a633989dc884f0bcc50c82fc818b275c0638a150189109635f86ae87f7243c1fd89e484a309b45048268835709444eb80a70355108e4f3835306e30fe41e542e38fca1f844fa427b84f627a2106c4f503eb275c0678a09019507364f1823708860dc20d1c6df13be08344ec41a1832a064c09b41838b3a17ea0bcc2e30fd227820bbc9e306860f7c1b84175827e12aa069c9db0cb229c432a40bd8afe1942047c9dd0b2a1a0c33b400b82ea108c047817703362ee40bc81f5039a002c0c181a103462e645cd8b6101a62d2c5c38b1d017a275a069cb25167210945a58b87165a034c4ec4425968e2cd45a28b5b16d62dcc5bf41cd839a2d545b08b6883eb2d840fa8b6b1702002c5cd442381ca2f8a0bacbf517e6108c0ba8be48847066c5da821d044a08460728be08337084421181d51702066c0fa8b6c88472e5c0ea8b7b16e507560cd8b6116d106760be8b50833705f40e68b5682fb0754211842503360674210817c884b105c5914423881e2cca210caf1098e2bca20fcca3000e329220eccdd000a337a194c9d91b460ca46d2441b8836278c70188fd1c09106e701837f1c090ed64f48e2f076a38b220cce4d02e6393a0fcce550012395a0fac1cd16b607e420781a1166d07360fa8419082e073220cc40f1669105e58e89db163e01cc4eb4413999e1cbc66841ad835a2772208c5870ca1103e596807d165d101e09e8405828a04ea201c5930c010f8e1da843687c30004117822687bb195c4ed43d98b0e195a1dfcde9077e37aa1e9c13500fa19c40d643b39bd20ecc6f543d193c6224c5438894878f193c4ed410b8bf6042c2ff43c1853a0a5c09d41b7836e27721dbc9e707ee0f521dac445075e278a1d8c43313d10ebe4bb89da80b709b401289e306f20dc402d804102750eae05a82f680a7014c09d43a987b60f944f943a78e5a1f721d2c9e707ce05341e643a3826206b21d0c09b13b10e7e04f80a3026d0e761ae835b026d0e6e122826687331ef44f04393911e278a15cc7dd05721f4a1c5cde911ba37aa1c3c7fd100204f21bfc3e313cd0df620c81de838f31640e38c5a86ef1fe43f9813c86e7303c61240f781ee27621b4c9df0b761ada1b1c9e7069e0fdc19b43618f8a2782182c33d06090d7e4f3834f07f2)) (q (ReplayFast.packedGroup 6 0x16b46f545bd93be080c04c81e4831306940c2818908ca0dca2dbc3e702a20a461e68a4f079d0a3e147829113e512962528a7f085116d631689da8b6723741de89e48b631afc4ed44e38e160e4a196c84910720cb2005c18509c616cc5fb817f0b62002a2d9c1cb001505fe0bf8be4897f279c6dd83491b7906160c289da847f12fc4f341a5834a0d5411f45b1833602720a7c099029e169a2d7c1f10b1611ba08fc11f022e1f6a2d6c8f711ea04f22d5cb89020a2e1a2d4c30905fd048e09181190fa9169e02380328b4b266425c45a3824604643ee4033806612022d0c9db0d0616141ee44af8e5a234a1bfc37f13c50436237810d095d091e1238488806f00dc24041af8c1216440d7406780f6019a2acc609027903b63e985590fba03b409e459f9bc614542598df11be60b946ec8dde8b1f276c34284f3095516364ed86c50d0210da255c9db095629b4257417d96c205f22c5c58713b515f667f8d128af330243108c0a8aef37a447b8dea82ff30240bf8c0a81f703ec4ee45759b9a377a2b5c1830b3a15aa2b9cc31187103ae075813c870f35bc1c38d7081d303b40748486812701e404945718ebe2a243b0456593b61a0c2b240fb8a0a1f6407d84a68adf1f7407687d28adb07bc0f589f28ad7030430145638d02158a248c9dd0d0612421ecc1f107b2276a2b4c4ef0271159e03980c68acb276c0f8858107b9043e08783dc8ac71a1c4fa45619ace35f2034c0690905157e65f81bb198115764ef820902b6077a2adc3f708fd156639087dd02461d922a2c54504de1f622abc2030595155639087648a8b299c28285448aa70c2417a45518bae03542ee454f9bc237c20bcc179027512ce28b841705ba137410883110449065e0c589dd0966299c0cb454d8d0a04f22a5c5b90b7a04e22a4cc39189d0d1e1a389e68a87279c1fc85428a8f13cc3e340df83c6037c065454584de04f439087dc896727742c886830965065e0c5819713b915062a089e68a87279c0ad83368a83056c200833683ef277c0f581f703c9065e2c88196891b278409e826f09e6123208ec13d024a047423643af92f20ebc4f040ef88de03bc1ee453f93c6161c47e8478814b1afc1b440a18142029409b453d8d7e14ac35c423987f60f3a0ddc1bb0472278229bc3fb08021d6a1b2c36506da12e225dc70d097514d61f3803b04c914ce0d88a25036512462ca84b28403062c10041d583aa29ec24845318b8e171409c452f8b920f32296c14d026d14ae2e185c1027114a61338a3d04d50ce62e083388a4f11e409083928a4b217c43081388a47056c35f85bf041514861ef83468a37217c28d4201814e080228fc8d911b604f228ec0a509ad146e38584ba868f0f34515847e868b0d141a34519845a1222182c30513d1136e21684d98322063c09b435986b20d5c09b444d846e0fb41324201840207b40a381e8875f0ebc22689e289af00d40ae8480863320bc18c89e089ab277c2dd86bf08e1134e1ef89e706760eda067c9d7019e283c06444d180e2032a267cdcb1bb908ee6df8d9b047513366ba8d868997352c6b244c99a96357a262cd251a75130667d8d0e883f33ec68a441d883e107223acc5f18e910c662f8c7a884b30d4625441b986a314210ac215184903960728c0088332fa4600441381ca2fea206cbe917f5102e20384db1b11101e11584d91aed08ae11584d71ac108ae11584d51a9908ae10c84d31a7908660e884d11a4d07460e884311a21074620381d1043208ac6634407882633f20e8c40703a2133c6464407876a133463b43b5853a132c630429d843e1324626421f843e131461b421f842a130461342158312087c608418981ca08545fe417b8282004c124817a81cb07f40728bea813f056c4ef815f084900be09f8047005d019e0a0809f00da06240334297853a1db43bb8297080d0b9e2e28861028616642bf82e6809f103402741c988ea102a0bec17d16ee072420d8b8e83fb05f40fe841916f105be0b783b4884310841da44df82de137a28bc42109bd14566f38df68a2737946fb45119bce37d2287cde51be914366e28dd68a1337146ea45079b260ca2281cd6d1b0514066b58d8289fb35b46c044fb9ad6360227ccd431ab113de68e8d3089eb347469944f18462341a0cccc81033113ae641819889d3315c63544e798ae31b2272cc2d1881002e0058c1c89c7002c60d417d89c605f45a944e3969e2d9a0fcce4703f1089672281f8843b391c72542119c8a392a04ec09d1809072e04e8c02801702740058c068337072c5f6409d89c60844112821d013a066c5db44e383962fc2270c1cb17dd07e672481f885bb38ec16e43b59c560ed226fce2907691126713844889bb3894224416f9c0205ba210cdff02dd105e6fe8420881f37ec20b43299b42103a11ecd9f047905b66ce816d065236a20b6c16d1b69136e6b984d99aba135e6a484d59a72134e69184d19a1a10c62098cf88463333411842239996088a110ccc9044110766628218882708ac218841d1986104c669441d883a3382218cceb19d906666498198842f324410b4207991e081a20fcc8b03a108ae267822b083e32242188c98883f107c65344cf98e6133662e84cb9892132661984c598461306606821f97f208560728be683fb2e340e440e58836039410f8215175e2e2c0fe40e581ca) (ReplayFast.packedGroup 6 0x14240e842198a120862358c3df13cd1abe05389d68d5b1104249457398ce10ac22285728c47188c2d9813a86930d244f3434d897a0d32355c5d913b5184e2c986130c050f461f483df07a11a8e4f383e702a20f321c9c6a315360e4a354c7210fc60d02353cd1f0eee3482352cc65185e1092236c3e907be11b20d9c5b30365044e2a881130bb91a8e3d687a908d9171e3a584c30eb50e4e3d687a90725125e4f284971536127a052c62513be1b542e38a6b0149185e25e87770eb90e166ec83851bb50eb66f48deb11d60eb22c4c58913b517fe25e860d0bfd0c6618c85348367188c30b403f93ba080c0d9803f03591a8613784e90a0a0a22020c9e302ee0f7c02083788d3f18242ed465780f2195a34ac6bb0d9a11c2349c5810d0618242424315863a0c52347c1e713ad1426643858b19090276284809d0d162ffa04ec09d182d1a2e6048c0b145e2fda1d6cde9075a37aa2a9c2a10aa51a1e236863f95360e4a31ac63f066d090e1218488863f189431a89dd13d21174150831e8d030f7c1178264853f279422e829e8cfb241c3b9875c8ab70d3c2ad45a782a6169a33dc607001919e631a89da8cef1f4c54887d485e7212417980b513b119d610189d8866b277c19a82b4861f0c3c24345578aae277a339c4331af116f630485830bb913a6137813d0e4a1f72185c30b13e5139e27484e718b2316c6298c47146a3112230c39d08590ca60c585bc833b0ca40ce422186521182103c2070441072e0e58c168a13027460c419d833a1422205c19d1ba508ee0b68d751b1908c611d855f034a061420542238446157c1188d088ce3088c68242138446340a0b6c16d042508f66c8823c8c7f0fec4f344639332118c4ee458b8d92276a08ec9db13c6161c47e80ef0bba0f7406d8111023916160418584848f005412340938036024a0cbc18d032d14561f3851483e307b40f8858b0bb9169e04b85a68677279c48a890d067611fa2dbc5b713cd14fe0f681f10b16175a25dc85f097514861ef853e896702944ef43d58a42279a12ac3fb07a905ee12a89e2801b00340bd444f875e113a019c04500650d5e1ab863e87731db41e0877709650ece6f48deb07660ee21d6c3c50759079e0f389de83ab07544ef45c18c5e15ec2e0821a8a371e1c28d44d389a6279a0e1c1bb03851066270841889a313444eb40f593b201e407a42278c52089a334c1a30406129625289dc874f01844f942538366094c4f28997074d19962bd846e8cc70f7c1e646619b1e08f22c2c58513c50d660248480848f0d6412345858a3e161425046598afe086a1a6c60d0c010d2e1a5834d026d19364ed864d08dd19064ed86c90b0e19342d7422789de1902058c32505fd02b605680b1026d02ae05589d68293089c2304033812e0524019429b8716279214cc299053627ca174c2e90866278232bc9d901ea283419846559af2194e1098d8b02d9193e4778dea8a6714cc4ee45598c1a1562089c11302790ba66b782e91ae10a6e68f829b1a410a6669082991a3d155668f8a431a411336266823a896320e42aa4105820a275a253c4a714e612c21d7c3af13b517462e889d68c9b29fc1e3405780ae04ea325c9dd188a1114324cc4f18c507f64eb8b6103f9191e0e382b713e5024e12c80928c8b276c34184aa8c871e443ca81388c831e5428584468c7f0a9c31ec22d048d0e7e0b1800d006a0e7a31cc03504c910ae634842b188a313a0f3c1e7142e077a1cfc137073e12021dcc3b913e518de62c85d918b518ce1348a3b04cd0e6e1ef839a8c0f025404b8136875b0eb41e189e5027623a43034315862a27ca316c19d1ba118ae51d82d68c470eec46e89e48c4314ec29c81388b47168c16f461f80fa1f4a30ec6bf08dd185641c87d280ff01fc035861513bd186e4f2849d14ea126a30cc04301e501ce03989d68c2f16b4001813a8c2b1afc295848e8c0f000c09e460593c608dc02d45fd8e56128a0d8c9dd036a28440d845f7862e14d22fac9d700720c5c06645f1862e167a2f7c03d058917a641c83a68b8f171c4ef45e58b7617722e3c6d509a916d66858d2b19ee13020c6c5b5031a27722cfc23707be099228bc101020627ca28ac3df13c6161c47e85d6862727a4221831283fb05f40fe85ab16e1141e0d186d5036912ce0b2813c847f12cc11f859e8967278c11f8de30a2a171c25944bf847e12ca210c23f0841089e1138506847712fc113823a881f08fc207416d844e05b2270c18509c110762af841c8443157c11042238abe088a278c55f09e1072e0c281ca833706140cd40e5834a0614072409d830a02720e8c1850abe06940e8429d830a069414e422b834a157c0c2822a843306940c2855f043234ea209c1a5030a104a1dac1a5030a0ed463a4215830a069410a41fd830a06940fe417d830a06940be421f830a069410f8c5089cb002c272450d847e145a0b7c23f02dd137e11f84de882f08fc20b4509897e1432230c4bf0a1108f6113823c8653089c6ca8328842712fc6e0419d897e370a0acc46107ea0c9c109819c82ab05540ac813686770cec4f245e382c2058c09b45e1885630bc61c45d98d261a3c09e45d3921e0cda2e8c0cd140e032a2e6c5df14de17622e5cd1f052e34822e4c9e70802057419b407380e6276a2e3cdf11be60e2c6ed8dde8b8b1c3c09e45c39bd2))) (q (q (ReplayFast.packedGroup 6 0x279a3aacd2d07011d4e23a844513b51d4602c89e28e9f29ac23842f5861a0bd2325c081070d087661c864a83f308740fc474d831a10b23a5c3af05f91d1e02282728e8b14b41e647439af208f20a3c099028d1d0604d80b08e7f125c2c9826e8e7b19c468b447b9af608f20c8c19108f51cee264823a8a8f1f9c2a3473985ce04e2059c0b301611cde312854d086d14c6396883905ce1cda0c1c531030604e22b8c4bd0eee15c239bc5c7027117f60c882808307130c36a81828a7714ec29c86210a4a1c2c2fe465b8c4a153432d4225822209ba108c21104491cd64f2859d00b11cce4ef86250daa082a275c725092d11ae3a484eb0da102b6056846a87130e441c4842c878b2944217414783da051c1e2473182fa1032394cd2d0d891bb66ad84c88dd70a8418382f48d4f09c413d44af8a3e12ba05ec9db0c5e02f213ec71909ae1a9c260863708e909de13b827c80b327944ca872d092d010e02180588cf735a46be44f982ca0962275c621044d09864ee820f04c106ce6f481b31bd50e7e00980150cf5003e008800f073d088e27582228333066411144f189d613c216ec19909e1087616e821c84230b741084381870213e2374c3811aa91b161c08d528397072c375409d813a1baa10bcc7f042d1ae660a86e884c70fa4131463b8e5227a2230c46113d104a60c581288b0b1ae44f443938726278a2adc55b13cd0ca619489de848f021c2c240938022091a00cc01901250dd64308374805f025c01740a5814a277a19cc63b10c2166c19c441d8dda107215cc2b91bd10dbe1b789e2857337ac44e88eb057118664ec80ff0c31184e3668612817b02f44ed43b5876a1072252c30d0d8910c64ee89950daa1292004c98f00110f0e631843082430f0c090472b9ab6358a0dcc2a103711ca6221824905f9127628f849c8e47165413744bf815204e220dcdd913ca278c6e3838b097d0dce1b9841a8e0f20e42e346ed985e0ed2313c87b0e0d12962ce84a4847f18b46e6823e89af34ac37643c38786318a202c4ef07310f1610481e88787111462343339bd237ac19983c5078610121f0c40b1bc10dd631384d686df0dd4526836e86970d2c1f043039a3e348435383028b6b20ac2b145558dda15542da471f98fa085a311cde90c4637aa0fec1fd08191c6e60986e88e3334a4376471784fe0942364c373187511261b984248623112418844c58d92131238ac4c1030a1312389cd011a251c466b1870d9a521bb46a742fb8a3e0bea103cc79040d153e1b98c3b189d12fe287862d0a9e12fa383c87d06c11c1636a81ae828b37a40a28dea8c1318242c185da8cb31db425844d78b361962022c045012e135a381c581086d00be01a802e8b8316642e0470184ea20a237fc4c109891bf605f86008c53189c31481388df70c3413246f98e1e226237bc9e905421ae2208c9db12ea104237acc59038a316a004c6dd0011086e2cb821a8de71c8c3b6875c8de318242c085de880f27942c988eb080d1bbe4ed89750b0e1932370c0b50aad1b7e0c6818b091d126647484988db70a044f2450997ee142205ec97501791b3e0d0842c8a13104c28446798efa1512284c46506e513764f1870f0d9d10ee08883c685e720e417943038eda04f202ec30313e609b402e82fe874f27a421d8453097109a626e831080bf0994134805f074d0136263804c83fb19e40fe416d8dbe1b6c33c816c84631b7c33c86db046108fe370823e83131b6c33c8188897f1b8425f44c58dbe131227cc6df09f10cae36f832a81cb19e4072429d8cf21b6c14e422b8dbe1b6c33c85090455104e33c8412876b19e436d83b4842b19e436d821482fb19e40be43738db60dca10fc6db0cf2087a272c6db09c9002e36d800b185a310a16ec6e105b90c4637083108ddb1b7c69f46eb8db630aa374c6db18510e0636f8d40822b045424f437986f20e0425c42fd93d212e4519842e821b0434127427d84fa03ca17ac2f5143a0bf22d6c9e50b26236c203454d8d06153210cc30d0a69074636d86df0cf2074426286e30431051631181450b591b9e3088006886310c410346e38aaa342a370c6e113ca38d44cb8e368dc338d42318e368dbf34d436f8d350f0a34da36fc9e1054a34da215cc550855043e08a810e838b1a240e289dc8db7307c0c68c208db3279c1f383468bc327746238c530bc11b5e053830d05e91ade4f486b708591b4e3168de08da31d243a5813886ab0d541324639862e18e2367c9e311b211da0bbc9e3046e05da296c1530a591b26260847588ea10721cdc13b00720e6a30dc23704d9046608c81250c35070662c81c118b504a6101815103da02640f4411b823604a430d46c5864a026c17b46c38fae2a543ea46c187d20f3a1eac9e706860f52251c1390c86128a352c1fd0cf32d2c0558b4c824330ec62786a4822f045c090861a831b063433c89de8d7b084c68b46bb8dba27d235cc44306860c4c51984b88d6f29341d846b58c5e18c409c46b393be0634217455f93ce0f7c1a1847e892b0f9c1e7440785f62a3424a430b82ae0574138414d82a60534138430386060c2a1e0cd1f078234820d2c20718c631e20c2cd1f07723482014c2d300520b6a0b6c50902da06142af81a5080e3632103c509040d08c62848230883b142420e42178a12085a275c50909d50666284819883a3) (ReplayFast.packedGroup 6 0x24340c147fb93b2026410186568ff300f437d47f78376086224ac9e707f212522ebc03d0076175a3a0c9e312ea138a23bc47713d11bbe2388a6b04151b3e36789e88ddb351c26586ec8ba3275c05085d08187030c3ad455593b613cc37740278aaa1c62011c023004e03ca07cc9d90132096407c421b827215ec10d44bf897e279a26bc6b50efd10e61a7843889831c6426b86e30981120e186874086c7279c0b18362815f02bc30f84828ebf1d7c2ed47f3813a1a9427047ef8bfe29cc1a647ed812a0e723f5c58b0d7e07923f4c463063502d619280b505420bfa082cb89020a2e1a355c08b0d5511de1a78476882f18b420b43a393ba11741d1433580760f9c186805482a3054419a43cf8a5a0f3a3f2cbf708ca1e223efc5730e3d0ede1bf83b68fb30dac1b686fa8d8303bc28f42cd80fa0b3213dc4d904f5142628484248d631b044f344dd93c613742c3868682f31ac40bc47d58e5a24342e340b9817235ba30ac08d00ed13de396861489eb13d427b86e31a2d13ae4f2899509d611f2206c6a508190c1615083048ef32774623818b185e31bc3bc478997fe1c6a10ec71f042e087463741dd83ba278a393c06d09051a1e34389e289c7278c42f84e28dc31b844ef471d93c21df41b0470990721c9c3e944a38e3a1c24251469398a6319a2c8c5910d251a9e4f4818b08ed19fe1ce8540893708b429a438d869204d41c6849a8187030c3b2454d93ce0fdc19b447d827a1534282867e88ef27a422e831a868b1a9c4f441dd88ee29c423e40b98f1235c205bc0b703ba02e41a289e6889b0c5c01d844c8ccb19944ed41dd83ba279c1ef83cc8cc7198c4f347d18886073411b88dd06f51dfe4ed86bf0efd01de03580770f9b1b4441c875a89b7118c26d89e88f9716fc19b421b8a96086a3e4c5870f6507a60f781e88f8f000c23a47c59a2609f638c827d1a41000e37a8002882f378428884168ebf29ec2ea412d8eb604b43b1403782a600da36dc90d0db6279a31fc4630d6d12d64f383df0ebd04ee1bf863e8007111431b89dd0006070409d43238c1a12d43004205840a0ff419141558a0a1f9c3ef40a3814600d40aa47c3834210e23e0c3270a2d08760c589db185e0872249c1ef09251efe09c872709451ef60c6827a856b068c36a82b48e6b09bc390877d0e691eee4f482a113d2068418947b9875e12e23dbc9e903420f123dac27105e51db61ae8270867b0a843c641c593d2110c19e81c4896f275c06580cd007a14fa256c4ad096e05d213ec71904fa1db468f46ed8dda35ea0f3c18d03cd0f164f483c507610b56171878905a91ece29585d686a7279c1a983368f5b0c2c1af478385421e0a231c463132e279235dc5bb0352184c35d430f861e06ec132453b8b5627620e5c1cb181202740cd8be5145a302a10ac77d0a75055600881548243085409047378e6e276a3c9c9e9054210b217cc83905f11ace31286b28027004c4f340c98192275a24ac49513cd17f62fe89e88013242c004440987f6102218dc9e9063610b2253c4a713b90256154879280d30254034417982f235ba063c03d018d1a5634a89de87c7279c19b8a2908fd09e613c83e28f570f7c01247a9847a35e46bd84331a8e13223d3c9db0d6a1e3423747a5831a09e4216448f891e277a358c16508d112fe2f1833687431ac41a34109821212fa17cc84907420be23d1c1bb05a505e66b882e902f11e8607e84d08f3f2784184806d05a51e761f38632837f09640df85168b7b16ec2de435193ce108c1a881368f37279c0ab835d07951e664f383df06860d1a3c9c06d0321186e1ef861a8eff1dfc4ed437f91fa0dfa3c7c9e707d20f323c6c3af05f91e2e1f783f50a2d1e263f787f713e91e1e13c842c848727944868496845308a412141218242081a39ac83906810b0e41c82c28ca735ec329462b80e616c4237423393ae08b41198607027609642fa404193c608dc0204075898e1d6a034c07500d1174603685d080b700a402d43598d9a1b7417142b181de043c09e41c5856227a200cc1c5003105560aa835885ab278431582d48ae730e42f08c550ae5172609a859d0359087e4f2890d0e69033e4eb856d019d048635284e117fe1c6c61d821f0242276a20bcdf1082e17223c1c3090e81111e31884468aff37644558dda8ad315fc2b443b5988e0ed2209c9d916e616ac20945c989be09a4108448193b613bc3774457860e167a158c45d05610c8e191845b08ad025e04b848085d715441754017865613ea009c013002e17223c0c30d04e21d022e4c35d0b911dfe27784108bbb1afc2c385dc8cb713cc32d40b393d21dfc1ae80b304e201244eb40b393ae1dfc1ae835b016627623bfc9d708020cdc4ec830b061a1d0226ec3e908fd04464ed85810bba044421b42eb93c6147c23c84dd05d51c4632987111af118fe31f846c8e9f056c3a78522844f14e41134225886e17742a882248ccb18bc332476982ba1da23bdcdf9082d02ce18680b28c9f193c6f4475988b2114c1d4404b80960d743ac449582961252247c6bf0d6a123a3bccc390c93192410347738832119438d465793b203f432b476f91fa11fa3b5c5bf066d172620085c9066e1da60ab813688e723ec2394049809214723afc34308fd1d66050827281eb276407e80f48eaf318c10b40c980760c3406443fb87f6)) (q (ReplayFast.packedGroup 6 0x17c44f08d450866353c6b18d7d1af208f41108416872f33fc407436993ae27642d58b6116e631bc2328be513b610740528c46816f02dc0558368872b053414843918b761c121bec1950bc5041608281d080b7278c4f08443060e016a1b5cd01083d087633986ec828f0ebc1e240cf93ae145c04c80ce81c716ac07280e30e3e1d5c10e8c6f189e051c5f286a486af37a44798dea864b0f9c1eb42f78eaa0bdc1c0432388ca112218dc7290d8a0bde3718d128583276419286188147028c09b428f8b161afc0f041778b12161c4f1844302ed081e20c871b0d721a2c20641ad90920bda0c1cc2f13b606941038445188e11220bac83901d9044622a845b051d03de08880ef027a147c37c40e38e3605fc0be4093889205fc0c4408d93c225d4245407793ce0fe43cd406b80d601dc4f4808d07220e5c049808d072201dc03580dd01c627a41a4835705421dfc4f040938ee6277a046c07700d6038c0a089e713d20d2419b808d05420aac4f085e30efe277a046c07700d6037407189e90692142c4ee845d02ea0d5c4ef406b80d6279c45e88b50692149404683f70e0d02361f1885f00d6279c1a4808d0a86277c292876f117a22d405986150f92276a046c52513b20d243b787cb00d601dc45e88bf116a0c8c049817513ba1c1c282808d027a03dc4f4878313ad03de39a89e0812701ac18d852501ee27a41a4847f027e218442f80930306277a049c9dd05fa09ec1d7836b0126276c0dd84dc81ef279c4f483490ede1f2c03588bd117e22e445a879705421eb44f0832301ee20e403540f78ade13a4046c609011a100a035c9d906fa03dc4ef885f0a56149409f89e900d6277403b807d117e22d416081ad055609c426c83a30346130c2fd437d80ee037407189e900d6277422e80f713be0d241ab80f700ee27a415089e101c61dfc4ef43578972276c1d785870c3901ae03b835701ee277c430885f00d62764160818286af142c29242c193ce27a43d681ad85ea275a07bc9e700ee05d44ee850b0a4a04fc4f480f702c209c436b89d681ef0d244f48337072a0e443c7817513ba150c0d68193034209c424489db01ee06ec1b683af0b0e1a1a0d6c9e900ee22fc43088b510be0d2421684350a161abc292818306fa130c0d182c682eb27a41a4854300ee01f445f88b508ba062c21682ab055a12fc1cb87730a4a130c16381a30cde06b20b8c60d0dfa1732091c44b0ab103c604e85e081c304fc24740bb82e21fd43f8813c80ef27644f48077017622e445e80770cee21244eb809b0ff902ee37589e080ef27a41d589df117a22e443088b509ee1df432189e1027e02ec0d084c306ae01da05dc3ab13be279c1a488b909ee1df44f086a713ba22fc4ed866910c20e2436886430f2e20e445e86c301c222d421783af098605d43b380bb0156048c0f2855d13ae180432080f10ab105d61a489e713be10bc1d783130d4e27744ed88bf116a130c3e5854309ba05d41a6860110f2100c2e782c10c990eae45c83ab09ee1df44f089db13d20d24218845d0f250ed62068448875727a445c88bf13b6217c43088b5069213dc3cb877d0f2a190c4f08531027e18f41da43898f2a13da18dc8bd116a1c1c29240e181c221241c489d907560e244f480e10636276437589e1031a22fc45c842705560ed409f877f0a490eae4ef83ab061a275a213c849084e275a1c4c83901c10c6e1a489e707f210a42dd89e907120e4418d89e1055e0e5c45e88bf11722a6c3eb87e70fc615643a9834d0a0e09bc2c186ab090910a64ef89e90712279c45f88b9055a0aac2f189d913be276c334868e81c322f445c80e10fa50ed60c684d9034210a2070c39513d222f445c834901c2279c1fb88bd10c222d42e3864281c30abc07085190cee2782070c9e9055e0e240c6834907221ee44f383f910c2217c1da89db01c2161c23786bf13be1b5c4eb43b58a4a04fc367827b076a277a3a2c74513cd10a64ef89dd0daa10a23b9c07d0a1627644ee8203031606b23a2c3e70e89192667b87290d8a172c6898465038233fc364864882fb05f438d86b90d161cc2272c8090fc907b627281ec840333dc10046e9884a027427385e10ee5137626e89e681cb202407246c59a5e1b12338cd2f0dd10e06697838089eb19c427a48158ce23462109c21309e9203e1098d18842f319410b420798ca081a0e5c1cb1879202e0e58c3e8017072c005409d813a30fa212c09d001506260c484248d4b062461d44198d4a1062270c6a509c105f60be8418900b0fa41fd847e8947128c09c413b8276278a3a7c15f0e9d0f3e1e789e68fe71b4437545d1802a174213dc27b13d1086e314821a8f7f1b443df47098f221c223d0c7a113ad1cd604587348d57020c35547df855e190c17a47c98d7e1f2216ecbff08ca1c6a0f6c4e705b905460f6815083331fcc6388805187e066438f8c2f0ae51dce38f819885bb1f7c0cc42018402027435284e08403002c6178c3d09ce0b742788c6f0ae61a9427087730fca2f944ed8807040227a2404c17d09c1201e4ee8c45088a1a4a402c00b187e139a401c3fb07f217ea1dac18313b90a7614e83b4879f0f9c1e7434d921a0d3212fc5cd017e097a3ffc84910321ff618682f681db030c0764753921a17fc0d4813c80b7278c4f082370542016a1dac753076919ce26586728307) (ReplayFast.packedGroup 6 0x4b40958563086e12a41ee89e100e60ebc1cf82d305aa065425d818e85b3265439685e90d7e18940288285025a1d6c09585d30e9e1b2c16c42ed93ba27a4413862513ca10c436a89dc831f1b2c0c742d98c4a161c35f856313ea25b41ee42d7807a0992154c65d0cbe1f4a152c50b0fa507760ee847882bb011420b83a502b90a7e19c846a826714ac08e41059a162dcc4ec81330209098611b8638847b1d74547876081ef154407b41078766041c0d9418f8a561bba0c4c32308e9057604a8317093604da099c6ff003a047e0e085ca81db193c1ab89f481c700ec1f6822f0df5009e6808d13004d030604186fe803b316c3558c588037007400d83c081070204041830281530224045830280a300b44f4403199ee0c6a016c9d713b200c404d802d13ce01440c78746811f1ecc176879501ba047c09e40318d7e00b4028818b031a16ec2fc86ee805b275c02889d913ba02a404d89e70e8e1bac01680310846278436c808f13c902fe4f381950cfd02a64ee821f00a2277417b81db014901de27f84ed088d01464eb8051098e279c28e80770b0e1afc4ec82f50eda0c2c3c78402811f161c35f89d913ce131c28e830d01360bd40d682af0f5a1db4185872d132a24343c78341092e0dc4391407793ce1b64025821880a301dc028851b0832161c35f807712ea18c4277865080a3279c4f283f9069e023c4ee829f13b2279c4ee813305ee09843b480510501023e4f382f702b6029203bc9e100ee1bac4ec4077811e030405f89e113ae01dc4f389d9082e02a44f384170db102a635f858706e217341f4852e80ef279c4ee808f018202fc03b89e113ae02a44f0815d13b102a635f858706720dc42e683e9015216fc4ec8045079a0e741cf899510721cb4321861e811f278404786eb13b1023e225808f13ae27644f089e7082e279c2c386bf068e0fa4201408f80ee1cb435f858713ce275c4f0831713ba18944ca89d9008a038c1a4834306ba0e74124806d073e01f404786c306ee0b6416b81bb075e1b0425040e39a8e275c1008cf7188a2d84270844b17ca081c04e880700ee161c35f89dd067227642228b7301c6084c19585ab13ce01144f0846f1a161af468589dd132a1894622872d1072279c6ad818905520a9c15282490ed213dc211879b0a160fec36880ed05f6107a0c4c2070d4a313c31284451c4637e44f38313085e371c1d78c2f01de16840c4851f060611a41e1872909f633fc6b38d131afa1c641108d4f1ac635e411e841b00d614841a3446f8a820292225c9e113b205764eb89e7008a0f9c1a3835b06ba0284124844b0b5101de4f0846f13ce279417b807713c205744f389e505ee056c05289dc88df1bac4ec4457818202fc2e6415d8d7e0574124834f0f7a17e43a7432587f20d3c192444b93ae026c184835d073a174406cc0d900190e264ca850b07110c960a583248863279c29182f6885313046a7441f93ba265424843a3988e0e8a1e9c28908be0f4a20cc4c30e71105e02287ec81771a4405d440f842e11143ab44038bda179210bc6c9042d0d164f4834f0689015e4f0844300ad0f8e38c867083bb07741d787a28623172c20f4217988e313c1888216805308dc2218028866311940c1431b99fe0cc211fcc4713ba33dc35e8649063615e40c18cfe80b7278c1a183df00b5015e4f08237047e186c3d5802900ad0e8e36483a286e71b241b9438d93ca15bc24e42b188f2149c1584371818202fc2ea4331902a0c6a188cc2f08910bee336866b092d0bde4f3834f06e10b6e1a486d884ff147c1c6427d862237e4207423f93c208dc22182da843b278411b844305a500fe0c5803e80f3276403c80fd0661054e67b846503a103861a1834f05f6278a058c2a1060e02c200fc01f13d212d44f1401f93c6007c22b842913c210cc0b18c6f19ee276c617815302ba0294623846517ca2fdc206844903361f941f18cff04fe342c3e28d451a9e356c6b1809d08061c7c40a8d130ce2002c273822304260bdc6b485031bf2388c6e48d7d044235e411f816318de33dc4ed8c2f02a605740528c4708ca2f945fb840d0892066c3f283e319fe342c3e28d451a9e09f46ad8d631af21cb448688390c2e2dcc4ec80e1101a19645b0823b0c6e1062070c16318de33dc4ed8c2f02a605740528c4708ca2f945fb840d0892066c3f283e319fe342c3e28d451a9e278413e890d16e627643be872d1072185c070882513ae2d8432c85ab0c6e07446ad821d0e75038620b89db02c616fc0708749105108fe11e823e885314a418689d6884f1bfc0e086f50781107e00184c488330414264441782c605744ed89df0d7e278c1ef827d13d20d0c00f85bf134e11fc1fd84170b3e14a413289e103761df413f872d1072185c41188110cb20b7c24687710eea16040d486bb0d1a1a6421b4417861a275a166c26f0599100e2f08573014a30c21f1c4650d920f8a13ec9e302c609f44f086f713ba02944ed43e388ca31bc4ed80a5188e0e8e627818284fb054c0ae8163003e2f944f189e509a6278c219819b0fca02742328bf7081a1b24215800b09ce31bc38f822319ee084c4eb85f11a8a0cac6ad84fb1c4627946ed8dc91a161af413e80a513b509f66238c4f13b630bc0c1844919fe344c362827d1ace37e41d143d78dfe20040c243ab88b2114c4f943a385ca)))) (q (q (q (ReplayFast.packedGroup 6 0x6b6486859d058d06860b08352832b07ec0f240f59b9e03d20c7ccf703a1062607285130716376a0bcc12d0ae9056e172829a818303040bc41558caa194c17487150991042627087e481e3202c2f0400380060622022c77d008902fe21f8492808b265402240a3850e02fa03fc2dd01e10106020801313b2277c104809913ce0a0c0ad855d0802065419b835b0145015e221824907890116396883902a9010602b801313be276404c82090082279c141815b0aba078c165818d032a162c4ee80bf132a1cb43a380450efa0e241ce85d302ea1b441d0859b00fe1d4205fc6830e05015e00989df13ce056c1af89e48083279c00989df0082276404c855d008a02fa020c01313be279c4ec809904120a0c08489e3068627842218045062e010412480568213063c4f3801313be276404c89e1041215740ca855302b60b2c4ee81e30712265441c872d008a01fc0d0839d0f1e00042e984970b361b4409c81ad0eb6042424b41ad8c2a14fa0c7c01313be279c0ad835f13c905fe058821081830304264417d899204b20b6c9e3088618120afc9d901360b020aec0b103f1055e05882108297358c041870c80a305f40bf80508027004c4f183d513d1050e28980e505ca3762070cdcd01c104ee67b8212826708ac6bd816c825b35e411d412b899e37ba07bc40b0a2103d62058de281cb18b428840e18c5a378a06dcd691afd03666b3850081a3359c6bf40c9884a139a005c00b09cd02f6711850c8167388c26f40b19c4609a203ac65700e902be1a480e080930204024409f860a27a2014c02913c100fe01f89dc81231bbc4ef408f8522279a03dc0850e6901e610386a480eb03d403c884900e9019e151806680df1194090406d83e60342009c01313cd0146072871a80970cac27e403383e60322016c3bb11ea16cc188401393b227a4036802d0fee00cc0a589750136004c10c830d00760f9c24a80b304ce2794028872d02ba0b6c11c806f0eba1bcc3ad87770db20d0c02582470efa2034246406f907206b2016c9e9008a0c3403680b30b0e1afc4ba809b011e00b4396806f06161db4138890d0f1e050c03d86310f9a06b43ad879909c6024203dc06d01661cb4022876d121a00b404d830d016206b43ae830b0f1e161c35f89750f320f3427180ae80df01b4047872d008a0c342c386bf12ea004c10782f905ea1df428d809f06b60e7412d84d9028201ec0c8852b00e601bc32683c7017a1ad431086d1095a17642998253036e118c3f3827e813f023c03682f50f32146c3be830d05f21cb42c386bf12ea004c1a383e902761c3c04f86310e9a1e94295845f0ade15442ee8393087604f204fc08f00da02cc17a83470f32146c396802d0d7e25d406c808f00da25d405982f50f32161c1a383e90a360c3417c872d005a1afc0af855105622184310809f104604743b140d98ba602bc11e40918d6a02443d940b1808a01b4059876d121a0c2c396802d0d7e25d428d823d0f320f34057c77f0265023e4f287ad002627941a783f90ede16ec2ee86bf0f7a0bd417b85eb0e9d01b600989e100da00cc4f48219045a02541ce874480db01b402889e513c2026c047862f0c6227a405886eb0e5a20e43f9890d0eb5023e4f480af07f6026c4f08401065a01b402889e50e5a1d743ad83ff07e628ac02285870d7e004c184809505420e74375833d0cc60f343c787490c561a1c1f282fd087a093428b83dd01de033401e85d501b6023a057c04513c2004c06c80450b0e1afc4f083090136004c0af815713d2092404a839d0b520cf41a3876f064e0bf431583e507b6175c21e80ae81b327a404a839d079502be28b80cc80db125403689e880ff0fe40228351079501b617b89e1063e1afc1a783f90136057c2a9876f0e9e17ac2ee40138166004a02cc35d0f01004e4f489d900da277403f8013029600b43968995061a0c9416d803b07ce016413382390efa20e411e87770719004e03f89dd0672161c35f802d0e5a2654009806d0c4a02bc2c386bf12ea189403583f9069e16ec3b780f6815f016414f877d044e146c10a88390a6e17a4295809f0d62089203fc9e5064a161c35f89e507f20d3c04d806d12ea277418685bb0ede17742a8804900fe277435f85870e6a1cda03fc2f5035a1e14354855880db276409589dd0672161c35f809b13c20c244f482a105f200b439689950c4a011417a812d0a6e01b43cd88210c420a2c00084bb00fa04dc3cf8727075e065420a83dd0ed61974377406d93ba1894009809f025627a401689e105420bd43cc809b0b5201142c3830905f21cb44ca8537066e1ac41a4835b073a01b40ee80af13c201b40a08045013627a4184807f0d3a068406c84b6815f05040ea853d03421e44057412d90360a94368407f802627744f483390b0e1afc4f0830905420be4396862500fe1f7c3df82a911020f72095c9d913c2026c095855313d104ae4ee89e502561b544ee412b93d21afc312874f06bd004e4ec89dd0026087a02cc72d13d200b404d8995061a011417a81ad0f0a0ab4155876d0616243402c875d0b2a1e3c2a2874501b6035c2c3875e8027004c4f487ad05e90126044865a8027208c4d3881f135a27744f4881705da04ac02480130f022762095c9d90b0e1afc3968995061a27a431280450bd213dc03e850b05b21db41ce8051050a) (ReplayFast.packedGroup 6 0x1044f4818b014e07dc0a8846517ca31c438681e7058e0ca419382cd03de0a641e0845500d2118202ecd630e86067428780bd042202c415286d31b8e1adc31f873f08bd006e4f18dc90d6e081c05f83df0442115422d8c2f003637a41df836700b9006e28780bd042202c415286d30e86358c17d873116e500364f38c7113ba029c0a8800d008203fc5b9400d93d2062c2df816302c209c436d86f713c6161c2a9834513ca1cb406b82250b52212467b801b1a8e1df4137828908be01f400684608037279c4ee89e903161bdc4f1816302c20d140208225014e05442df82710db6161c4f2872d01ae11a46ad8c7117ee2f940cd84650f1203c438f86e90276006c1c58dc71bb203a400e817f1a1615f44ee8041014e05442328be518e2311c5fb81e716e61cc4617844882ff15846b182210e8605fa06bc60d097a19d411e87eb01ad020e2b0808305950b1e6238bf716e21cc46178448856f0b546b8423393ce0f6c1f7847e82071b1c239410183761012065c07109a203342c585ee80a701042ac834f0492161c18b8073018e176c1f488050ede1e8406586ad0fde0fbc081878b020204f41d5843d02ca1f0c119805285532f945fb824a818f01cc063429d91f2183c2ed42938e42168a06bc0d70bbd071e1fd87ee81f30ff41f881c701f1015e4f489e7069e278c331816302c2076c02b425f8b76279431286d50602097a023c047001d097e4f2859d0551095e09e855904bd09362798275049d08e626b81388437115c13140bf863a0fac05f41fd907219e20e0c9950efa010441c87ef008a17a4350818d0f621ebc32240ff988e2fdc5f283070e620cc201cc0ff0071010e61781fd06e500e601c8293008505ee0b182e102f504660208be503361f942328bf7081a0e8a074cc4701d103e615b81c10dea0c5408c40e9985e1522002c0410bfe27740c5883913c21df439681a904de117c3ed85e904ae276403e897f131e080c01f85c9058e180c263860f0c1603e413a800501d21d4a064c80b1a1630bc2b981ed0e3e005c2068149030600c42be82390ac237a46f585770cc20ef436985cb0191011603d877d132a011448685e909ee1d4c3f7826f0cce19740d185810fd610da04cc2e9013105ee09f800f098e0b1c2cb824c813301044ec80990b3a2434022899513c6087c2c3830112ea146c035862902f6086c09e850b09de1fbc33485af0b7e078a0c7c5810d3d052e1f082a481a3351418d857d1a8a27842b080d102960e1a054c29d031e1bfc0548636856b27a40c58476832f0ad40cb430b93ca37641c582c0855315ac2754197832e078211cc2130471079e38682a905b506064ec89dd0d0a141411a818103cd0c1e2728bf717ca1194398854e808301044f4430593ce37642bf8521011d08e600b831b04710c0646d859085f7342c198857d0005047e23285491a16112420786bd00621ca408f83c2842f084c2328216802b1d0c00a42918686198a06cc0f701b1006e685873d0521000e013870d003602a4001424b99ee092a00ec71f003905566a280271ac605520abcd630a1e1d0c0ab42398ac20b0200ec03104720072107c20f1b91002e405800a82af1b4c0ab42f98b961c420c1c37303050b2e2b080db08660b2a17bc27f01b6358c3d441559a8a0552004c83b00110bb609680e0811b02344f042e990721f52148cd0b052233dc2be42839a161c4c1414117880e045c09e424b88ca092a16ec29f063611941d142db86d610a2143c433050d0b566858d4513c21d0c23d8d6f05d20f5c26442cd907227743be8165059a09bc22f803e82ab0b540438154804f342c01342d98d1a239c24242d59a8a278432a864b02ab342c0aa42d392ea0cbc12b42a9803602a43e34157854a0aa40ab428399ee0a0a165cd470e190b06330819d02ff143c05e80150421036615282a902fd0326289870d017a358c1088655013b02c42ba82b080f3356c06c406f985e15ca028c4e100a20274064807909e21c7c109829f00de0c6a00ac6d3054a02c2008c011002a0d2a059cdf3016505be6f9816e856337cc3bd42a99be202ca152cdf10ef502f66fc80bc854737e421040d98702036214fc32b01b10a6e3aa84fa85230e0427d428b8eaa13f2143c38109f901e603c842a850b1b242154283898219c213fc7191aa1031e06389d684d31b441344225844a279202bc05713d1046608c839a840f081c4f441a18342279a049c0930a1107b638f81ed02750936368824c84db051c326402d88ca11240164269894604e409e85050e1107564f383df011e0cec0ea425b831a1042046c70b011904ce6ad813284a7279c1f3852d011d093616181388497342c20e8427031d08ee187848a82471fbc2c8813c8213182c3078122805b37a46f58577005901460288108821f043c24f423983820692041c08308d108d64ee85050d0a129a115c43d08a610e2112c90d0e5a16b42c983490fd2090a10ac43d08aa0ec2107c15b1b8d036e39580da81831d0c060847a8413092c18382fe840f0d0c17e411b8642081a08cc3df046a0a34136410b898e042a08bc11b022e0462103c30105fd07ce15682ab097d05e62648178823327943928119093106de5fb81b683bb0f9c1ca401d9a161c7c35e80310e52069400e85ca83ab1fbc0b181610f6a15120dbcbe508ca0ed2013c0271a9d)) (q (ReplayFast.packedGroup 6 0x46c02b8177069e08cc18686bf0b76001431281db03b2075c11583c5028e09b422083dd018e27cc3e086890dce1732005c04117ee2f94232800d03361e240058c710e3e088c6ed89e513d2029c6ad805313c2351421980111b0a01f44f18dc719ee0322008c05313c201045fb89e717ca1194006819b0f12002c638871f044604ec6ad84331a8a005c4f489e5069e342c0028445014e00442df866313b230bc6e38557008631140d281b70062103423a8561004e08846b18743003500464f3800513c201ec4f4834f00ce279c4f4834f000a278403d816302c209c400880a713ce0c3417f834f04660014020818d0f4a10b4229845913b20c842b681e5034607ec0d7875900d207f2008c9d900e20ebc4ba84b90f6e278c008838f0abd01c64f3816302c209c44f0834f000a029c020807102ca06bc2b28645034608340f2825904520df2033c6630f1e278c4ba8079031a019c0384079800a029c0f0828f03e215542ac407193ce0c344f0877d000a029c020858f027a15643f783fb1226241c402855f13c6161c0f8858d0aa2176c36380c705c612ac2da848680d3071c23f405380a627a415089e713ca0d3c05383cb0466023c1fa83e513b2046c03483af0972114c04183aa80d3279c05389e90542010400289e5069e014c4ec811b011e0f941e583f50cc6371c05a878f0b5205dc0348d0b17ee2f94232800d18e21c7c2228c2f03361e243538c450a92069439e83091ab6002c111813b1bb6019c038830319ee15f41f182cb00f208845b98731089211d437f82f70da6144c05e821101620a940d98107019501c6053868500e1020e2b681fb03c501c625583d900e6037a034c9e7000a27944f4834f054206343598793088201a44ec405393d227944ec80ad00e200142c889e702c2058c2df82a1069e029c1198209023602d41938053075e051c43d84b9039e063c2298173017d014e4f3808b010e0014053856500a61912038c5bf015a279c00289e913ca0d3c35382a113b205840b180a7046608245b980b500e2279c150834f0abe08dc04f87bb071e1222038cdc700e21a1411a87870b4a09e40e78441087a12ac3e08082817f00f4067408380e607d2038cd5b000a111463889e513ce27a4617804117ee2f940cd84650f120d3c3538c450a9206946858731089211d4389800d0e3e1cf414180830016088c09d807904420c246ed80a7060602fc2e181b30fde01c407e8805096d02fe28780bd042202c415286d305ee33dc37f40b593ce0d3c4f184430abe0f7c11b8378815b279c00289e913ca0d3c15089d9031a1acc3c9844100d3116415089e704560d3c053823302360eac2b6819480cf00140538565032d00fe5fb8be50e6231c40cd84650f1230bc0c1400d83361e244058c2f0ae5001600289e913ce277409489d8800b279c00289e9001a0d0c331816302c21e044ec400d861a00fc4f089dd13d2279c0028205001a1afc2dd80690316029c4f1858712ea27643fd82030906011c15682ab0f020e742f181870f1e07cc0f481eb0bae1a1c1f881bb04d60a3413b8245022206fc09381b0807f00144f48309016a2762002c9e7001a27a4034803f13c2243435f85bb13ba062c053872d00ce0d0c33183df00fa00143be816302c20ba441c869b068a09c435b863f0e96117c02e826f02ea035c30b880d0e9215ec12881010271019e03489e913ce003401f89e113b21cb42198d5b13ba080c1008d45008224345fb8be5033611943c480f10d7e16ec0c58c47014e278c6e3858719ee2dcc3988217002e019c173851b05d208e2033cd850dae1ff415782ad055621242f18c2f00ce154425e81710cfa17fc47d835907a5019e396890d0d7e279c03380870b7a164c057878e80cf25d41c5872d0866356c137811f0fba158418582c100d60c1202ec593021d00fe4ee86f713c6161c173818b0542017415a890d0d7e16ec05381b90b5221244ec80670e5a046c19385c701ae0894321808d06920d6c1ae839d071a178c056800f006a118c0f584c701ce00fc1d4875d052e18ca046c7e909ee0e3442f852501ba1e9a034c9e50b6e27a44f289e7069e01a41fb81f3017d01a64f489e513ce27740c5828105560ab42f1806913c20d3c21987851ab611741698d4500822fdc5f2819b08ca1e24078800d0d7e16ec6ed8c47005a08041e5808f05c21e3c4f18dc70a2a069c2ee858701aa33dc13789d9040630bc5b98731042e047c00b8561011a15642e1870f08da049416083611b0a203425840bf89062762046c9e1011213cc077808d078e1a6c35a85d9098606d409a880280fb279c016816302c209ca034c9dd13ce279415a400d93ba27a400686e113b1017610a89e8801b27a44f3816302c209c4006848313b100364f4800d13ba1b844ec402d8522279a00dccf713ce27946ed808f07be278c6e386d3031202f410880b1054a0ac40168178801b27a44f3816302c2029c1398c7113ba279c053815117ca066c0208bf708ca1e2437480f10e3e04ec00689e1086635146ad801713d2058c0b0827105e6062c1a28dd903ee03a46238cf7061a007417f8561003600344f0877d18e227744f380a702a22f940cd804117ee11943c486e901e21c7c09d84331a8a005c0b189e9031605841a289e50e5a376413886db0b7e342c1c585870232035c2be805d13ba) (ReplayFast.packedGroup 6 0x371c008c00d086633dc00189df040231bc0098bf717ca066c2328789014a03c438f82131a161af40078d4516e603fc018857d050e311c18387310b56376c6ad8561185e08845b0824b05f6132c26487a9025a1b4c2ba8513002100a615b874280371d0c36982a5054607e413e8ded0aea00660968d5b0991003e4ec848313ce276400680190b0a278c28d800313be0b9c4ba89e9001e0f9c01d809500360d241ad835d073a181c09f80370c721e7409c84c7037613bc0cf82470d7e1ad448688390e5a034c379861701d5006e007800d05fa0b3c2fb401993ce2794007800d13d20d3c17e82cf0bed003e4f3800313be0034007858513c6146c17382e90471003e4f3800f13c61612007c9e713ca27a42c3800d12ea376c6858cf7000631bc4ef8013014a2fdc5f2819b0fca03c438f86bd0402084c62386bf08ca0d3c61782fd0b0a1ef416482d11b8e10dc0778d6f13b22dcc5b08369003203fc0828283030a06cc2be828b04fe036c110850f017a084405882a50da6356c17b400d93b2120c4f3800d05ea2762006c01b1046000c4ef801b13c2003453589e90b0a278c00788390e5a000c4ef890d0eb6278c18b85bb0d7e161c25985e70066000c4ef89d901361cb448684b3034601d441c875b0be6179c4f185870d7e16ec06182df012a0ba41738643062e06ec116802900ee0ee405787450f1a177c08e803d04cd00ce10c85dd0bbe0dfc16b401b93ce27844f4801b006627842c2403393c200344f1800f13d2000c4ef82e7121a16ec35f84d502ee119c39688210a7218843e684bb0bce08642ee85df06fe1fe2014c2e90a4a1efa007c00313be0b9c31886d115020c7c0c689e9121a0c5c4ec81770136025417f872d10921c1c3ad864301861ad4263808d09760e7431c80350792025a006c9e713c200a42c289d90b5627944f089e9069e08cc22e84b9088210f40ac809b0a2e046c32389f31a8e278400789e508ee000c4ef8a6b002627a41a785bb062e1afc399818d01222dcc272877918de2fdc61781cb188e1a4c38f8031135a269c3c68ddb02ee18ac077800d007601b2006c00313be004c2328d4719ee08046378bf703961a4c38f82131ab60a7c5b984e50a921b346e385bb1a162f9439882fb01b6358c110800318de277c0098bf717ca1cc4224847513c20c5c35f8d5b1b8e278c6a38cf716c217d406680c1001900a617a89d8801f279c4f489e513c20c5c00189df069e006c00781c5043a00a41ef818d089a167c0b685b1007a05dc31588890589006e37589d880230ac4059815c801f371c00189df00262fdc4f289e113d230bc0e5834f08ba376c6858d4719ee31bc2dd831f0f260bf43c68d5b046610f422089d916e62d842d5809b02b21394209811b0a2e15cc4f986470d7e1c7c0f686df08e2204c36a8c470ef20b74049857d0062079c06d8d63044200cc00189df0026278418b86bf08e21b5462386dd0b562d8434a8d5b1b8e278c6178d0b19ee2fdc6378be508ca05dc0a981030c5603bc3d480cd001b1b4c01e8189001a1bc4181400d9ab6371c4f18d47026615d4158816f042209f46f6812b0c9e02e4118400593c209bc408824f0e3a13cc2e24003801e0034002830113c627a401689e7000627644f4816302c21e02007c00313d2276400789e7029e0164351400f93b227a4007802d000627a44ec89e702c605843c0400f93ce000c3c189e1000a00344ca80410b3a029c4f185870906011c3c0876d02c2064c2a686350f1e0a3c12f84970e82155c0ef8725030212040d1854b04ad00364f3800313ca0fdc0d089e906c61e044ec4003801a000c4f382b30d45003600289e3043e16dc001400b8b0e1afc024400380820014005890d0b3a27a44f389950e5a000c31286d50b760e442b5847d011202bc00889e30cc6002c00189e913ce001402086d5035a131c0078391121a16ec2b589950c4a167423e89d9014e0584139807b13c2016c006825e80230e4448685bb0daa15ac4ca86250b3a11f4044825f00d612ba001c041000a002c5b989d9007e2fdc5f2819b08ca1e244058731050a31c438f80111a8a00c46ad89e1086615840cc84f5053e27a468580a719ee15f400d8557005a30bc62289e31b8e0264001838b044236146b186550cc2038406c401b800a2654020890d0b3a279c05385bf02c605841a6827303fa1df4022859111c2239c0d485e9031a1b943f080a28023002c3968005132a24344f480a703720e2417480110b7e16e401686430da2278c1808174802300144f380a703720e244ca8041121a16741a681c100b6087c035830106ea09a2005c011001627a44f389e5069e006c4f086bf008216ec00289e7014e1b5c3fe807d055e0ab4155884913c6178c354858712ea0b843c780490226048a00dc01113d2029c0dc4011800a010400583910d7e16ec36a89e913ce27941a7801113ce27a40bb80a7054216a44f2834f0466002c35f85bb13b2046c193800d011e1e3c1f285d700360ebc25c8453019d006e35f85bb13ce14541f280a7054216a4193811b02ee0d3c11980050c4a18ac0d580cf03a608aa008c9e1044e01ec0bd80110efa01ec1c885bb13ce20e436a8625069e05840ed834504e21e1c07d81fd03aa156425e89e304c61772008c66305c2278c3f7858712ea012409e400d93ce029c15085a9064e))) (q (q (ReplayFast.packedGroup 6 0x3fc018857d050e311c18389d90b5610cc0028dc913ba356c2b0822113c612d46ad873113c637246a28cf7185e0bec6b18b610e86092c0be8026800b000c01b8033006e10cc4f2800513c637246ed8d0b19ee000c63789df00262fdc5f2819b08ca1e24078871f0d7a0804109803f1a8a311c5b980ff060e1cc42be8031050e0b946ad8c2f0ac20bec1108d630a1e1d0c00c400593ca279c1a7803f006e001c4ba800313be1afc2dd80010f2e006c1bf801f13b2204400082f1061a000c4ef89ad134e25d435f80130b761e5c0dd839906c201cc3f181090bba17341bf88f9100a00f41ac85ff00aa033427c8004803f208c00189df0d7e16ec00087970df60954128803d0ae21bc4002401b8b0e069c2a88004800f000415582ad000d00566ed89e50ac219843698513017a084405882a5056237ac2bb8575077a0be2003c00313be004c01b803f1a8a33dc1008c6f17ee2f940cd84650f1203c438f82130866279c5b980ff0062012c685857d0002276404d85871bb61afc2dd89dd061a0bbc6ad85610036001c01a826504d60fa41ef80230aa2371c0a283690442143c21480bd1ac600541084007803600fc6a2800318de277c0098bf717ca066c232878901e21c7c4f389e5069e00dc5b980ff006210cc0008d5b0ac208cc17789dd13b205641868cf70402084c0258731188e0c1c04d85ab0b0e11746ed86bf0b76342c09b84d9026210d40d88c2f00c60bec6b18743033a001c1f483df07ca175c28b844f04d603cc2288023009e0132003c30d0006277c35f80130b7611945f28d4519ee2fdc63786fb004a00f42e6860d16c202a40a284c90a1e04b405e83e1000d006e01f8d45000631bc4ef801317ee2f940cd84650f1203c438f89e7006e2dcc07f8031086600046ad856105de0c3467b82010426012c685857d0f2e276404d85ab0b0e25d46ed86bf0b7606ec5b083690852358c014819d003e00841f483df04ba069c2a88dc71a3e09bc36986ff0916062427985c30035008601a8cf70006277c1008c6f00262fdc5f2819b08ca1e24078871f04262dcc07f8031009615840ce89d90b5627744f289e7069e376c62383cd0042099c079802301fa188c2878c2f017a092c10884c9016204b40a5401f93ba279422e89e7069e376c5f28c4709b210d41b68c2f1b8e092c36984c9031204b405e801e807f0a84000403780020a844f0402f93ce0d741d2401f813a0842004c9ad0011007628780198da6003e05e80068003000417a89d88003000c00080a513b9000600082f513b1000600089e6801b007c0174007854a02c4108400193b2120c4ec800313be31bc009800d001e001c01f85ab0082372400089e9068602946238d5b16e60f7c23f84331a8a33dc5fb8c2f0396202403f84e50a9200742b081ed002e088401b8be5005a007c41180e3003100de617819b0fca15242198d4519ee2fdc5b9873105f6358c3a18027025a13245b0824a804f03840a180bd042202c415282b11bd20e142ba4001801a00fc04d8027000e243402280010e920b0c26380370031011600189df007e026c2dd8027000e0ba424786210006277c35f803b13d20d0c3a5802d02d6199418685668033000c4ef86bf0e5a1df44f48343121a1d2c3a2801909b606440ba80730b26160408a83c6804f000c4ef801317ee003401f8b7309ca202402085ab1a16001c0078d45040233dc6378be5014a01fc39880ff0e3e085c2be86bd00620a1c5b98c6f014a03fc5fb880900fe1c7c01888390e5a0ba43be84331b9233dc4ef8d5b0ac2088401380010e9220e4486872d0eca1afc2dd80090efa27a41a1874b005a007c26d827b052605d42b787530ab2164c2c081a700ba184c16c812f0d2e1c02013cb7318de029407f8bf7101201fc38f80311ab6158462389df0b7611945f28dc91a16123c3108b6106d216642e08027069a358c15c874301ca02f40fc8c2f016202a415284c905d9010e01d851b0006277c17382e9061a04e40a083430d021d12020c00d000e000c019403f8006003400389e30067277c28d82e705d208e2008c9e30a36000c4ef82e70efa0ba441c830d027213bc0cf872d07ce00ec4f18975121a14d4133823b0376185c3e7826f0b26091c0358242800f276424189e713b200441f3803b13ca27a41a7800f001a000c4ef877d10720bf42fe87bd0e96094c23f808f00020fec1fa8033074e10fc117833f0f16094418c805f0e5e0e0c35f816902ce05ac0ff80070c2e1c1c086836f037a15a41ee403393c6279400883e70006277c047800d050200ec35f825b02d601cc18680c4803327a41a785fd0e8900464ec800313be1afc2dd89e513d20d3c007800d002229ac4d389ad0f7a1d2c10586cd16e633dc00189df040231bc0098bf717ca066c2328789014a03c438f82131a161af46a28c47185e152400e80ff0afa0a1c39882fb0b561afc2dd8ddb086619ec019820f16c20aa42658743033a143c05e821101620a9400c83e0806710cc6ed89e5044200cc3be8433185e2f946a2858701de2d8412584cb0e861b4c28980bd042202c41528de91bd603b447a81130fc220ac313403393c60b946ad81568023279401980111b92161c1ef800d0efa000c4ef86bf0b7627a422e800f040e0a0419d83650fb21b7c128803d0bae204c41285710cb21bc4445848c8067) (ReplayFast.packedGroup 5 0x43cb834307be161c35f85bb05760af415f82a704c218ec2f8835509b200ac2eb86f10b9a0a743f4837b0fa2222c43b860d0c16045c2a380bb04e9003e6a2831b16c20da42b0836b0852358c00f819d0a1e02f410880b1054a0f8409684c9185e0742005c9e7000e0f7c00289e1046e1c5a003c00318de277c0098bf717ca066c232878901e21c7c67b8b7301fe0e5c000800513b212943cb8dc71ab608041098295000e10cc14d800b05420002005cd4506361584110800b0716003c00489750b0e1afc2dd89e7069e01ac2ad83b707a2069c2a885dd05d6235c46a860b0499003e6ec850f017a084405882a50da6007c1b482da8017351400289d9094a161c00189df0d7e004c2dd89e719ee2fdc4f28ddb069e0edc2a885dd06d218441b584290072007c0a2801c800f000415089e0800b279c0008cf70006277c0098bf718de342c0028d85055e0a846ad89e11a8a001c5f2800b08ca16ec35f819b13c637243c483df0676202c00786250daa0e4439987ef016e09bc3ff83410e5a14ec0378b610e3e2dcc028812102920344008400f8006277c0098001000a001c00589e3096a2fdc5f2819b08ca1e246e482a113c210cc6a28d5b1b0a080467b8c6f01e21c7c10980170292003a008c6610021003e5fb8be5033611943c480f10e3e311c5b980ff060e1cc401885610cc2009c32a80191ac5001e15582ad0542279c186803b07ce086419a8007003600bc1e782670386028403082410ffa072403284088017000415089e112ea0abc4f3800313be004c2dd86bf0b0e003c36a839100161ccc05587ff0d5204f42ac821b0aa1003e00189df00262fdc5f2819b08ca1e240008005054227842198d451ab63614685820119ee31bc4ee8c4701e21c7c1098017001e056c00a83a30a9e08fc2b08661033a2d8400189df002611945f28bf718de27645b985ab1a8a33dc20e815501ee02f410880b1054a03d426684c9185e092a00acbe517ee1032007c001000a356c15089e10866351467b800313be0804637801317ee2f940cd84650f1203c438f8213002e36146e3814917ee2f940cd84650f1203c438f8c471a1633dc5b980ff060e1cc42be80310ac21984007838b01ca02f410880b1054a038432a80191ac5003e2b086611bb600543698de9001d00464f28ddb05ca0072002c003014a0012007c189001d00160088001000a278c00dc9e70686053433140118036001401f803713ce010c008401f8e86356c6b1401b93ca001400380008033311c67b8c2f05f5001e0ee89e6800b00dc67b800313be0804637801317ee2f940cd84650f1203c438f82131a161af401f8d4516e6)) (q (ReplayFast.packedGroup 3 0x27846a284330636005c2b082210006277c009800513b212944f184d313ca00044f383df06860034016800913c210cc6a28dd9096a372467b8bf702be003c000800513b2129417782f10006277c00983fb1b92278c2dd8cf717ee020400583ad0a1e02f410880b1054a1b4c00f836905b5003e199850f017a084405882a50da6007c1b482da8017021404089d901fa195c07981a3021500260e6802b0491001e0018c6f13be004c5fb8be5033611943c480f10e3e33dc5b980ff072e00144ec84a50b56279c003815b13ba356c1008213188e0a54269802d096a37641fd80f9001610cc14d800f12ea000c4ef89e50012) (ReplayFast.packedGroup 2 0x13b6275c4f480030002001405284a513b100064f38001000a27642d3802f0f010006000800513b2129400189df002631bc5b980ff13ce001c00689e306860f7c6e48d5b19ee08045fb8be5033611943c480f10e3e084c4ee802d0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400008090000000a0005000000004000000084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400008090000000a0005000000004000000084024000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400008090000000a0005000000004000000084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 122, 156, 158, 173, 175, 204, 207, 215, 234, 242] 0x40400008090000000a0005000000004000000084024000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
