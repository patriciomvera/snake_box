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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaac156832288fb11f43e084978fce0cc224ac5ff091627941a783fb07a901be03786508927277422e849180f606b2247c59910da15d2245c60514ea17fa1afc34f13ca0d0c1af89e312ea122a246c0fd01fe0cba245c70f11b22242244c9dd036e289c0d94487869221a44f14407880e121618689d6890701ec4c589dc88ff0ca43f187dc88fb27843de827d0f8111e61ff847785460a7c19142a785520a9c191446f851a0a4c197446d9cba39b21c0c381197911ae1c08cba88d30e0465c4467870232da232c381196903960728bd488bf03945e9445b81ca2f4222bc0e5179d11460728bcc86cb0d945e3444f86ca2f12223c365178511161b28bc0886f0d945df436786ce2ea221ac367174d10ce1b38ba488630d9c5d1442f86ce2e82216c3b9168d10961dc8b44883f0ee45a1441987722d0220bc36d16490e1e1c38b1488230e1c589438987122c1a1dfc38916090da657b83bf06d22ba2207c3bf15c910364ea85128497274c125423d939e08f2203c4f507e508ee11d871113c5100e4f289870e5a231a1ffc30705e90ff63028a5f0c050fce4eb803d018d0fc62c98602879318242c085dc87830cd4277878b09d50e6e07989d8870332c40008cb286ff2eac2c48bac86d701b4033403184ca00c41364367973a0cdc5cf436597762ef409ac59f0b42277409a89e486c72eac5118bac86c32f5c2df8bd881cb2f241a08bca8017002c5c18b7280170f0407283b916920ecc59d839b16560e1c58d836506c60d9c1b5837f06c2002c7358e691555002e0058ab886c30d84563437f86fe2b421b5c36b15bd0d9e1b38aee86c70d8c57f436587022c32072c3b907660db41c3838916ba2d7c5a58b4d168e2cdc59c8b2d164e2c5458380e506d20d945738ae915c62b5c09e8ad481cb2bdc57880e513b10f065b08b6e877f0efc569833315a90efe1b28ad687732cf419c8b3e87670db41cd8b2886db0ecc1dc836d06d20d9457c8afb15e62b9c5748ae315ae04ec56a43b987122c221d9c387162d0e6e1cd838907022c2a1cdc38716310e26580800316050e1e587833516210e061b1836d15f90d8e1b3836315d90d9e1b5836715b90dae1bf836b159d0dfe1bf83811cd2399c554438180162ada1bfc36115890db61b1836915d50d8e1b3836315b50d9e1b5836715990dae1b5836d1cce3994553436d80162ad21b5c36115850da61b1836515b10d8e1b3836315950d9e1b383691cca398c552436980162aca1b3c36115810d961b18ac906ca0d9c7308e5f15410d9e0058aae86cb0d8455e436386c60d947318e6115450d960058ab086c72afc1b0c9d31575002e4e78aac8013002452c800a86b3002452b800a86af002452a800a869b0024529800a86970024524800a800f002451c800a800b00145028006868300145018006867300145008006800700144ff8006800300044fe8002866f00044fd8002866b00044fc8002866700044fb8002866327544e889f0865f274c4e789ee865b27444ea89ec8647273c4e989ea863f002c4e580088633002c4e48008862b002c4e380088623002c4e28008860b002c4e1800885cf002c4e0800885c3267c00542dd933a002a167c92500150b26491800a858b248400542bb9236002a15ac85500150a463a28006851f1d0c00342878e82001a141c73f000d09f639e800684f31cec00342778e72001a13ac737000d09ce39a800684e31ccc00342638e06000a12fc7010005096637f800284af1bec00142558df2000a129c6f70005094637a800a849f1bbc00542498b6a001a112c5b3000d088e2d88006844316bc003421f8b5a001a10ec5a9000d08662d38006842f169400342158b46001a108c56f0005081e2958006840b149400341fd8a46001a0fcc51f000d07ce28c8006839b139c00141ab89c6000a0d4c4df0005069e26e80028333136c003418189aa001a0bac4d3000d05ce268800682e3133c003416f899a001a0b3c4c9000d05962538002828b129400141438946000a0a0c4a1000504fe24f8002827b1274001413b8936000a09cc0070932001209bc007092e0012093c007092a0012090c0070926001208fc0070922001208ec007091e001208dc003091a000208cc0030916000208bc0030912000208ac003090e0002089c003090a0002088c00309060002087c47f0011043623c8008821711dc004410988da0022083c411001103ee207800881db0cd400440eb86660022074c2590009039e12b800481c7095400240e184a6001206ec2510009035e127800481ab088c00040bb84420002048c21f0001023e10e8000811b0864004408b842e0022044c1430009021e0a08004810b04fc002408382760012040c121000101fe08f800080ef046c000406b82320002032c0910009018e047800480c30234002405f8116001202ec0890009016e043800480b3021400240578106001202ac0650001014e031800080a30184000404f80be0002026c05d0001010e02d80008083015c002403180aa0012016c053000900ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4145b88b7716ca0e245a580ab1699027620f8b710dbe275c5b08b6507122d2c04e8b4c8ddf35bc2b28d708ddb277c3578a7d0d651bae05980af064512e639684b88dd330243088c0a868f0d1c19140f581ea27621f8c60907e11b9e3fd87ff13e91b8e020832e8ceb19d457a441f883e2dea286c50d1c651b862868e308dbf107c5be466b8cd62c82324c64916611b6e62c868918b51b5e6b787e91ae11b4e13280e304cd1b3e002832e8d87325c1068c948d83319c6348c5918b6313c51a8c468d63275c0638a1501891a9635f86ae87f7243c1fd89e48d3704cc1d0426984da28241344485846e0b4a1f9c48513ae029c1f94691893210e2345c23713c119f64f383530bf70fe41e544f592be25744fa44f189de13c44f089d70612031a255c9e312ca25a44f0823706e110963f287e113e9105e27a89d7019e282406543b993c608dc2218370876710040a583d6841b1b7c4ef820d13b1064e0ca819306450e762ce85fa86db0b8c3f489e086cf278c1a183df06e10d961ce89e486c70ccc25540e58afe1942069c9dd0b2a1a0c33b40bd8f161e1c196400b86c619f40728365070e2ee41b38425082e002c1b683b307722e645cd8b6101a62d2c5c38b1d017a275a069cb2516721a2c5a58b87165a034c4ec468b968e2cd45a28b5b16d62dcc5bf4417882e2d545b08b68884b2d842128b6b1702002c5cd467d86c22f8a1b1cbf517e619f41b18be48cfb0e1c5da844f08be10d61b08be0870f10d433e841f17020e1c2128b6c8cfb2e5c20f8b7b16e5107e1c38b6116d10e261b48b50870f0da420b8b5686d3107c33e868b070e0e2433a83688d1719ac591467d8c922cca33acaf1098e2bca339cca3000e3292338ccdd000a337a194c9d91b460ca46d2466f8cde278c70188fd1c0919be70183e31c0914362868e2f0b6638b2286c9e30a1919b672683591c9d10b672a80091cad109620b8b5b085a19241d98b36882f1094336866b082d19b63248b348cd72c744ed8b1f00e6275a334cccf0e5e3342327c1ad13b919364ed89630c97161c3284649965a01f459746478662191619c832e8c83164c300462793c609dc138888c8c47000431145f58ed217d2311c22f044d18864ed858713b6258c36486568c33195c4ed46058b0e195a2fac76f066117c609a807d0ce206b22f2c9db12ca194a10bc5ff042e066419845e393c6224c54388948ba71eec4f045d18c9e276a10bc5fb042e17fa2e7c29d052e0cba0dbc1b713b917364f383f707a916ce4bb89da81d309b401889e306f20dc407485b28b6b123401c80c88b67021c19740dd81ba0cba2d8c3db07ca27ca2d7c72d0fb916b64f383e7029a0f322d5c48d065e00e406841df93be061c0b0820303bd04c609881ac8b53026c4ec45a787520eac19745a5813e028c19145a386ba0d6c19145a193c21f0454387c288df11bc133459f8f7a27822c7c443068610e22c5c88f13c515e63ee82910fa515ce6f488dd1bd515c63fe8801066115be30c89f487c70f8c4f34125824a13722b6c3cd13cd15ae4f183ab024a0dda2b4c837107e27d2243c4870799159e4ee842b084606b20e3cc59038e316a268c7a109a114367168e2f0a1a259c4f045658ff21fcc198456393ca1c8c29088df11ca27d22b0cc0f184903de07b89d88abf277c2dd86b68abb279c1a783f70a95156e3e289e08ab324442a6455793ce0d3c2aac3f90a95154e3ee8a670fb507860f089de8aa3232c54588ce8a9f15f42ba454d93ce0f2c52583ce8a47279c1fb85228a970f2c4f3434d9c2e0d3470c45499462078207cc9d9040603e2148c1f90521151e4ef820109d115166f48deb11d223ac19845438e5a261c28e454193b2083c07c453f81f22762079c9d9142203ca29bc951150a255a29ac2f7148a0bca03ec07d13b114ce6a18d568a6336bc1a58db08a5f38e4297435786ae390a297c3571c810b6616c89e08a5b235c46a89f48a5716e42cc84ca8a53260c4bd89f48a4b23344f2419793ba065c29289da8a4f26242ca88c68a4b1a0c33e452386760f2a290c9e511922a7c4664503930e140a28fc5830661147627387d28a371c843ed45198686278a28bc62f0ae90b6616b8a3f05b1144e30586028a23182c30789f48a1f37a41d68dea8a1b38b42268e2e8a1324541e545078eca297c3b145038e5a1f4a280c7f513e90d5e71e83571c7d13f62ce88c689f71914321832c89cf1e6c27344f98d622a1435b44f78c8218fc19641cd839a0cb2276c8390fb513a64ef818b09a5139e3cc832c89cb17ec53c85fc8497092c39889e489c7175c53c85d489c325f44c289f489bf1c9c3ad44dd86ea28fc1bb44db8fb62a5c3ea429185220cc226ccc59037a316a26bc1e313bd11f623e89e089ab2794251840289a7077c4ef44d18f3e0cb2238c35708e101f603e851113b9133e1a4840280e701cc27a89e0899b278c1b88379010e0ea419744cb866e18dc2bd8574899304cc1cc44c592ca253a094c9dd025206da260c5990bf512fe39587d289771f6c54687d88973261c3c087d2891f16e424744b3801226a44848983137d12c64ae897b094912be36286c713e912a63af8a8b0ec5129e4b2896905a512964aa8a9912a1128e435886d065912864ef819302c2077a24fc835107627d224bc7e3092d1276416882b13e9126e18682f50933) (ReplayFast.packedGroup 6 0x21943edc7270e29096612c82630e011dee4ef85bb0d7e1ab23a2c3df13ce0cec2e640cf93ae033c50780c88e870f7c1e8474180e2032a39fcdcb1bb911a66df8d9b08d11cf66ba8d868e77352c6b247399a96357a39bcd251a751cd667d8d0e8ce733ec68a46718ce619c2399cc5f18e91cc662f8c7a8e0b114462546c3986a312a352cc3518a110de21b8c24853b0a74600466f97d23002336c29d17f519a65f48bfa8c8f16d43a28d888b6b145c3a18d768a2f11943a08d6088cb119439f8d4c88cb111c39e8d3c888f106439d8d26883310643618d108833145c20c844708ca331a28bc66919f9106628b84190e72323228bc50d0e6e31da286c4750e6a318223ac4510e663132228c4510e6230da228c4370e0a309a21bc36b08a230421b5c29d086e2ff21b0c33500260a9c1b5429d885e0d845f5409f82b6277c0af86a4803b007400d89d7013616d2017c333008e00ba033c335013e01b40c48066852f0a743b68777052e191a239c5c510c20cdc2cc857f0a2d103e4d8877a881711d4205423f88e608fa1b4c36916ee103c3378b8e885f0da4217866d16f10d361a6850c8ceb19d4286474d869a1d323e8c6750e991f2e6f38df68f9337946fb47c79bce37d23e2cde51be91f0e6e28dd68f8337146ea47bf9b2614c23decd6d1b051eee6b58d828f6b35b46c047b39ad636023d7cd431ab11eb668d8d308f57347469847a99a3a34ca3d2c4671a0d0e0664083808f43320c1c0478b98ae31aa3accc5718d91d5e6168c408017002c60e47518016306a1b4c75106d22d4a3a8cb4f16cd10b6723842c88bf3914216444f9c8e392a21ace451c95027604e8c0488230274601400b813a002c603438788222fb204ec751086a117c227809d070e2eda3a8c41117e11d3e2088bee885b392421643579c760d5a286ce2b0a191d36714850c8dc3389c37047479c4a1b821a6ce01069919d66ff834c8cd737f433a46499bf619aa298cda10c9111ae6cf846a8653367429883291b5114c62988db48e8b35cc3a1cd5d0e83352439fcd390e7b348c39dcd0d0d8719a467c4467999a119a22dcccb08b5115e66484568ce33314223466988ca1b0c3388cc30cd2334a338c67119c11b0e6758cec8703324c1c0444599221112218cc8f086119ce645841888cb1ce4232867319121b0c64c46738ce6329a39ccc730e6f317439acc490e6730cc398cc230e0b3034228cbf9086f0d845f3442f971a103a1b0c66f06c2114421b8baf171610ba1b0c36117b519be5ba866d969e2d8a1dfcae3077d11b657083be885b11b4216866d1ca510b62168e5a88db11b4337866d1ca119be2168e58869b0d3470a866f1c150d361a68e1e8ceb19d4709866f1c1119d61a68e1c8cd719ac708866f1c0d19ae1a68e1a8c9319241948dac8c9314c46dc446b88d60ca46d5446b8a6236da234c4690652369a234c5311b65119e23384690cd2336a234c67119d1119e6758cf488b7116c233866919b1119e3388ce688b733ac679445788ae116c3348cd688b719c4672445799d633c2223c44708ae19a466a44578ce2338a223cceb19dd0e061c084470d863282223c673195d111623584450d86327a222c673195910c623484310d863272218c6731955106623384190d86326a20cc67319511046208845b013a2ecc223441186c22f7a207c40f08ae11142188bb0881f0d845ee43bf883219243358411077e103c33a4355807a275a1a4c35513ca0d2443189e28adf38341fd8e0e844f36641878d9681bb0004136803101ba089a097c7e50fc215bc24b4123866e055c09781228d1700043a487290e091906304864086f3258c4f1896912ca1a2c1bc471f866a025403d80668957258c255471b816a061c101816103d1153e19b854e824b278c1d58124867f0004117833f044d1c6641c88490b520bea32cc98713ca262c4c684c913b9133e19d84ce832f062c0cb41ad93ba0e441cb81ac8caf258c432894e891f0cdc24743cb8796279a1e0c5390c620f0207bc9db0cb2298432b40f381e603da26ec4dd13c514ae436852a89f313e44ef40938672024a1ccc39913c919ee33d89dc8cef19dc4ee46558caa276a329c65313b51c5e32c89da8cf319e44ee42d385a6278238ac0010e091c4e44889e28e2323244f2470991a22792381c8cb13c91c0646389e488f7233c4f2435986b211ea065c0cb13ad1ace35989de8d5f1abc4ef46ff8f86278237ec7bf13c112ce41f84b2881b01f420646fb8002089a37cc7c113c10d2e1a5885a86e30dc44f142d585aa278216bc2d713c10b6e16d89e08b6f0d042db46f7866a019a062c0c513ad033e06789d6818f031c4eb40c98192275a066c0cd13ad1bd6199802e8aeb0de44f1436f86de278a1bac37513c50dce1b989e286ef0ddc4f143a3874627921d0c3a113c90e7e1cf89e487a70f4c4f343cd879a279a1e8c3d113cd0f3e1e789e684370cdc2ba41b1836227720d9c1b313b906be0d789dc800f001c10d41b5836a2772379c3d513cd1bc644989e28dbf22544f146b7912e278a35ac3591375002600489be8d5b1ad44ef44eb8ca2276a240c88d13c503c607889d881df03bc4ec41e583ca277a0f3c1e713bd078e0f189de88670cd4275441f8d6e277a1dac6ad13bd0ebe004848087130ebc1da89f2813b10cc04e8b9117262e245c38b6113ae))) (q (ReplayFast.packedGroup 6 0x13420e6c16504be07324dfcd0b1a5633dc39a462d86120a9417a418d91461e4c4a941858c5a06344ee405b818e016c06441839812302c0c18185065d129e4b184a7046e278a4dec23707be09924ddc23304d926e6080810313e525ee1ef89e30b0e23f42eb490991fa0f3a217c369085e24ec5b848cf88ee22a2452c20d0daa06d23e5c341066111b63e5846d12111f2e4f1846d1bc61f2c4bd88a48f7f11b4467467588da22922b7c46d0ce9089e11387be88d315bc11384688c9311b43244329844e0ca23a7c37f0e9d19c645e867088af22f422b450d86fe0efc2868c7a88b722f422d47a5917a1e92208c37f08210e1e1bf8386853b0efc1bf829c813b0dfc04e4465877e22f41bf84651abd10661bf88bd077e1062382c37f077e1c1223ac37f077e11d228bc3bf117a0dfc28b4447877e0dfc45e84471a7519b61df837f0cd926de1df837f0a1a31d221bc37f077e10da1b5c37f077e0daa217c37f077e10ba1b4c37f077e0da2228c37f077e1144628475780161d5a3e8c46d0fa10d36236834c8e9b11b43a6466b88da19aa3e1c56f0f851f062b787c088d7089c2354531844e365429844618ade3702109c56f1b85056623083f5064e084c1d7415582aa056419149b5867627924d9c16102c60c8a349c6c1185e30e2347c6930d1e0cc2487c90f0a9526c60668a07019526863c6878f0659267e4c4891b92c2246a2ecc5df14de17624cecd1f052e34824cdc9e7080205742a5407380e6276a4c7c63d131625324c6c5050fad0b664f0830905b1154640a885d0aa1260e42e88150dbd1c76198871d0af126063f8895d065925fe4ef815b0402079a4bdcdf11be615cc6ed8dde92f31c3c19849779bd224f46f5497193be080c04c81e492df0efc1bf836b0dd215824b5c3e702a225a61e68a4f079d20a63a58839105118b631689da92cf23741de89e492bf1afc4ed495d93c625843a8c70b0b1509f642488390a69002e1bf875112ba2fdc0bf827d00152576208800a82ff05fc5f2456f93ce36ec1a48dbc86ff0dfc4ed446d8ade279a1dfc3bf06aa11b213ec3870139053e04c814f04f9251e0f8890109d524e64a389390e0124f647b88f5066124ee5c48105170d24d618482fe926315e4240427d808e00ca138c27d04e21f72139c28704e61f72019c0330de924b61fc83d6906f276c3418836924f276c34185850c31249639688d287c70f8c4f1421f89d6087c32a4923806e1bd2490c6890ca5247e21d8438923b18242c883fc923721744a8491987f61d7a48bc45d0871019e03d80669173277c10088b892231824198490b8fa622cc3ee81f9066124266f187cb114a37c46f9850f1bb2377a482cddf1bd9240e4ed868509e6194e4ed865314da19521b4cb6106d124062c389da91ff33fc68948f39bd223dc6f5417f981205fc60548f18d8a1092473c9e506ca29041d048e59b9a377a343c39d0b3a1a1a471cc090c36302a470cc31187115c607f89d8840f35bc2b88d7083fb081c0fe86f891bf156c102859e91af061c0c48322812701e404948d18ebe2a243b045218432092429048c593b61a0c46248cf93ca376c28787c51bc237c445248a3930e118c4f243a7874e228a466c7dd03f21f4a465cc590d1e316a464c1ef03d627ca2bbc57704351a1e0b786028d031a04343485193ba1a0c428460583e218144ed48c780e6031a462c9db03e2160430c48c184360cb2110c2210c311a1e34389f4917f359c6be406980d21bda45eccbf0472330245dc9df041222e60ad84d2916f0fdc37948b5814e0c3417a48b38e421f741438764915722ac24b87d8915f080c27448ad8e421d92455ca670a0a2242454c30905e905d62eb81750bb9229e1b6832e914b1f4433583570e8e10d4297845e91470e944f94197831627744468a67032d22863428330913f080c4ec489d8b7216f419648979872313a1a3c34713cd225627784329127279c1fc888281bf037c0654891892e0cc439087dc911f162c11086b6911b27742c886830cf522264f381510adb279c1f0856c832f062c0cb89dc90ff21fc4f3488393ce056c2a5487f82b610042a541f793be07ac0fb81e4832f16440cb46ff93c20cc424b84f30dfd09e6198828f04f21202226c979089a278243ec4eb03fa186243dc7750ee227d243cc9e30b0e23f436f48698d7e157a431c0a1014a0c8a42dc6bf0b861ae211dc3fb079d08e611d823913c121661fd84010eb50176030805d01991c36386868a90af0f9c01d826490ab06c451281b290a70cb42e2836290a3165433d484f8d7e21362dd86b890970d2442345c98b9205441da46b3876a29ec35945c7921a0e722e2c5c70b8a0cb2423c5c9079921160a683228aa315444f248438eb61d7c13982168b87170c2e0832c9083099c51e826a8a9f17042a7483d8dbe0a0c2c548378b0a194a419c85f10c20cb2418c15b0d7e16fc20f482f87be0d1a403c85f100d2076226844312a516ce05385b2902b236446d8330901f0d2419d834f13c6202e4b1894e901302943fa48078e161a2a1a3c3cd14561bca1a2c345068d201611686fa846306440c7832282fb08c437d417b82f605f41974803846e0fb413247ff888610e22d9c20103da051c0f4444d8b6611344f147fd90ba121c3fdc3df13c51fd601a815d0de91fc6432886706591fae31589da8fd3) (q (ReplayFast.packedGroup 6 0x25ee1838237006122be10189d88a93277c2a484d68df30c3c37c483f8dca20fc4c880088fdb22bc4ef467b93ba26243158851114219ea3d1c799097d14063f685008e4b125c19887250fb90c2e18589f28f171e8c2c541e793be078450d81e68eb31e2c3ac8c5918b6314c6238a35188925ce4f189630b1525ae4ed896310f91f060c58970844f029c05586ae8427089c10945318a62084a22bc5310f8110c621884568823104460b47c3813a3062109c2130f85191e1098dd288d30ca46ba8d8c88cf11a445e83bf06fe191a22dc45b117a119c684495788b63412230c45b1a050ca6194846088d736442354915816e29a2480c3fb13cd118e4cc846313b91b2636489da815328244ef80a909ae08244ec427993b6278c2c388fd10fa177430c8199044609e22c2c11f0b09024e010809290f3275c07f8a13019915462a889e49087260c4f1482f9302278a0cbc185032d03ee3c480fa831b11740c6480787ce25ea0f8c1ed03e224042ee47e993ce245448689b50de51f2e4b589e68f0f07b40f889010bad1c3642f870c8e8b0f7c43c474390d2277a3a0c7990fd11c4e3a189e68d6720bc4f343d587f60f5234dc9e508ba1a6a1b0c00d06c100ce02280328d471db42e787770f9519be1e289ee89ef28644ef42e98d66277a172c787100d0b7e3a289e6858f06142df86a309a508f611c823c85871d3c337420b8e82275a0eac337064507463148a5e839f25cc4ee41c9840627720d7c98712ad0436424883913b202d417c4025804a212416182b9021a20e417c410d816a2762031c96512a5009602f8063004a0b0c38940f59316254a058c35100cb0d4c19140598c66253a012c9d9004a279c16382c305d2017c032805900c60ae419c810d035e02c405a8a5d05ea1df40e585530a16299c397872d0e4e14fc4f284c703921bec0e880f5104a208c3a584d309ee28dc0e741d193ce1bec44980f509a6142436a85c51085073e36a85c50d7107261a981c8839706cc24489e5132e16ba0d7ca6d035d04364ec82b914360ffc4ec820313ba0ae4174802514da299c16f82e50efa154c0e7877d00be016450d86f7040627740e581fb0416279c08683530e4e07220e7c72d13c904364f383cd0a9604341f789f283930d241a8833b069e0c8c4f1833312c213dc4a841af836612244f289970e5a1f5207dc9af13f903d64d981d50ded009617481af13ba29b454581af13ba0b1c16182e900be016403182b901ea06540e881c90a7e279c17a877d0aa61cbc5438025019903d654581d10392018c02c81af13ba03d453389db039e06144f382df05ca1e044b2895106920f342a580fb021e23244eb4a8b951602d44ec4a8b8586017c03180ca950f064c540c5a30df506be16382c305d20b7c172805f00ca016403182b9035d246e3c08987123529fe4c384a4949f279c518c3df079906be3c08a31030a279c0d789870e5a1f720d7c9e5035e279c0b1871315020cec527834914fe0f3a540c9e70a960fbc1fa88c913ad29fe4f189db12ca1b242c388fd0c9a1ee42c541af91ae0d4437d872f0fba262c45181af0726152c0e7871294fb363c23545858b0a278a53cc0490de929de1aa80cc94eb1b544214a6f841a134a536c78113161f62534c0b906451c4e4eb80a70195161640a85850e252996306860092e7080c244458d92e61ad22bbc58d0aed298e0c58916818b033450b80c4948b276c52284ea94c3276c3648587148a251a52fc4ef0865297619282fe816302dc37b40ad815a02c419140ab8156275a0a4c2270f8100ce04b81490065296e2b989e494a3294436b89e0941b276407a8a0d0a7d29666bc8a5788c2362c19448ef91de37aa42ac85513b92446306891094ab0fe44f24a53844a0cc2528cd6f05d235c214dcd1f0536348214ccd210532347a521cd1f1486348239ec73d08d129264ef85bb0daa1ab2456c839115919e608289d68cef19e45398676889b11344ed4a4793ca0eac09688e6936326c44eb4a4594fe1742073c0e7065d29066278c62885f275c5b0842e8733071c26c89f28127123404940e1873203841d04a3f8b2624342fe8a7d0c0128ee30485910c0528e64ed86830ca528ce3c88795065910ce3ca850b086528964f18963130516960b1800d006a1692511c3df046a288601a8264943f277c4d7832d09f614e41da43898202040c1c4848c8d8331a43608c45189d28660f38a1709a5169619185a50de9285662c868f18b5271e25189c69427025404b832293df0eb41e189e5065e23a44f74a119afa37c46c78de108d6283e1098dd085af28ec16b4a0b93ca0fe41d048dd877623744f24a098a7614e4196427384e6141a078c0ef142a03c2503c07d0fa528164ef853b13fd280e41c87d293ff045408889ff13bd27ee4fd89e280e701cc4eb4a01927a000c19749ff8d7e170c35749fd8c6625944ac49fb8e2629bc35b49f98c7a26244ac49f78c66276a237c03908dd27c64b284ea93df000c19849ed8e561c522b8c96312b114f629e857113d122964ef88a50d5a18f40d8c9dd036a28440d849eb862e215a4f4c9d700720c5c06649d5862e26f24e9c9df0c661afc37649d1921a100a4e7c8390b5d27164e289de939b083433d49c39386276a4e5c5bb0bb9272642e89c7930e25622b8c57113ad271636a877a938718cc32649c18a76) (ReplayFast.packedGroup 6 0xdbe1ba8a4d06dd290e68f8d2115762ada471c8e30ac126fe5928a43137d2d5e6898b4e96ab02ac05383b496a731f422248dd9bd223746f5442f885e19a25a8cc1316412d3e6948b2496872d0c6f546759a5a1ecc58f81491aa61f146b3867495fb158461d46e18ac21b0a297c6e10a5d1cde57e8736969b1cd41bf8736969734046894a119a522c946a74525902a149230bcc091816060c19c86168ceb284433a4b499ac629625a3cc7908612d162b08c3b189d2d0e1e183c5065d2d0636a891c8c2337a43088dea967f18242c185da967b1db445647f5931622aa022c045012e1fd259dc58101ed00be01a802e96731ce459bc7350e6d2cd6186826491331c3c44c40f181e2276202cc96500b12cce24680f28c97276c4ba864a966331643448c5a8bff29cc2ff41c993be061431581c909a529264ef863d14912cbe10180b509a52cb668f887b1a412c6e2ba8375089a2c6a391c7230eda1d72595c9df016a22ea594c6090b02177a4c6c7e713190c2e18582f6964f276c4ba858714892c4605a87ec86070c8418182f681cb25d40724b0f8efa22aa3edc70b0fb52c06344832e95571e04555471593c61c3c580461b8e161ca438a46178c2e186c19847418e161d02586cc5918c52b8622a891e930720e44c148e991d20cc255bc76d066125be18589f304da03b417f476b8d0a1a0c340876b06611d1e3a3852e8f7f10ec21f89f2885f2b84217446d9622191c23687bf156d0ca65878b0d15c20ca2233cb0f15c22c3423347c3961a2b844b74675962219d239bcb0f0e6d14365708b0d0a191ebe58787ae8a672c3c299429d95c20a72232cb0f15c22c343e184648e0b2b84586870488eb2b8458684748a2f2c3c5868ae10f86145a336cae10cd926de5708b0d136d10de5708b0d086d0da657083688ac32c342b04451961a2b842284757961a1d5a005cb0d001630b4621435796220d5a297cb110a5d2c965878d3e96472c346154b21961a30a258fcb0f1a812876396870885fb0bd450e82fc963b27942c988db08f5228634188a0806f00dc059802e963716242754b198dd60bca223c30d10ad10665868b0f15c2106439b8b13088d184646e83391279001e30880068e631cc42184b1792c6016251ac953153a28d258ac78900c52c4e5218d0a96232c444f28e35132e38da588ce3508c638da587cd35161e34d43c28d36961f27841528d368d833154360422184920882344c689038a2772586cc1f030a3082585c9e707ce0d1a349c9dd188e314c3494b09814e0c3417a42fb861a0bea583ca0f1bc12c163a4874b06592c0e24e855a94430c5c5104b0193c6236435b4aff93c608dc1b3484582a6211257ec73515f71ccc3384af993c608dc221857495ef08dc1364af5868a26cc1e64af38e721cf2578cc590382316a577c1c5185e316c61c8a4095db080c0a881ed013207a2542c185150a25fa575c32501360bda17dc32501360bea1b5cae113b22dcc49d836a95d30fa41e74ae793ce0d0c3594ae5865a28cc38a4ae3885e2b865a580ab169918d661d8c4f157106160c2863513bd2b7e2308d1695bb1b744fa4a938c5e18c419645d393c2174c54986fc95b7279c1a1888895b3279c1ef83430de52b5e0a88a8d87ce0f3a23dc525151a11ea56ac15702ba1262569c153029a1262185c303061522f64ef86330dd916d668f85cf1a410efe2188c6318f10dfe68f86a31a410a0626382810eb5017e169805f05b50ca63e1832906fe22f41df85b51b1910c63e1843088cf1f0c23346718f8619c2222c7c308891e863e187a087031f0c1c044198f861062223c7c3088d2b464f18443067a15d2567c9e112ca167a566c3df13cd24661fb89188403277c10084d29597029c4eb4ac988820d62563c83d04920cc2562c9650f022542262c78909892b0e4d787931299238663386c10db623824e6c4d70a92273246ec8dd12ce0cba1a4c34913cd299625e8a6495831a3c4ed4abf8b26184c3014a1793ce0f9c0a883cc92ff277c4bf8a1711712af639087e30aa5232e46589da9577347c3bb8d209573319461786c2956f371c6e64a0192ce2802529c17514a6177255ac74b09861d6a559c9e50e022a6c38848698c4a277c36a89c514d621a2558c4bd0eee1d72557cdd9070a376a556c01700221262337cde91bd623ac3374aab92c22722554c9e7116e28a42ae4aa793be02644b881e513ba08342ce86028b1316244ed4aa593b613bc31c84ea95471c844884aa18b32135254cc07d0acd2a5625e860d0bfd1d563aa8216940323745004a918c1a12b42ec4a8b93ba080c0d980830c9d12ee24b87250a0a12ea543c09913b128664f1836707be021e04385748b2f044c08b85b90afa165c50c406193b2277403c820301f201840d949f9935e27e2534c0791419299e36486ac8d771aec36686ac94bf18dc31c832c8b6f160434186090b6d28de2cd821a946b1e744a64a2f889a110c4aa46f593b20c9402386f501820e6a3e1cc870d92321204ec7c3013a286c5ff409d813a305a50dcc09181628bc5fb466f9bd219bc6f54a198fe22302480c2a111511bee480854a8487090c37d49ef87be08bc13249b58e5e091c3ad44c993ca117426448b7869e22da4ccca1306c118d631a89da8fab1f4c54887d49323208c17a498390920bcc05a89d89303276c4b2862b0ca5)))) (q (q (ReplayFast.packedGroup 6 0x266a0bdc14b02f605e2439c86305e920ee277864a8cb71afc2c385dc8b07278c2c188db0bc5181e279865a8b1b13cc5ba44c59222181a248c4c513ad03564ec865913160354248451f95c62eb2262c9af13b20c34575449f9bd618444398174892327741078b62851726544c64261848a0cba111c9db0b02177411180f684bb160449341a193c6205436f87150a3d048e31989af098903d631980e392ca2e72059c63d01e902260ad83d680cb01944eb4085841e1242032c0b301c61e040328987010a018c4ed4085930e2a1448d89e30d660d2456289da80cb279405980e30f021004186804913b20214025820f064a0974078807b011201944ed80630cb209841e8406581760192044c9af15d502164ec820f00962794099840101360c940788b33051601ec04787cf064605e41a98089010a282c0d0812280c718cc0314261811e1f3a059c0b301c627744c5863d162a276a059c0e313ba262c31e878113b62b141a489d901661acc4f140b3864a10044cf896113ca25441a485cd0166152c130809102ae1bac17b425182b62e4441841d190c60c3417f40e384a20d0c4f189db0b0e0d2411c89750b161004484834f06ba02ec56a89d90096038a0c8c53903a104a64ec807b0322283424681c10251120607b85dd02ea28721d9c9db0c4a1ab433080f685c327946ed850f12090b2624b80730df9094657389db0d7e08e420089e3175225d42c384810b162a6c2dd83b3174a05d424b82c904a22522164c9d716be2762128c77d0bba0b240ba89db12ea21f430c8a53127a0b8412882770d3627742a9883b093e12744d3858c8f9f05745d142cd87d20f4212dc9dd041e2ec2125cdf90cd5038e19287cf01c60b3412d823d04960a2a059c04b08020bf4192826104b60bcc14583d7016602bc0478ba2849b23bc6f4424b849608fc1264b9f81760d745cf4bb3902a27ea546c14b15192ec64ee845d0266193a5d7c6bf15261aba520ca41168d0ece1f383b2975b0b0c3748b509757128c4f64b3393b22ccc071c0d701c60a2a534c9d901fa29a25d4c8fd0de504ae4f2812b0756239a5d3c5bf0a95266e200899b1746152a5b1c9d902ba055c19186eb16c52c661928b18974b278c09381390b06294c2404ba382ae0c8a35ac8fb0d690126024880897430d0c3794b9f90c6126a5cec953153e253a5cdcc6308892e6601d830d01912c564d78b1487f70fec4f3436b93ae2d841b54b979a5a1eba5cacafb0db6276a5c9c9db0e0a1b6c57d476b95de278a3b4c7690ed52e4653586ac971f0c3417e4b21823a081a568c4771641264e31e8950801320ec4c986e500112a261d68ad0885b0d244a8435786ae10b23ecc7d915121f5a0a3c193028d2e3626184a28e63011424d45458e6215142184b8b908a0f325c2c09b13b12e0e6bc846a828f02640a34b8193be24542a34b7f813629725bec9571a2d2dee6bd846a96f3064438f48c188e60cb22e2c5c511811f3e3758a5c8f9b279424b87cd0f9e2de2493c625114203da358c927106e1b2403986b0873b17141ce832c96f3164c55948d1897a1ddc4684b77956a0cb21cec4c30daa0e72419c53b0a722824419870b13d92dd631288a10cb52dbe25e875a943b088c24b445f93ca261c50e4435886a117a31fc9e50b3a2bba01bc6eb006e18fa5b6cab106612c362c987108d9f277c31286d5083d18563a486cf160913ee4d7874b0e9213ea0c1c1831619184e309861513e907a6544898c828f07b40a381e896d70da43344b699a5a2b5a591c2a116430c1c17e4af59b9e377c6f9866b069a10d457a845e8e671ccc6a74b1f902a2492317c03b061a031a072c9db0c5e039255dcb4f164a2aec39a8a1515f52bd629786491bda37bc2878dc70e7d2bbe4f289950e5a2aca55ccd691af928061a0848c93330e0c58d47a181fa040407f8aee8d9f28240e84183988e27743678183157111c623883b707111bd66f48a011bd518fe192849905e5029605286f4802b004c00a89988b2f046c31f85968b4b004400785a488b71e8422d43818702116a3d2c7a10f49113e1c087a486af0d5c227443586ae10d23d7cb1f0f5d2bb658f8d5495af2c7c6a9441188222c8a04ec09d1645111663f8444916f3054590449587d212523edcaf513cd072631981c88c37217c30d477f8efe1f6a434c18b15d920fe56b89e68f8322dc4f346718f82277a2c2c1270b09024e489883e803f007c049402f812e00ba2bbc5b90aed18ee43489de8a9f18ec430859b0a9d122e245867086df0dbc4f14abf8d9a2afa5b3c2a106120bd25b2c6c903da1aba5b1c07b01dd039607289da912b142c44a447b93ca11ec38489970be126de4db867096bf0c345754b43968637a202bc64f00ae06d2322cc630e6118d6322863496bb356c6b144fb89f62aaa286c2a107fd10c6286843096b7205438446a58b2a125a0a1c143065915862b086a48d871b0c30b85608b430c3c18b85a0891730bc4db412f825e122a592cd2b16492d5e10686ac95df040c4f1833d0f7e1332399ccff16ad19162a28c62830715840028aef030507a610481e88a8b1b6c62343c58e6619c21e1cde91bd615141e283c30c892c0662c8c5b11c7070458046cf988e318c55c88e31429071662c8c5b142a07140e086ce96b3010c0634ab78c8e3782526cd1f0ee23482399c6e10e65) (q (ReplayFast.packedGroup 6 0x140432089110bea0a3c2b188d305be282a054c113022a14ec4ef89d7027a05140a0815b10b202a41e789db0d92201a5c8c06d00aa129e18b84a68a03141428087de850b0a14077499b9336276a4bfc9df11ae25fa444c34910ba22244f14add9632278a0f4c5050fce262c3c081e914d90b5621287ef05a92afe2e185d6952f1b542af435393ce0d4c2a54a8d95aa155a4cbc2a105f51f7622e87dc874f0fd41d3446388c6265c4f24a2d8b760fc455f8adc8df31be411c82649387278408e8127092e1e0437e489f898e227c077483580fa20d24cdc96310ba2872208c411181202741c38be5145a302a158c9e10f0a0ac231fc63f13c10b3616689da8c6b044c31a48338efa20ca218c313086110de5c889de862710dc18941558022055205ec113017925ce21b897292bf266c4f3475582322eaa3a9c7530ea9249e49389da85f320e417c483b92be20ea293c52713c923be47789e692ab2e644eb4895951a279a317c62f13ad1e0e3c1889492430f9c4f3440987f6102233bc955152e253a154c67713b9025615489c280d30254034416d841a05b2453c8a71add237e03989650c56248245cc03d018d1b664ef88d7117115ae2bd86d8824b0d04092856b0662113446f46bb8d76277a514c9e70a9628a4379403187be00c25e4c3df0de52f1e2358d791af61b5c6a38738978b279c1ef87da8aab279c5ce894f13ca0d242aa4bc390ba06ba5d7c27106612b365d789de944f0d0437748a392220ff23eec8a3031a2a744a645a99366152a1d1c9870fb90e7e5668346842327941d18a27073d050e108814285f321242d482f8978308e416948a79ae229444534bbf96ea294a5dec7210eba1db41364bbb8c66258c4aa4bb986aa099a5dbc5a716352ed62f985c49763276c2c3862b0d9218840ba88a0841703f41054ba393c20c2403682d2845708ac1214b918406235c2694b7593c6161c4b1883c96c726bc3c9898f81662a744c74b3393ce19f41a88322964f18cc58cc96312a12c0e4f3815706ba0f2a57bc9e707be0d0c1a34ac393b618cc4ed85870d7e25aa540ca810645270e0368b78932720e44c3872d0f26233247ec989132520ee03989c2850f0f7c57b427584ea0a1c3ae457d9076276a247c57d091d0f8e47e83e29537279c1f483cc94f316fc1e64a3787de0fd44dc4a358a7e0e6c03e884913161e4c3e947f79ae235bc36286c70fdf1fbc3fb89f4943b06140c584a4943318ac4c484a4941721744f149f193ca243455942298452090a4cfc9df0c661dea4b9c313168d242641c8552920b276c36cc6bf0db123864f1822f06cd20d641c85028fd7281c29f44df9072137a3e7cd7b14ad13ae039895f09d51e2e4eb822d0466284c197848d13d115c631985708e27278c11b8a188db327c44ed464d8c9a276a345c58712e501d6251832d09a21a2a034c07500d11a264b187f112b1193631986bf0c9903a602f80e88387258c344401f803e06ec0e189f28aff18cc19687f10afe1712344c7931391196636686dd084918fe2128b028c6b16642e2454590fa0884198454193b625d455287f085af1a2400f415582aa29e216ac9e105ae0b5226dcc390d2631544704491826a167432743b393ca243431f41d38d9206140e986ae819f275c46480ce86272b8c3a78bff16a230ec228863513b508066f8866b04010bee1848b7e859b11d42a2427b988e26da127c34906862542123c9d916e624ec33642018e9a1d1c21a41a18626275a0bcc9db09de2c9a0b6c07d01dd051e18389bc8257261c56140e1830a08043f589dc81ab1d24504404b8156029c27c4037892203544ed803706921e0402c403781aa276c24880370f0203d201bc9db0c6600dc24884010096027c389404b93ae02ac4f289db0d7e035401b84910802051c4ee81330f02018c451865902560384505872f048e2764025820f091a29a407985410b4e05ec424807d00f6000c26d87cf092e0b342dd83c8828f03544ed896509221e04059412992c21fc44a740f18f7e0dca06acae7006d021e0438370817b128c51b406582ea125a01bc49113c6276c35f858712ea276401b8aa513ae03c41a488650b86278c4ed80370c66275c4ec804b12ea1244200806507d20f4404f80bd10ca219c50482fb064a1e7406a8a3480cb278c4ed80370c661afc4e189750b0e276402584910802019442e89e5025205b42f585dc825321fc35640f193c625d405ec6330246253c3ce82fa80cb1e2c4a740378b76278c4ed8065080224141ad803707d224243e780bd0c4a275c4ec89dd00f6083c025826904f603c205ec401120a276c4f1834f13ca00dc484815b06b61f3c19a89d906ba05740bc88f911f60fa42c386bf0922019407b809f04a22814055820d13ae09a414680bd076604a205ec24f13ba19742a7865f0db20cb405e8681106a109439587de806f0d244ec804b13c6276c4ba85870b161c2c01b862515262774199820f0b4601ec4cf403793c6276c4ba83490b0e162c385834f13ca0d741ad89d90d7e124443e81a113ae052c01b8045028e1abc2398a08933f275c19280f082f3126458c416d841a052c1e8816d02f21b5409989dc920b276420089d7120a152a0d0c1750341127e6f5886f093d120e241864e931b14cc3d948ef8026005c477493d861a12645bf4905861a2b545bf48ef86ba) (ReplayFast.packedGroup 6 0x21cc39689870ae2250c3e983a313ce0fa44d786950d3e1a9c4a2892913c602ac3bc835d02ae2a6a3bcc90d0ef22d9c3e089e1152a1f323bcc90d0e5a261c3e981ab13c6217451789db121a278c0b2832d04aa2a543bc4a2f919a05c451888150432234a439c90113c21f8c43983470fad27f618682f690e70d6c21388728faf243454a83f1066115c64f1885d130e15c43c089fd13b507ce3c08331092e270c0f987d689f713ec419457193c2278c4ec8987164615c44ed47eb93c6278411b82a101d10e6e1cd88490fd5217e2268a2f10be278213dcb9504f52fee11b8a208e03109c17a44a7894e004c00680ab0935129e19a853b0946129c4f08781135e261c4fe89da894f1c0419a853b09461e4c4ec809513ba27e4036800d00260a9c25389da8e03003400980ab08f10f4e4f183d311a61c045fcc3ad0ae90e76486839c8a3311344b08519087115c629c853b094626bc23989c10ae100fe4ec832f091a00fc079456b8ad6276a5fac9d90132080c5344bf39222177a5f8c239088d2fbe4f383f911292fb63c0898b0a6d1d5608d84e70ea929ae05c80ab09f11316090811d0daa167426245d7807a00ec2eb441f8d5a29ac20f4beb80e601b456789da82e305c43ad49bf937e2d3a5f4c9d90132123407c4be78026003423b83fe96ff16a44f34b2595260ec239ac34f087110165a78b2516261cd21d7c30d16fd0cae1958405075d281e4f381630ab902be0578a070ded2f8e4c38b2697c3113422185369417282c2ed4bdf813a2b8c3a7456d868a15b254fc123153e2c525eec9e5025a0eac1b24a73952a29cc5324bdb812a168a5ecc6c90d7e07925c4c325016a0a8417f4679971219e45c34ac182722b025ebc78100c50e361c6864e8403283c100413193ba1174098492193c22584490448388c6262c2414bd5861a2baa490c9210b3d2f4e01d83e7061a1b4a5e8c1510a910f3e42283ce979f2fdc3748bca95d3136c5a94ac7985e136a2f1cac70bc50876112821d0c012a864f28aa100e913b603e84ec95cb0fbc1fa89f288430d2423184210a6d289e57489e6914f289c4534a038e5a243455a41dd83ba35ba09dc13b15c91eae3968a028f5321742b8424593ca09141d4821083471ea43d58b131a2d066e0cd81a301dd2f364f384010a9519a657186688ceb11843d68d170a6619d20c1c183168d2f2e5ff8b5090e70c3443946f18de2278a426c3fb150504ae42e812a861f1b5442642cf8ab60c3c1674bb986621ddc1434bb380da1bda5d5c963031a070c4f2456381921b4c2b14431886233fa42fc9870f0225623a8c9e310be1d42588cb1113bd2e864f0877d0ab52e6641c87270fa52dd66298c668b6f16442db44c58b7613125b7c5a310fd2cfe1bf8b4e961b08b442b4703869204d41c68702827b0fa44ed8b75027929c605389d694632dbc485467f847209aa0b8c1710ec915464f383f70a9512de19888a10a0a19fa10ac9e313ca236c093811f130e21742a8845f042a279c25b8842942b276c31986188de31adc53886f08fdf0d2409589af0f262852166cc2f059907763f78d70817302dc0ee80b9068a279a4f8c9e502aa164c4f8857487a70fec1e94803862e00ec40140bb894602ea218cc2f0dd210c20eec1dd13ce0f7c1e643b79462279a1d8c9db0d7e15f21c4c38907620edc4dc4ae58222044c55dcb0510721d6a10cc21504312a0e2df854a8433086430c4a7b8eda2bea52ec12b13c9285640789e4941b344c054cb4f015234823b6cb310ed908066f087c70401282e53d85d485771d6c15d876293371d2426f492382a6248a3ffc2a10ffd07060e080f6924308e422348eb868a1aca403c9e707be2e823bccac310ba258c5d9476d8db628544ee800315e20cba0d7c477060e06ba3b3c60d096a1802316c7810c5a27820aac8eb1619028e051803502a91b8e1ef89e68d17064c21c45c78f2602ea2b1c05b0dc621021acc1ef06b1042e196872715c904263778003114d022e0458109021627ca27ac20d0daa135a25bc3e907f60f4a214c4970e421df4484440f8fe22c5a1b1c4a302550d563f889630ced0c7e24c898286330d7424c42cf8dfa01cc063429593ae032c066803d0f0d0a3e25684b706c504f62dd89db0d7e0f7c1f489e31586161c48885dc812720e4049874b13ce1cb408a8111098624343ad8767052a0a3c4f1885d027a0fa444e836313ae0d54186826b0472030c4ed413d89861d2c41c872d121a024c2de813d061a275a147c4c30e9620e4396890d0126279c1ef85bd027a0c344eb4289917606142148b1913b506be05a8a5c828b103c3bc413d8eb61d9c1b182951771030e34589e28177261c0d78a83129902a65a78abb0eda347a049c53b0f2620e44f389d713b204f40a2874b0e5a261c054890d01260f7c1f489210512278c4ee885d167e16744928a650af1024e0a0874b10721cb43c989e70a7602a44868ab513ae0c344ec80ab14ba209c0a289870666024c41a80ba812727742e38093041a1b441478319063e276c27a862b12a6128424c40bb93b214ec4ef820313ae0504055874b0666243455a8767052a283414289df04d21bcc05d88d703ca030c06082668513276c4ef83df100e278c364899b12e10a161448284851f05140a0874b0e5a20e44c38793121a1d9c3ad80a90b8e16743688601059e))) (q (ReplayFast.packedGroup 6 0x244425e84c5091e0e5c2fe42f393c60edc40385bf1366299415682f3130611fc2818891015e0e4428c87d70cce0ed60398a38872f16fc537413d8232046c14880b5069e2434435872900021e644c389250e2a1ae44f0813d072e1bcc5418ad90b520fa453282ad0b06260c2bc413d93ba080c0c5834f092626cc3f683cd076e0f9c09e4291822a046408d8075121a21ac39488c30b3a22c44ee87090316080c2f887a31092097c4eb421793b2085c1da89d9042e248c14843b5822a046408d80750e5221ac4868275130e1c7409a89d7016a27741018b0915321f32148c0010e5221ac486829104ae09541da429184ae0954394886b13c6186c4f0829116450ed64c3871d076e164c4d984a7055a260a10bc21713ad0a4648689870e3a20e42b84275931213f210bc9d9042e212441c825f8136180a10bc9df01aa24343948217097a097c43585f30e39097e12f8943129624e42f783b484bf21ac3948290842f2764486886b0e52046408d875b0eba2c1412f86b9171e16ec4f083a30a061c743f3827500fa04d42ce8217041a159a148c90d0746140c38e845f0b260a423a1c9df0c661d0a491c9d90692279c1a7871d084e164c486872b12461e644c387491072129a491cb8f13ad16a62d489e692170d2442e83cb14aa279a067c9d7137202640674243864611dc12143d787ce0f5a34acb970d2a1eba475c6e90dc123a65b487c30d2b2c4c68940a381460c8a146c28d0d2922de1fd86f291331b2435f81e0911f0cec1fb8bc8911716242c389e308862bfa388c9e50e22055447442c385862d4445b8a1b0cd1221e42482f689a7277c05a820909a51dfe61789db077e1dfc36d8c470dc121ce31289c490db20e4253470988c61174384485f81aa22f2423c22310fa0cc440a8898907f27941fb82108fbf0c4c53947a99a161ba41bf848b166d1c9646687248dcf1b9c4884795813a1a4a0ddc1ff037601e40d947698cd21b823abc769114114a641c87950fbd0dce3ca87aa862b279c1f38b8a82f70fe40bd431186ee28f41b9430599ee2da43e1899d1a261ba45788cff15fa2902173c9ab06220c1417383150a521ea2028c05116b10da61b48b51116e286c5b545b38b662f3a227c757089d05de67b81768f9b180c59188490faa27822bdc755013a1d64349857a85130d2414441f383e6278214ec5b305391f0e6978ad68f8334bc57647af9a5e1eba0d1c95703451e9e4ab8d1888c311840d1478388c23462222cc6508891dfe6328b468823104461e4779882230fa005c4110015027604e8c3e8eab0274005474f8f8630ea161cae305851af6571874e86d30da4161431387d20fec37942cd86260b32128c15f04a11a7e34f89e6879f0f3c4f346b9960a2c8a2b6c56d13cd042e582810a8c8716ec36686bd0d71050643681408ad7190c2b547538f222e62105c20b13ad10a609c84288c5b1e4c316415582aa279238ec9d113c9031606289d68e2b04543aa46298c521e0a35bc11f158111464ec8b7312761142353c2af14662e3a34fc15b06921ff444989e48c6b217450c45c197fe1ba45a8444f8eb2113a0f6c1ed17a10e065ef8c710c6a30fc1c08b53185e136a2bdcb530701113e574838082ef05dc04e8ae30e9d05de0058c2f187a1d6422787a518e231bc26d80a715c61d3c5d68bcf17ca07b4317807313b6045c2bd81890c9a20fc4f389e302ee248c47545b386d21d3a2bdc74f175a2f3c2d98be4822f277462286db16e902f631281170b8215ec05e4697935e1afc312830f0a5627044d7863d1312282406a886b12991a5611a82688c6b002c61f875881a31234068424593ca0cec12244758e5a0e8a13dc47504f516666858d13137d13ee5258bfb06890f3e1f383ce81ab03544eb448f921a2992242c491035a27420a0c59913a104be035837081d3222c2eb40d5921a279c09783df0156279c12c830d01aa12142478695025e0d0c1a386f3108e05044f08443054208dc07442599092206430141418e5a261c05583a30fa623343f1807d03561f5c10686970d3e0a143ad8141065a128c4e387a713d9035605589e70e5a123c34a812f0686261c0b280d512022784186860305ea2124211842b07461f4c46687e300fa06ac19683470de6211c3eb820d0daa12440d68258890b02ac34a863501561a5435380ab0d2a04bc221812f061a18d427d89e1054220ec24246a789f6278234ac7930c5913ee42e848f0e5a261c05584fb0efe180c42487d303561f3231ac48f13ce04bc1a1872d130e02ac06a860312022bdc423884913c20e8c46687e30fae1a5c34f8aaa8c070c3417b45718b26129a260cb570735129e0b8890a891f261c4368643025e123c42f89e70236045c1a1890d0c6a16642c48403124a0eb444383df06ed123e436812f0e5a261c05589af0d4e1a7c4a18ae7121a166426089250c0612f4112857910920c3417b412f93c615c44a2848f0e5a261c2b889430f821f4c0d588cd07461de44d786950d3e1a9c4d589a51252278c42e84a7015624044f08715061a0bd43808aad121a1f343bf870b111e1adc38e88d5025e06043a9819916161762097c4bd0eba257c09747cd865a27640b2814117aa1d6a3e0c571135e02ac424830d05ed1de62b889af01561de442489fc8ef3279c1f48571135e250c34f86a70e5a261c05583a3119a) (q (ReplayFast.packedGroup 6 0x4c1568195093607443a488490152094c283826913b201a40f486a2828b26cc1db40a987be0ab400980a7001a126c0ca87e9061a1e0402e80a913161d2408a811902361c9c0858753028a252403e83b50ded02a608a8119023624ac085408d832a26ca03bc679083101764eb830d00ba01844f2834f076e277422e83df000200c4132803504621ffc4f089db12ca276404d8077000201844f289dd069e201c1fd83f507de01744ec87270136117418683df04ca00d411887ff13c21e04136841b087610fc5c78719146e25bc3a48765050207fc0dd86a30a7e1f9c27640778d2201ac03b81df06ce0dec0d886bf0b0e0ea44718a1480bb276c03089e5069e0edc10a8ad317ca000415689b315ce277c11b89e11ab610ac20d878117ee37e44ee845d0d7e18cc4ec8b7300ba311c573806113ca0d3c1db821515a61ba45f28001055a26cc28f8bf7046e27844ef8b7316d62bf462789d90c6631bc1c3879516a615ec36b8d5b1a8a08d411c8df913ba143c6ed8d0b022a046408d802b0052023449989370ef6042c1068d8519ee118456f85330f6602a40938341119607cc1df8b870a7e33fc03c8d130b6a1f0c5a78d671a9e35f46b18a7d1af214c452b87c50c8e378457a873d0e722d843d440a993c21b5c6a28be5070e15ec3ca8b5319ee118429987b31a162b7c62386e916d62bf462789dd13ca143c6ed83051ace35f453e85310f8a02a2046c06113ca0d3c1db802900562b9c40383fb0b7e08dc4f0821500020ab44d989d90e4e10ac3c0823504720fbc1fa89dd08ba0684106839b038204b42b381b100fa03640df808d0ea60c2a0e0c48d13ad06864ef86330d7e27844b28a950ef626bc0d0860904320ff202ec49900d601dc0d8805d12ca160435b861880bb07040d88c470dd2147c5b58afd189e277c319823713c2259463783870f2a2d4c2bd86d71a8a08d411c89e50a1e376c68589d716c20c3449d809b059a122c0d18b7d1a0216642998d131a9e1ecc3e18d691ac635f46bc846b0a621f1402e8039065e33dc02b80a9041a36144d7877a80bb017410b41c1875607042c38310842f275c4f0848d065e033400182c881532dac4f2850f1bb6342c617877f0dc233fc68980a91a9e358c6bc8a570c8e37846f88af50cd61cf41a68739086a14bc32482e11b9a372456189d716c2290c49d89b7166d07ce1a0848d13ad06864f081f3092e11fc2ad81a105ed085611b89e1046a08e403089e5069e0edc2df880707de0fd41fd89dd08ba276c10a89d7042e276c11b823913ae0c344f087810b7e01fc03b816108722b844ef86bf087e18cc4ec89af114a1bb404d89b910260bfc56783210116105a10bc9d90002074442488630e921e0408a811902361c9c08584df126e25244a084c70faa129c03e834117d212344ef86bf098108564eb8b8f13b101d60ad892c80c3018403a8ae713c5079e4f189e108860c1c3f5414590da221c25340ad8dd2122a03ac06110d6000403a89d9015a276403a8b22815b27843858145015a1baa0a2c9e110d61c2c056873113ad04f668086728263212412f89d8815b0d740ab8a9b15ee030c4ed407580c204c44ee813d00ea056c4ef80d5135e02b203ac13113ba046c08a84d100c221ac4ed896313f2155c03a413d830a18f459589d882630184098813d02b627dc4ef413d826224bc41c89930e521d24030886b027a00041fd8b03170218cc4ed413d82e2205422f834f125a1d144ed4131827a261c3948749023604542688061125226bc09889df15ee224c441815b042a0fec436413d8386276a098c9df02b6151c000835d122902b604f89da80eb046c08a84d100c2277c0ad89dd1312000405683fb07962c0c03a89d8815b045408d84d113121d2443587290a4e21b203ac9df015a0a22030c9d900c2085c4ef85bb01aa276c31989d30e861afc4948933128626bc10686d513ba11744eb8b2313c22434435872904be026c5c787cd109210ac2f885af11a6123c110849680c327644c3813d13ba080c0c5821708ba01d412b8255121a21ac3948145106a124446981e7027a085c4ee845d0406062c03a8257028a20d40008131015a095424888390e52243443588d30506046403041e793c20a444f188db10d9051609e89dd0316085c22e807504ae09541a7886b0e52000408c8b23016a2784383870b13c601844c182ad13660eda030c90d0eb6141c0b884a709720e8c46684c70682164c20687e100c2173c4698515058a051209ec07504ae095411c8217069e24344358729000226242ce88d3050604f44ed862b03ce21ac4c4859d121a1ca4469825704aa186c46d89e110da2c8a0f3c9e305e61b8c1d68291089a0dbc4f089590b120a2c4ed862b0b3a24344c488d301f626a44d188390a0e05c43ab85450bca1b2427981e713ae0cc42df8225154d0e4610681e485e7278c3718bf8827b21ac10b834f00ea26242ce841d000206544d9813d13c2276c0c58185121a1ca44698257022a0464591829113c61a244d489a30b3a21ac48687291312234c46a828304ae095426f8839097a205433d86d10a010a4611c86e3110a2a2209ec2390e521c2c4f186e307a501d610b890d10d61ca400081150232046c03a8291027a262446987990e2a1ae44f0828b085622d44eb428b869e0a2c4c480b5121a0bcc48688d9102a) (ReplayFast.packedGroup 6 0x7ce59b87f906fd05b6145816d01a501d64eb8075098e279c40481f30b0e1afc4ec8b8f06322b5454d825e8423161c35f89d913ce131c404830d01362e3c44382af151a0c6456a872d132a243454d85531566084435241f393ce2c2c5cf844680eb12f4185807505ca0a042c386bf061625d431884ef0ca101d64f3830b13ca0fe41a7831113ba132434d89d90e5e279c1a7877d04b601f403a88390faa23dc0f989368623279c0e8815b0c750c2e4f0830b16462762185c26f13c20c444f389e503a20c2a188cb2313b105be0b781670bb10c2e35f86330bf20942175c3f9069e0baa182c45508710bd606c836085e72654285837285d7052c1eb42e1892e1f6212ac33d04a90b6e4f3883103a10b264c38ac4852310146a7428b93ba2654428428992ca18cc3c08987123614dc4f183490d6500a6623802885071e542bd8b530ce90a0626188c084ff01145ed426f8c6626bc0e1426583fa1b6c5cd425f8bda272a0fecafd03f900c64f084430061095e4ec809b01f90956150844314c5005e00b8ad084a72d3c3e042458de211345e04235815629c43574225889215d206bc99d01ad07f66238c4f03fa111210cc2190ddd0886374877e8403188c0478998833b33fc10040e799ee283437486e080bf278c1a183df03cd00c64f08237033a0a1c018805f01cd00a657e802884372bf42b042198c3e077210bc9e5119a2d6a10ac6df107a1512108c16f02ce1752100c7a711d107fe4d080f483fb30bc37041f393ce258c3a2834683a3279c1a785fa83830d2458541bf902a1c0a0ddc85d177506ce2978df90c9106764f0823708860b6a0a9c9e1046e110c169414596e6276467b88e90cf210c207ec9d900f203f429f40f393c207f430340f1898626d2013c343069e14944f1400f82c6276c013811b001e277c35f805a81df2cdc5788b310b69035e3b68736804f058c0ae89db13be1afc4f183df001e046c1a180270b7e269c37983fb01ae26f4420826513c208e43be827f0e5a20e4558882310222cf428386ff0ee21dd42c083f1145a1a3434c80f681af0c344eb4075892e13b202dc85f13bd00fe34984db0c7630c2015c6e915fa1ba463789db0c76311c014cc4f0efd003e0b181b302c6277c007863313b5003e4eb816313be26bc0158029004e16fc4ec800f01fa01e4079853f05d60834533805a801f058c4ef89af0b7e27644f2811b08ba1e4c4eb89e30686009c1998145001a20e401f82eb0642276c5668a091446003c039856b13aa2782007c9e302360d0c4eb89e508ba05144ec802b004e00440078879019a169c197810100e900fe4f1811b0686279422e816313be05742df81451072276400681590f2600ac014833301e603fc08181010b4e01d401f800501ae276408d89e513c60f1c1f782350f41035e10883a10e5e035c09a81bb126e054c106816d01de06743ff89e101e216242e283c113b503c64f1834301e20f641d2837483771f4c466816d114506ce4ee863b13b5068622c845313e5054e4ef89af0d5a287c1fe85cb043501d60b189df135e16fc4ec89e3023600344f2815908ba0d0c1998341025a2f741d0872f07f60f1c1f787bf06ee276c2c48acd00ea14e441284a70eb624dc5da414593b2291c0d08325007d046e2df833302c605140dd89df135e05740a98a4913ae046c6ed89e51ab61abc4108c6f17ca0e1c5e7809d0d262d4c2bd8bf716e61ba45b089d9127625cc0d180a91a021e9c34a8539004e33dc33984050f82359c3de81b31b8e37244ea812913c106ce6fc89d70a7226bc71081b313c6103c4ed41b38a1e27544f08d450dae353c6b18d7d1af206ca0ddc16313be18cc4ed41b388d6115c10041a193ca0fdc122414582c6277c35f89da82630d2419d8a5c8237277c4d783630a721aba08cc72902e1021604289dc8027279c009800f029a15b208ac20d0daa06ca04bc0d5173900fe4ec8097007d02e667f87828153275c4ec893b16c22dcc63786e917ca276c245863b188d023605c80ab0abd01d64ef89af133d01a61f0815312d101765698968805b16ec5a0400d80c227941a7800107be0174006823713c21e0401680750fd21c9c4c583b714f227644d9808d055a29cc4c188ab0fa602bc51d865d00e62602016c9df00ba1b5402e800d13ae08dc4f08ae713be16ec31e878107be24743f48a73005a0c343c08933135e22ac5c28886805b2d5417482590fe9003603089e5001a01a403089e5069e0004016808d076d00b600689e105420c1c03089e500ba0d3c1ef807515960bfc42483ff0e92046c08a84d114f21fa422182db00be1ffc231872709be242428384a7119a131c1b686a3068228ec197826f041a00b2034c9df13c2110c150830705a601cc1ef834f0c9a079a016c02d146900361ef806113ca0d3c00683fb0de5003603485bb13ae1e0402e811902360034582813115ce2d0453987f4801b275c5c289d7061a0f7c006803504c90036000805d13ae01a403089e50b7602a40a2800d0026126c31d89da828b0c343c083df069e0c8c0a2863b13b5051617a860308362124393898b0e8205c44558367168201ac49640a980c2279403485bb13ae01741ef834f00ea2d04539814501521c1c0f48330828b01844f2834f000226cc1db406980c227941a7800113be05141ef89df13ae029c02e8001001a))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc04d809f0c06356c4248d851bb637e43c08e2119ee00dc685897502ea371c5f283870dae21f413c848112ee34842a98282815f05d443e82230661027e3c0863312ea03f44d7855480eb012414489e507f21e043198b8f01fa02ba037c045061a012401b85870d7e25d404d812b00ea1cb40378ad5063212644868a9b066e027c3188abb110e1d6c57b8751027d027e02480370e5a011418c890d00ea026c1868191110e1d7456a8a9b0b0e1afc4ba8af7079a1d440ab406f809204ac3968045061a161c35f8975002a083c17c8b8f0efa0b9404f835b0b460d7c118833500f62de42e1807300de29142e880e515262824582828f0d1e21540e581b708c61f9c0df409f8c6604ac0248037171e0d1c57b82e50e5a01d435f8975033204ac0248975006e2e3c57b8587068e0fa4172830d05f21cb403a86bf02be05d410a88611412027c41182790ec50666487815706d904fe549813f157d06460228049006e0c644868ad50e5a01d435f897505ca0db457b83cd02af0ec4188412b93ca2a344f2834f07f22ea42dd865b0d7e18cc5c781d10bd60942024c6330092279409589e100922794591826e82570a2c095879d171d01265f789e1009201fc0ab82a302bb0fe40228b330795055e4f08633009201fc1fc80af971e1fbc1e5407f82ba055c23b8b8f0f2603f2024c1d113c218cc35f834f07f2026c0af8901175209442f5865a802b01fc01b89dd002a01fc057804913b102be4c58bd6809301fc4ee80af0322052c03a872d132a0c3417581c100760f9c024826704761df441c836d0eee085a0c8c0af13ba153c2c386bf00ea1cb44ca801500fe18940c885870d7e25d4312885d07f20d3c2dd8ba906c1064602483770efa06441728833107221644e785c3013e289c24040af93ca0bac2c386bf13ca0fe41a7809b00fe25d44ee830d0b762ea432d8175057602bc4ee86bf0b0e10a449340af971e221c3c28abd122101fe4ec819913ba153c2c386bf01362784184801500fe0a8417c80750e5a26543128045171e0b5442c80af1606208450484bf00021c3403e832317462ecc2268195082a18645d3865d083d02be4ee8625002a027c0cc807f00ea27841508b8f15ee026c49a80450b0e0c2417c872d132a21642a58a2706920d6c2d1806d048a02bc4f0806d066a011404d801513ba01fc18482a50d3a064c17a8294815f0cd4174885b03261e4405742d590360cbc58242a5802a277403f854f0b0e1afc4f0830905420be4396862513fe1a9c0858397110218620ccc9d913c20c2400a89dd0136066417e8901054a263a0ccc9dd13ca066436a89dc83332d8c35f862504a2155a00ac9d913ba00541d940498e5a189448d8075013626541868045171e221c3c282ad05560c6456a890d15de1d742ca8a9b11560c540cc81810b0e282a00ac01500920b544ee862512362a345c742d5802a278404d804905aa0a2c3ce88a885ab005459189e0809301244ec42d38692152a15dc1370b19012604d89e507f200544ee8625008a2e3c3018849151a262c4b188950f3a25441a4890b17522e9c0ab865b08f2278455e81e91221005641189a7103e26b44ee8b63102e0b6c00a804911de24f44ec401593b2161c35f872d132a0c345b18625008a273c3d5807d0a160e6c18c85a3010212a415d82b50d0203dc38b861913c201cc226801505a60b540ca870d06790e6e4ca872d139e1afc312808109520aec3ad82b5121e0944365839a85b727745b188270c4a279416d86d513b90cf6365833c873718942c386bf0d0227d44b68618872f197432f87d2865f142c3e94245848a1b7a13fc04504fe16b419743778a9e1852188c5c304f101de6858b7313b20c4403b4375977e1d121b9c23714410db63ae8a8f0ec10d9e0ba8a2486c305d4423431b87ba112c18d835881130f7c04442d785ae285219ec5c3083d0cce4758afa865f025418b8b0d06450c4659b802306172bc44ce428385860a0a12ec76d133a119208fc6bf023e04e412e425f80760fb41178b3483772cb45a741a39a02344c4df417b81ce2cda011cc5b0d6e3162010c023004216d2073c11d023e290a00dc1370272290a00cc019003616d2040c0810f321e6c0dd408181ce0d2404089e702961afc2c38a2b1752097a073c9d700ea020407e89d90136279c1458d5b1b0a052c0ad8c6f02ba055c6fc8e21164e262c073847707fd039e5b086bd17ca0b0c04e8b7313ae276449d874f0d822d4c3aa875908b60dac6238c4f0442068c4f08d45006e1b5c2998d0b0f66096c6b38d7d14fa14c42368a571af2358c6a78c4717ca0dac67b8cff185e039a07ec9e712c618cc4d7809f129e195c4338a08810302043cc879b0375020603a828b13ca020435f858713ce0fe4513825e810301d414589d713b2026c2638081041e03f44f389e502662f4c0bd428b90ba2f8a12dccf7033908463f88bec837717dc261857e8103275c4ec89dd00ea258c5b1821113ba2d8c04d808113ce131c0dd421193ca217447e879d171d06ee404867d08f102064b189e112162fb203fc989037501d64eb89d90102026c03f89e700ea063c39840818d7e01fc03a818b030a16ec2fc841e80ff275c03a89d913ba096c04d89e70e622c8c03f80810cfa2784585821113c90a064f3819516dd096e4ee83b300ea27740e881db0c75) (q (ReplayFast.packedGroup 6 0x106e0f1832c8757351c1d58a7c8383311c20d81c089931ba4077429188be06743748028827b04f414844558dae1152262c4c5024e0b6a0d1cd0b034513166a289e114b22c8416dcd0b05b50dd64f186f315062ea41ba44c18042006c53d44bf98e21ce412288e5049611ac21a81b31bda08ec47986f514862cc423344a991ca092c2358435094306cc6f6823b00922bca249c13d0522358a0e0ccf70809039667b844e81af351c508409d9ab611a2042c6bd010a02740e080e50f4a2d4c230845f01ae0672240ccf70e6505ee35e817b05a90d366f9834c849737cc12541b79be206da23fcdf1049511b66e78dde837f37e40df446b9bf215ba0e8cb9703a111a63d781d088bf14cc0e844598f5e1eca22ac7af0f69039607286c088a32bf43604405880a1f02227c4051aa1112e5a78d50871b22e44eb42438c4a0e320afc15f13c908ce1198242879b0f344f24205840a276a17ac2f513cd005e22889d916e624ec07240118022005a222cb53089e09fa221c51111f2196a21dc7730d0110e64ad897d12b110c637486e100910ea61d48a7c863f279c1ef81410fd20c7a100c20113c510a66ad82508377353c36681ba8843279c1f388450281107e4f3833b0d65106e374848a821724fc31c863714be1c2c08541cf80f6073a077cd0b091603bc175441994be15da05bc0b717cd10563158b18854b259431582a4881b227c3ad43ed8df21bf21f0c7490e810f7653985b706610e964c5862b07490f663ce879307fd0f5e305860f0dcd01266f48deb11e60122042c08505a90f4e19d83b6859f26bc16743cd812613521e3cd5b02610f1657883be8783258c3f884a4876b217453f43a5874a25321d5c6d7117d0ea645388be816b02d429a43a5953a254a0afc4a302bd0e8e5b4819d0042006c30b80288743258c31a437d9bd223741be8056873f039c377439b93ba141434282a8872f10f42298734871b26542ce86d5096d0e2e2b989e286f30da453e4305887a0c121bbc2e31b8d0da65ae820e82632e0c0988b7a860f11dc18382fe86030c84180436193ce10040ad854c86bf26bc192853482bf057c19642b5856a27d21adc0b5064a14d2180c30105fd0d662f9871086a70ab41558b7e82bf1cac0af4285906a0a12194cbf70651087610e8330868f0084361405d87ce017219ec7e9066729cc45540239a162d4c56f825b16d20efc011899c863f29cc0b18161063e22aa197ca73066108464b0821086532f9437487688633130c51f41a38346353a188c90d0b3a139217ec5b115ca1bca17ac16106a508666e7821885d733dc20c42e9842e1f242b98dda85c7143c52d41318262229a16dca590f9e29445a6873885ab1af45e742cf8f3e195a102c685040a194a152c98b05490b0e4c58ac485771de434942a58f02254a14ec38b07190a5603989468513066421a42818eda0cca0cacd6f1ae20b8c3f986e90329078e4c5832e832b1db41e2417f887e0d620bdc17f058505762e0879482871a0415440a38eae22b2018c031002a27644ef82090132279c250815b117610040ca854b06b6028a09dc7e30a3500c609d801513be276404c82090062279c250815b1176078c2748185032a1b244ee8143132a1cb439880450efa0bcc2d1890f10da2c141cf859b02ba1daa0a1c683167504ee00a89df13ce056c2ab89e48063279c00a89df0062276404c88bb008a0a02018c01513be279c4ec80990412128409d89e3068627842218045062e1c4c1538030827705ec4f3801513be276404c89e1041222ec0ca890102b613a44ee81e305e6265441c872d008a05740c985a3153600044878ab30b362c14196813b0eb6050c559413b82761e1a0bdc01513be279c0ad855713c904c60bd873881ff03fc4f440a192fa2f5a00ac9e7002a278c050863302621aca13ac3df06f105fe0bf8bca810b0da40bf8084814309d44f380a1002a278c31989870f02259412786b28143279c00a89e313c202841518288814300544f389e313c222a4050828989f61aca141c199086908566e6821484ff33dc2304275802a278c4f289e706761aca128c5171af60ca2122cd7908d108ee39f8dee8447191c3e342198c8e378a10bca0f0f8d08565078de2841f35a46bf41d19ace1eea0e5cd671afd07063aa87588017002c3ac41bf9c421f420dbce210e9906667108746804f0d24013411d823a0aea0c8ca9713bd01a603489e682630d0c098416d965e277a0afc27513c9047e08f89da82af0a7c402414b883e277a0a0c96913cd04fe44789e6826721cc4ef412b8282279207ec12108510396161874e80cf0a8c03340d78dd225ca044c33b07f2022204fc9dd132a05b200ac01513cd021614e8b5081031094167407f8a661ed203ac03d0d6101be59f8d4e80930eec47a896701ad00de377861d043100ce3c989af0fb900564ec804900de0054319891b17de279200ac04900de2fc4019814b12ea026c00a8447061a00ec1f38bef006e099c4f280810e5a09fc0e0823b00ea1d74391875b0eee2c2c1a18b9f0b0a1df440686fe80eb20e4443406f809225d400a804500de0a243c089e5026601d403f8349016210845f68055010901fe024806f051227941fc86330b0e1afc4ba8a83175201fc39080ae80ff01bc3198049051227941fc83cb00fe35145d48a830d7e161c4498c6f068e) (ReplayFast.packedGroup 6 0x55c0788a5e871b2a2c246436f84fe096c10a88bf14fa0dba091c1230d7e161c2a0427b8d7e161c58b88770bad094e1c4825284c330bc13d4167832600442d189b3153613dc44c86fb09c62894106816709c9094e4f288e7107e04b4130409d95be23fc04e41cb95e22cc42378b00813b356c12980d7013a072a111c8dd0c2201c430685db03e20e3200cc1b70756006210ec8ff16fa027400c8de91bd623cc1dd83bd11ea04243b682228343078444c839714c2138c51b8073007a0312061c6c913c6161c2a080c313c6258c4ae87b914be251a095c9e306760044539831b07ba0cc41d688c50aea112451b80ca823329cc5de821d07b9040e3968839177a19045dc836c8203279439684d5130e04ac41c87930c72297c1e68aa1160a04642c984de81bb0044488834f054e161c18b8073090e176c1f483131752082c0658ac914e60fbc0818a3702020cc40d0843d06821a2c3c580dc8927262c41c87930e4209cc0f18b0489230d242c389110bb60c4c43783dc890f01cc1c6441391f2183c2ed43a793ce0d3c0a08a9b0a1209e42ee8aa30eb90b160d183691ac629f410984fd14b235bc6b887f919ee0b6a112c9e3074e089457242b5858a0ad2102c505040a1f62051c0a3114109ce3908272830306042ef436f86de27921f5c52b09a22e721c2c33b070a09d45ce42778926061a104c27706d904ee0908139027622442f889370995081e103897704110a4e4f089650dea237427987e7138600e414985a10cfd024e4f083eb0cdd0186295806101260cb210cc21908da1f24125846b086a13b40d9436f9bb60f4210fc9e50f1220d4101872d0126261c095890d12ca1fb4030818b0b7e297c1968bd9066a13bc2be8aa51366087c4f18589045e23841ef836f0826124424784970e2213fc2944047808e16921f5cb4309e61f9c01c83ec863b2c94196416f82de12520bfc31d07d605fa217c3b313b9107e41c8b0e8443311c5fb8be500622dac110421b985e10bc10d4419985e0ca220ac01117ca0e1c5e786e917ee19a40144401988e10020b9c173069510164ec8b7312761c12200cc2f112d0fe63e484a8861f1afc319879313160c3c29c8688874b0b545fb866d07490f464f18dc90a1e06221d2c6e916890e464ee888d118a0e42071c4f501c5088e0a488bf14fa13f43748a590dc2088a1b0c9dd0b22038454343518c1a1d9c25a85fe868b1064196429797d61c7a10bc253098210120cbc62b12ca240a0adc6d10a25038e0cb81e081c31a0c46289cc81132844260813c808b167417980e70e3900c62d98bf717ca1ba45b58b448023279c04489dd002a056c053803101c200444f0821712362794071804513b1085e01889e7002a056c053869f01c200444f089e3083e0b244f24209917e072e53e8189829206da044c0310c5600444f089e702b6022448582c2830f072c10b4089806218ac00889e113ce056c4f183df0112279424382c882e30bcc073c0930945038e4f383f907960d444bf40bb8f260e92008c01113b102663c982f3012602ea043c78901c5004604c89e702b6005404384d30022061c02288ce8023021c4ee89e70062262c04c8011008a0f645f38bc50d3e10544f140878992279c0ad8031130e1e4c07384d5121a20e43968993010e132401881710f26261c10489e702b6005454284f7031201141a2869f15b9021e2e380bb0692217431c89e3173a207418483df046e09d4136808707a20e1414b434593ce0d1452740e782e200c43c984c9130e039c2e3834910fd06ae0d580ba81cf279c0188a8501ce0d841a48adc82e31e4c26489870a5627742ce8401121a20e439682f3160a2aec0b888b30bf219ea200c4c9006227741d089e313ce10040ad854c875312bc4b5437993161052073c9e702b62f3200ccadf04b623fc22f83790292006407383a9036d13264f389e507f202640ad8015008a13241e583510db113264f3803113ca056c4ee84c913c60cec35944c993161e4c4858414852f27c455882970e2217dc1b642179706085a1bcc09d029228441bc81b68967236c2db43b59a16088447f801a86171ba444b8d0b0dc2099456f825b16d20c2c322439d88c21ba40fe438b82ae26ca144c6a100c5042e049878112ca2f0c08583b485030d0c1db422395f6124a10bc457036f2c1c10b81b6842b342c5be845881df1e3c3c6839c80430854077401b83462844010801b050106de23f81b7051103be27e82231bb2143c1c540e599ee1322056cc4713ba02b407780e4878b091427e4377878a0d5a14dc6e509650a0e5a484fc830730bc62388971a1627744ed818311fe0a0a14ccab70f9206fc1bb835680472d4c011428394220a6414d801b07320a0a1a3c47f03310a0e0d18a11068e2bea111c223050514066a281a31ac6083c53e8213098a13f655b87c9037e10d41bbc19908fe092c1bb88e480df342c56f88ff04b611a40a487c5037e10d40cc847f160e01bc53e43c5878a0662262cd450346358c2624283837e11fc14144ed9bda0ddc11d43c5960e11fa011c25b078a008a1bbc3771b91002e3bc800a82f705ec3bc406f917e072c6b78d7114a2358c400806e890312046b144e984361dfa225cd5b0895035e45f83690dae035a225c44b06d2358c5e344c59a8a131226fc8cd175d135641c8a0288b3342c22c8cf711fd))) (q (ReplayFast.packedGroup 6 0x14c46858ddb09fa105452c88ff1ac602244ee80a703da004462384188037006c4ec8325014e279c4ee81df008e0c1c4f086d712ca0ebc6ad8d4509320c346178793003e31c40088bf703da2f941c386e917960aec5a984010af6311c67b8461131a01b409f83df1bb20a340e583bf033a2dcc5fa8b6b01261b8457d813d1ac6061c0858dc880db27644f3801b008e277405381df075e0c9418389e10932007c08589e2803700444f389dd003e029c0f6830d00da01c46ec8c2f18e22dcc1108bf717ca2dac41c83870dd22f2c2bd82bb16a609fc6238d5b0036243408089d90e5a13544c3879312ca087c1f584a51046039c43684ef0a42194a00dcd4704b6117c6858cf711fe279c4f183df1b921cb448689e11a8e017c143897b00362ac41e181f280e31cb448689870f26217458e810110da208c0e1406d93ce27743c989d9106a080c3968839121a261c03689e713ba080c4b1885d0b0e287414e81ad17b21bcc5418ba902ea0f7c4c9884280db278c19d83df076e1bcc0b181ad072a06140c588d7067e0e1417788230819007e03686d718e200445fb89dd13ce029c0f68be5070e1ba45e582bb16a615ec67b84610f12007c4ec832513ca0fdc17a8047060e0b7c4f184151a8a067403f83af1ab612646e3893b1bb6311c5b98bf516c2122c1498276804b11dc17d401f98e200445fb89dd13ce029c0f68be5070e1ba45e582bb16a6342c67b8adf13b230bc0ef89e502b20c342bd827f00da376c62386d716e62dac11086e111fe085c22a81f713ba2764101806d12ca029c1f0801f0b7e0b1c44e854909de251a00fccf71a16004463889dd13ce029c0f68b73044223fc5fb8be5070e1ba45e582bb16a62b7c62389d9185e2dac370821700da1b5c49d8b61015a2ae42bd827f08aa080c0ef89e502b20c346ed825702c6007c24c8d5b03160d3c22e867105fe298c6b1810903de0c840458b8311920e6424481b10a620c1403c812d1a8a16d410c401f99ee342c0088c7113ba279c05381ed16e6088447f8bf717ca0e1c3748bcb05762d4c56f8c4713b230bc5b586e1042e01b436b893b16c202b455c80e50b0e15ec13f84551072077c4f28159061a1e246ed81631ab6358c5c1853109fa091439c8d4500ce11dc18089b30162055c11581090e5e007c6858de91bd623cc47a83bd04b9007e0f98dc7063626f40788399007a11942098a4d003e161c466896b12fa2614257401f86fe01c4012801e83ef278c6e4850f067604241db81631ab607dc4f38d0b002231c44ee80a703da088447f89d9185e1ba45fb8be512762d8405641f79ac6061c0c5849903ee245c17f83210f7d095e2c3883912ca279c2a481c902821b2431083df07d22a944b581750bc602bc1a487f10e42142455a425180ce0e2a10cc25108ce08620d7c5bd0b7220ba084c9e707b60fbc379406d93ce01b44f283f705ea27844ec8047035d03b636386b481d7351c5088d631bb627942258739075501b64ee89e713b230bc4f08067014e077c6ad820313ca056408482550676143c18d82fd1352208c40b881f18e207b45f2838700222fdc3748bcb0af60aec5a9827f0612351c6ed8401188e0f7c07883b700da1bcc0b189b3098e0fbc23b830702fa095c5b9872f16d6088428386e104b6117c4f383df185e356c14380ed0ee21a8c3ba8dc9119a161c4be83a880db279c19d89e10636029c1ef8237076e1fa4379816302c21d6c1f783f508ee0c1c39781571366235c0368ba303ee0b6422480eb13e504264f089e513ba279c053810903160a841a78a6303ee0e5c22089d902b20c044f98ae507b61bca084c9dd13ce30bc0538d5b03da31c45f2838700222fdc3748bcb0af60aec5a9827f1a8e100408489e7014e07b45f2801117ee19a2084c77f04b6117c67b8dc713c6342c6a389e11bb6279462383b506d2358c22b81f31bd237ac4798431077a2f1c39c8109078907ce6b1836903e606540c341f39ac6115c6858187036e35bc6b88a5103e62f1a17ec9e713c227944ee80a70652062c150834f03ee245c1cb844113b2056418082fc865327641948d4718e227744f380a703da2f941c3801117ee1ba45e5857b05762d4c13f8d5b080233dc011845f185e24ec4f18dc71bb627946238b7316d60ed41b48d6308ae2d840728739178e0eaa1d6c84d133622721d5c4fd036e09146f48deb11e60ef4084432993ce27841848d471bb6279400889dd014e07b45fb8be5070e1ba45e5840118e20f7c18d850f067609540a086f302c605841f783f508ee0c1c6ad89d900ce0c043ed839902ae0efc39783ab13ba27844f289e707be05043c98255014e07b4078833b0de6058c4ec80670fb6055c1c1827512a626144be894f1a8e31c45f2838700222fdc3748bcb0af60aec5a9827f1ab6100418d83ef07ea058423b830107320efc12d845f185e29e46ed8c4710ee0ca457d81a306d2358c2c389e707be342c4f083091a8e33dc4de897b026200f42eb853109fa104c36386c50fee09145968b38875737241c386e9179615ec15d8b5304fe096c22f8849185e279c3f48c4719ee25ec1438ab1114e061c6b183b516d62dca076cd0b188e27744f38cf712f60a1c1da80ed06d2358c1cc845715f604c40db40f1814e279c1ef814102c60584183884906761fa431b8639160a276403387db0002) (q (ReplayFast.packedGroup 6 0x27844f18587003218cc00289e712ca1afc2dd834f014e019c00289e713c6161c4ee82030f020064319845d0316259435f85bb069e0f8441c80650a122a6c057862715860ec409d8b7680cf2c2430182ad055621244d98ac30c322a6c1d38175098615042f1406587c2161c4ee820308ba062c05381d700ca18cc08981110a76130c3a58853080e2412032c83907c2161c3c086bf0b762b0c326831d080e04ec5f9403393ce01e40b181610935001e4ee89e713ca001400c86bf04aa278c4b186330b0e18640c5845d05421cd4220864d072e0c242dd834f014e2764101815902120c0446489b913e6121c0de80070bbd00160198005003218cc4ec8065153e2f52032c9dd13b2080c0028325006600644f380a713c20d7c29a82fb00ce171c3c9829f13660a14169403393ca1f2c00289e505be278c4ec80050066006403f8bd4806700144f2801913c227644f383f705ea18cc1ad80250fde046c2a84005806627844b280190c6600443c08005130e1cb454f8b9d05121aa402bc90d014e180c42483f1152a1c92002cd5b13ca00644f380a7061a1f2c2dd86bf13b22dcc0458cf71a1600445fb89e50f962f941c386e917960aec5b98b6b03fa2b7c0198d451ab6278436b801902ee0e744c686bf0b76279c6ed8c470b0e01fc6c2808f061a279c0538019006627844f287cb00fe0bdc35f85bb03b6075c02b8dc707be1fa40028341165200f42b140059092161c4ec86bf002216ec18689e10f0225944ee80a700ca1a8454a8497011213cc20b88910662036c06c8463000a2a2c5f440658b0e1afc4f0878112ca09ec02c88c707da21dc03240578022006401989e113ca1f2c4ec807f1b0a2fdc5f283870dd22f2c15d8b7316d607f467b8177073a24ec6ad8ddb1a8a015c479806f16c20b3202bc011003200cc4f089e50f9627744ec820300fe36146a28d5b0dae33dc5fb8be5070e1ba45e58d0b057605dc5b98b6b073a26340ed858703fa2b7c35f85bb1bb618cc02b814900321afc2dd89e10dae1e046a286a100b2024c4f085870d7e259431984f30ca1024e5218b69117e081c53e8003093e06da02bc0570b0e25aa02bc1491bb627944f38a4316d222fc1038a7d0006183454a8175036e015c1fe408f82822b0c1f483df16c20f240ba8dc7028a081a045c9e306760f7c1db81d701160d04594803d0ac5022e4f28cf700222fdc3e58be5070e1ba45e582bb16d600cc6a289e10dae05dc1ce898d1bb6311c4ee808f0032278c4f389e506760edc0eb801107be143c6e48cf71a162fdc3e58be5070e1ba45e582bb16d607f456f80331a8a278436b8177073a263449d86bf061a376c4b286330116290c5b481871ac6284447f8b610599023e6c283d114fa22fc617830a8117278c4f083390fce13cc2e98239003a2eda044c6fd01d20fb203fc5bb0f0218cc4d78b15024602844c2853b1052190c416882b0886127202bc13506fa0c4a019c01913ba279c02b803280e3139c25340578e5a261c4868309014e0f6413e84750a060a2c466807d13c6200c4ea8287007a00d455885bb0d7e2ca424b83310aca1c8c26380f913b2030405f871b08ee0b62019c0331bb62794685801913ce029c67b83d90f9605041ef805713b236144f3814107d21f2c00c86bf002216ec1ef89e30b0e05d45fb8be5070e1ba45e582bb1b8e0f241ed83e502ee18cc62389dd014e0c0c0ac8c2f12d601c41cc88970dc2290c4bb81fd073a191404e405787d21afc2dd89e30b0e05d432d8963079218cc4d787ef059e202c2848867141225ac13c884f0662179c390836c80672794053801903b6279c0ec8bd902c6058423b81d7061218cc4ee83ff060e1fbc4ec830100ce09444d98233011e015c4ec83090c662774053883b0066032c06c838c80af278c18d83df0de608041c78393044a01cc02b81b5037216aa03cc28113cd010630684bd115e0db45ec8180803722fc1cf80d68033006400d8bd513b1007e02089e68033004400c89dd13ce029c0f68c7117ca0e1c5fb86e9179615ec15d8b5304fe007c617801b1b0a100467b8d5b00f200644f3801b014e2c243ce801f0ffa02dc286807f130e258c4a881c913b101fe02089e280f327846a286d70046263445f8a7d0a6201e458889d880f31b5c4f387fd188e0b240e48b7116d60ed46b18a59004213f46e383d31bb1010627d83b68033376c4f28c7113ba279c05381ed17ca0e1c0088bf70dd22f2c2bd82bb16a609fc685801f0a9230bc364801b1b0a10046238cf715be05046ad83df07d2278c6e3858709c601c43bf86e111fe085c234814900f2371c6c28cf711fe2b7c0538d5b185e1ba4370821708d2052401e89e316120c346ed89e50a1a08746a382bd0582030c00c826b095a29dc020861080f327846a286d7076a22fc6b18a7d14b22c1c1fc407197ca00445fb8668803f006c00f8bd513b101b60b08163014e233a00fcc7113ba279c05381ed17ca0e1c0088bf70dd22f2c2bd82bb16a609fc0b08163003636142008c4719ee2c24301849b08f2356c3ce884913c2351436b8023131a22fc53e8531003e140c03e88af185e2dcc5b583b51ac6296401084fd1b8e37246ec83df12360cec0c281ad0de5007e63889dd13ce029c0f68be5070e00445fb86e9179615ec15d8b5304fe35144f086d7131a100401188bf14fa) (ReplayFast.packedGroup 6 0x142ce89e70ffa2c2438e879d02820de43fd407f800e01fc00283a113c624342ce89e7099e0eda03fc005131218ac03289e112ca05c42524075832e2782032c011000a167448685bf02b6279c0b08163053614ac1848477131218ac17980990e5a0be43c98171160a268c46989090eca12c415a401997ee2f945b58c71070e1ba45e58c2f09d1001e4f389e5000e0cec00c85bf076d006603280191a8a2784003801117ee2f943748067070e2f2c0058c7116a6116c008800503d21e044ec893b1b0a1b5c31582c31ab62fdc5f283870dd22f2c3bc89e7014e180c1ef88490fd22af41ee887516e60dac5b0845112e62d4c1b74067870e2f2c3bc8c2f09b501964f389e5000e0cec03285bf076d019600380650fd20f7c4f340659ab600644f086d71a8a00445fb8be5070e1ba45e5800513b20e0463887790c560b0c5b0866908a22d4c13f898d127603f40f489e5000e143c6ed83dd10ea37245b9897304b6061c6b18261034500664f2800713ce0cec1db801913ca001c4f380a702c6058423b88cf13b20c0418d833b07be08dc3f486f3044a07ac0fd81e500ca09d45c8838302fa1f6a032c011000a16fc53989d90f26279c184816302c211dc17c898b0c56029c4a98991134626a413980a300830c2400289e7014e08143298073025500664f389e5000e0cec1db804113b1001e4f189630b0e371c6ed8c71000a18ac0088bf717ca0e1c3748bcb0ef21b6c4f380a71ab6262c4ec893b070201d415282c30dae0d244328019158e14245a9827f00ca0014315807505860d244f380191536004428489e310ca07a43c089d9000e262c4b180a7061209f40338abd06c20cc403f8a73016a22a42de82c10186037c26b40659a8a263403285490d9218142a086630cc2130c2724065988a0d84032889d0c52209c5b08d850cd205245a283bf04b622fc53e84fd14b2358c0d18b9316e5006603a8ddb13b231c400885bf0dae00140f48d5b1b8e278c5fb8be5070e1ba45e587791a161b6c617821b0082136c2228b9b077e351412d8215117e115c044800503d218ac16189e312c600442cb89e70926015c18680188113361453e818909fa23cc52c8a43090101d64f3801117ee2f941c386e9179627641c08007000a262c6ad89e312c631c431587790db6029c4f08d4704fa01d402089e080eb2b1c5a9827f00ce31141b0807506922194284807f1b0a2dcc5b58031077e30bc12d8dc713c6376c4f28d0b19ee0872040c3310e4209c4498407f8c56262c1cd85970176124c4d189a910460cc425e8a730ebe22743b787730a16050a03ac951094a01b63ce88a880cf279c4f2814107d2029c13e8309000a262c4f189630b0e00442cb862b02b206940cf85490d9207bc530860509c601cc33186650cc200f4062838900ce0d24284836509ca1cbc261851c80cf278c4b183d912a101064f38163014e05844678793002200142cb84931316258c31584a50b7e0c241028041003301d42484007800a262c6ad89e312c6161c6ed8c710c5600445fb8be5070e1ba45e58d0b014e27641c08067058607a436b8007000a18ac161834903d2278c3c089d91316258c2c380a704fa006455e83910082078444c8a9b154a06bc5d840079a8a001c3c080051316258c2c3862b014e080c0b6897117b215042df88c50c0a2a4433282e0800f0e4452187ad131a001c032406780222fdc5f283870dd22f2c4f189d9070224ec002898b1ab6258c6e38c710c561de468586db014e27846a38b7316d611445a9827f003231141c8839b0062290c1df825b16fa074461786e115f62d845a582eb01ae115c075406580222fdc5f283870dd22f2c3bc811716a631146a280050c560b0c1a486d703d2278c3c08d5b12c6371c36d89e7014e2dcc01883bf04b622fc02b8d85040e29f409080030c1a29cc0c484911226241c1898deb093e00f40f888710d8e1b140404057854a262c315841f1046209c14786290781010618480051316258c00885970c56279c05385bf02c605844678477094a02ec24989910692209c198891109220a3c539803d07820c4c21981f109e100664b18587002200142cb862b13ce029c101816d12e22f6443e85bf00da181424986630cc2228a003c5bf0b7a22642a04005800e00144f389dd10d22762003c9e7008200640038005061a261c02b8b8913b1015e4f080570ffa03ec5af89d880af058c0b0849900fd0106003890d00ca001400c86330d7e27744f380a7061a015c1868011121a035431985bb0316029c445850d135e213c39689930082261c13789e306860f7c11b8af906b2040a02bc9e10f02015c1a183b707be00cc0b1816109320bfc4248993097211d44c3872d04de01840d387e3066a26cc1178b1b04da05545b640578f0225940088007003218cc2dd89e3130e1cb413789c90d42015a032c00513ce0d3c03283f706a601fa032c08913c2019c03289d880cf022403389d88113277400289e7069e006435f85bb000e09544f18ac312c621742c3836707d20dd40a0839504a22762003c9e50f9600144f289e7069e001c1fb835300ff0ebc4ec400793ca001c4f089d900ce01964f389dd02b2006431980050316259435f834f014e0c3403c83df02122b640bf803302c605840eb806509320bfc570832113722b9420b8655040206f40e78bc480cf)))) (q (q (ReplayFast.packedGroup 6 0x13cc5db400593c2125c408847d174213cc4bc400393b2279c001801302c6058449e80050c56000c4ec8325000e00442db800b13ce029c2df816302c200944f089650592231444d8a3b0c82083436a84c703ca066c04f40138022002c29580050c56000c4ec8325000e12cc4f18609132a167405385590a46004c002862b000e002c4ca859d014e00644ec800b000600141ad82fb0d2e0a7c013401993c2259408f80e08027034c04f850b098e057c2de8600800f002c00180050c562764003814f1112006456d8013058600ca00cc00513ce029c001800b111218b44f18379155221a4217400793b2006400e807913ce0074002862b0016001c3fe82c8800f000c4ec80190016001c00289e1008a0d6a019c02513c1009e0538203086e02942a4401d93b2000c4f3816302c224f400589e7000627640b08163004a2784002862b059221ac1528019014e18b44ca8965049e00442df852b17aa0f7c40b8827116e12ec3148351065900664f380a7000618b4002800b0b3a278c42e858706f2265c1d78bd5008e0ab4155826f00ea059a005c00313ca0b7c002898b014e000c316862b13ca278c4b180190006001400589d913ce27941fb82f50b7e05440b180250b6e278c47689e112c6262c3158bd5127a129405d887110de26a440889a3174a23c45d040198aba10b42a8400b93b2279c00189e507ee0bd4003800b140e24f2005c9e7000627644f283f705ea029c316800513c60de41a4855102c600944f08a8300ae2f52003c2df0007002c003890d000a167400189e7099e285a005c00513c60ecc3e580028013161c35f811c800f000c3e589e4800700440028003121a167400389e7132a1cb400486250daa16ec0168687096e04dc013800b13c60edc0018009000e279c00280110daa0c4426385a5014e058424d8696801700b448685bb0daa1a1c4ca86250b3a12dc09b885d163d00264f380050006001c004800b13c2001431589e7014e0c345848701055a0aac00c89b30081006600289e7014e0044584860300660abc15682ab1092278c5bf89b3157a25d41fd803512060cba005c007014e1432004c2f300c1000e0048003000e279c4f2834f0016278435f80110b7600144f380a71612180c01982af055a0aac42489e313662af42c389750a122a6c08e8a5307b9002e0048007014e1432004c0050022000c01685bb13ca001c00589e7000a000c36a8625000e26bc427853b061e017a001c0050c56279c00389e5069e000c00c89e112ca002401a804113ca000c004801113ce00644f08005000e1e044c5834f014e0072020c005014e2c241db8a9b0856278c44c858702f206ba01ac005014e2314071401d8c06142442483328013001c00c89e10f022594002898b0c56279c1a780a7002220e44ec87ed06c222ac25e800b076e0f2c42683ad13c6142c2be86290fb20aa43638827104a1f84004843b1231006600380a705420ffc00389e7069e0064002862b1316029c4ec87ed07361e4c1508309021a222c1db83cb126a050454d89e307ca258c1b081a1010212f41d681e30e5e055c0c985a5006a036c06482950189006600380050c5600444c589e7014e27643f6839b0f260a84184810d11160edc2848a9b13c629cc4b183610101000e00389e702c6029c0b0849b13ce000c4f0800702c2058c24c85bf13ca004400289d912ca18ac4f3834f014e002c1a0891d118a08340f28a390326105c114848c8017279c0f480fd122220e43c0898b069e107c18f8a7313c6244c48383130b2e161c1f081750bb61b1c36284ad084a0cb42858a6c8007001c4f3816102c6029c24d800513b21e4c00389e702c2058c24c85bf131618ac4f280a7060e0c041938b73000604e4341800b000a1a0c09c812713ce05840b185bf0c56029c4b188370c0a0372005c9e300be2b641ef823712ca0fec020400393ce2794003834f0212222c008800513b21e4c184898b014e000c18f841f13c6183453983fb06261bcc2ed81f107ca00f41f980cf0192237c16582d108a611c2001cd0b19ee00444f380050db6276400c88ff000e222c49d87930612356c5fb8be50dd2019c1c38bcb001631c45a9845b04fe27941a78ddb014e351c02f825b0b2e258c22f801b092600745218331122228440018a731ac60fec48989070626088c56c817503e22d846e387f70ce2115c5c18c450f8a2c1c61782eb097d00764c5862b0409001e0088005003a019400385bb0daa243434380bd005a090c249808880cb004400280070daa007418884c3017a01fc4f3816102c60074053806508f101fe4f080ef12ca07fc47e86ab0c52128a00ec07f003a279400380051316004401686bf0b76279c0538b090c0605043ce884907d20f7c4f1858712c605d4561808080ff00740028007131601fc4f3816102c60074053847880ff27844b281e917da1e041a48005002200b42dd89e7014e180c4248abd11562444539831307aa196c3fd401d93ca001400386d50c56279c4d7884f0a7614e4410840f101e278c1db800703ae279c4f280050daa18ac4d7884f0a72208429d840f101e276405382a50166278422683090416278c1ef8237003a1332003c00700fe022403f80070e5a0014008859d0b7e123c4f3816102c624344c4862b014e2c2430184790f3a21244f088ab03c60b0c5c686408113) (q (ReplayFast.packedGroup 6 0x277c4d689a712ea1afc00a85bb0f2e08e42cf855b00e61f8c1eb865b0bb20f8c47c8313007a196454a86d3019a280400240519046000c4ef86bf0b7600043cb8b3507aa09a401e88d116520012024c587079205d400240338006011402389df0b7618cc4e9899f140a1aec29c8032808f0a84000404580020a844f0404393ce0d742d6400180022e3c4ec40018006000431d89dc800300045c789d8807333dc00189df02ee31bc00a8bf716e616cc15d8b5308c2200c6a2898d1a162b7c6ed8d8516c2091c1d188bf14fa14c414c8a590306358a01acb0714b20ba46b181bf089e10d40248346805f003c017401380760b9400189df08e61354186832d066a0d0c4f78314800f278c172800313be11cc3be84d510720c3419684ef0e5a0f9c01d89e312ea243442b826707da08e455884970b0a2172000c0010026000c4ef89af0d7e001a000c9d9075e000200ec00313be1df44f289af0c66203c1fb8a2913c6000c4ef89af0c6616ec4cf89d3140a1aec29c80328003279c00189df002600d400089e3007618cc4f289af0f12203c2d689d9003a0bb44f78a12803b000c4ef80130f1218cc4f289af101e27642dd800113c60edc01a803912ca254c1f3803b031a010c01a800313be18cc00989af00021e244f2880f13b216ec4f18045003a074a022c03b061a097c028842080870c3412f8043088e097c4098239052e1082021c4210b922d9403d820d022a158c0418482803b0f9c4f187e900760c342238bd304be204c41282670472108459e88d100860494246801c807f000c4ef89af13a602ac3c4863313ca278c40783b702d6111c12f88130c5e08e45f584208073000c4ef89af13ca000401a89d30156000c4ef80130f1218cc4d7880f13b2278c4b2818d00d2201c1db810907ea05a40b58039083a238411840398e6a247c21f89b912a9000600980350002000c4ef87890c6627944d789d30b761afc11a83e7007605040b5830d1026231c490403593ca00d44f1850f1b92004c00189df002a18ec5b082d517ee05ec01f8cf702ee342c5f2836b073a31bc5a986e9005202e447f80011a8a096c22a80a9027a311c6ed8c2f00ee1cec10784570f8a27944f1850f1b92000c4ef89af1bb61b5c01c40418006277c4d789e513c6143c6e48ddb0dae2ae422b87c5037e0d5c0cc847f160e2e0c6ad8d6280732e0c583847f08d60d5c0d98ded11ca09146ad8738806b004c00189df135e00044e98539133e18cc2dd86bb140a00ce3c48633135e1a242c387f10dba1afc2dd896507c220e421c83450afe178432d85df11f223ec31f84e10cb2127438780f3066217d40b9400193b20ebc000402793be26bc00340018002004c00189df0c6626bc4b28789012e274a000c9e713ca000200ec0ab13610006000803b003a051c4f1401d80261e2400189df135e18cc00089d3140a20ec4ec853902522de400e40018006277c4d780010006277c35f8013000f277c319805b010d00064f380350006277c4e986330002279400989e306760f7c11b800313be1afc2dd8317104a051c4bd82870fd22cf4468803d000e2ca419840018b0e004c4ba800313be1afc2dd83170c6626bc4e98bab13ce20ec3c486bb140a052c4ec80ab0a72103c34487f10dba025432580f715861edc3d887b905ba03b4019823707be163c510818f04622a0400087e9050e1cbc013887b06d900ce2c589fb11f209242b489f50bea0d2c08280cd007a17642f385e904122442009c9d9075e004a00cc00313be26bc31989e50f26203c4ec85bb062e0b7c2e689e307d20f945d585870d7e267c4e9883b046a175c106853d019a29a419582528027004c5c789d88027000c4ef89af13ce000c4ef8013121a278418b8039006601040a38803007a16ec29586bf13a62ca417c801902ca07340d585428083278401c80330006277c319801313c621744b186768073004c01c89e1046e000c4ef890d028e111c01e85bb0d7e274c59488251032006201cc00313be18cc00981c313c5004e00980358006277c4d78b8f13b100ce59189d8804f130c2f9857e803b009c4f540139ab6000c4ef801517ee004c617841113ca143c4f082371bb6342c6a38cf718de279c1ef833b12f6111c5f28133070e147c623815d16e6225c5a9844516d6008c1da829106d2358c00e80251b0a29f4298829914b235bc6b881950ff20b6a012c9df13a6356c3198a050a7202a409885310f8a0d540df8dc906ed00764f0831702a620ec0f340138006277c00a8bf713ca27844f3801d185e1044319834f0b761aec6ad89e312c6371c6ed83171a8e05dc67b8c6f0dd2222c35f899f0266274c41d864d1586089c36e8c47035227645b983ff00262d8449d8b7902b20c042d9866d074a209401f8a050a7a204c344839d04ca008c1da87f101da25f414883691ac62cb422b803316c22dcc4f389e312c6371c6858d4713c233dc6378be501520dd41e383fb160e0ba401281c709b22c040e285b111a226ea019c447004f08b421040259ab6371c4f18d4708522394125834d086a06cc6f6823b049a0774233401d8006277c4f189630c6619dc433886513c216ec35f89d3044e282445440198e5a1d6c261852b130e01c2005c9e1092e002c44840138f2601b2008c8491072180a005c78112ca13cc4e183ed047200e4003c9e30672) (ReplayFast.packedGroup 6 0x29f400e8475173a00843f187e50fce26ac4d28a590fae06ec6b1401d99ee27946ed850f00dd005e6a2800313be00545fb8be5070e1ba45e586bf000a33dc637802701522d841b580170056008c0d1804080370064009800900020afc4f383df06e608dc151847709f604bc00f40198026000c4ef86bf002a16ec4f3800907be00043ce863313c20c5c11b837300321b544c5802d032229ac12c82a308ee1fa427d801f066e29cc035837109562f841028331023209cc39084c304c6106a00cccf70006277c0bb8c6f002a2fdc5f283870dd22f2c15d8b5308c2311c4f3800907be27841b982371a8e004c6e486bf0b76342c6ad800500022dcc110803116d623fc0ce8291003236140a382a308ee052401e84fb003e01ac59486f309ba0dc400d8c2f155e0adc53e83b51ade0a0a00cccf71a16351c4f089df0d7e279c1ef8d5b0c6626bc0548a05117a068c29c83691ac60d8c4f28ddb0a1e25ec01240138006277c35f80150b76279c00483df000200143ce86330516279419d801300321b544c5802d032207a453583d504b22a5444840199a1633dc0018c6f13be00545fb8be5070e1ba45e582bb16a62b7c0bb8461188e277400986d7000a00043ce800d1b0a0a2c6ed89e50012356c4ec8b731276088422c80191a8a06745b0848b0a0100664f3800313be000419d858712c61afc2dd83df057e051c11b837305820ae44bd829f0546175c1918a9b00d60dec16b85a68027000c4ef8015000a00043ce800d1b0a0a2c6ed858717ee2f941c386e917961afc2dd80091a16356c4f3817719ee31bc4f08d47028e00f413d85d70bb2104c4d589a510ee1834305803706f22c9c27082bb149a2d4c3d68adf131a2da445f8a7d042613f452c8d63142223fc33480288013002400080050f3a000c4ef89e3051627944f380130006277c00289e700021e7414589e513d6024415184208027111c5e98091047a08fc15982b1001f00040268053061a279c1f3803b028205ac0634009800a278c68580010f3a000c4ef863313ce33dc00a8bf718de2f9437485bb0d7e0e1c5e58779001e1b6c36a898b06f200b40c8804b069209645b0836b13b22dcc00b845117360efc47f801903d222ac3ef8008801f003c36b800313be0014000879d13c60a2c6ed89e51b8e356c5b0800313be005400280010f3a00346c28d0b19ee31bc5fb8be5070e1ba45e582bb16a62b7c0bb846116e6088422c814911fe276449d8c47080a122c009401992762d8400189df002a0014000879d13c600346c285870d7e16ec5f2828b1bb6258c6e38d5b0c6633dc5fb8c6f13c2351c275819d010a006c0a48a7d160e0ba40df8435033211fc07f849e8027070445f8a7d006a13f2007cd4719ee000c4ef817718de00545fb8be5070e1ba45e582bb16a61184623800500021e744f1800d1b0a0a2c6ed8d5b13b22dcc49d822116d6067414882c516c2122a006c9df0c6626bc502840f000f14e44e940058006001c002863b16be2762004c9e30b0e25d41e48175092e0cc43138552800f001c00189df0d7e00144ec8b5f13c60b7c4f2800113ce0f7c1a1802f00f200244f0802680130ee403582a6800f277400189df000a001c16f89e504de2d7c4ec400793b200144f3800313be2d7c1378019003a2782002c9e70002000c4ef8015000a0abc15089e10012001c2dd86bf13c60f7c3f4800d0c4a1b54099802d0d9e29cc0468259115624ca006c001000a0a844f0842b0846000c4ef80150012001c6e48d851ab61b5c6a28cf702ee31bc5fb8be5070e1ba45e582bb16a611844c68149188e278c40386bf0b760abc4ec8b73013608840188b6b0022096c45f8a7d001a277c06a805b0a0613e44a0807d041a1212006c9e51bb6143c3e28b0708fe11ac21a81b31bda239452c8d63185e0ed2004c2ab055a0a844f3830d00760f9c2238bd3001a003c02183cf04ce08f443181070482180c205810f0811001e00082a113c225d415789e70006277c00a85bb0d7e161c00386d5005a002436780ab04b22af4198891102de05d2003c9e7000e0f7c00189df00021fa440389dd0d7e16ec15784230856004c06a885d09f208344ec809b0022140c03e85f1035a100a009c0071bb60b8c5b08001000a356c15089e10dae351467b800313be05dc637801517ee2f941c386e917960aec5a98461131a2dcc110825b117e361453e85310f8a276449d89dd188e122c2628ab708fe11ac21a81b31bda11b439e8739185e0392003c0010856109c00189df0c66371c4ee85870d7e16ec15089e112ea0abc4f389d901360044003890d0e5a2aac06a82e70a06217423a89a509f201f40fc87e1041a1b341ba852d035a11ea003c001000a0a844f086d71ab636145b08d45000631bc4ef801517ee2f941c386e917960aec5a98b730442096c45f8a7d19ee05dc230898d0292376c58382e913ca276449d8c471a16101424584c511ca092c1a684a1086900160038001000a278c007c9e706862b4c1db4007801e0014023804513ce004c003400f93ca0014000800d80ba279a002c0450006277c00286bf004d001600189df135e279400280030002279c1a789df13a62ab44f189e7055a00341db8a09001e0752002c9e513ce0d3c0238045006625d400189df0d7e16ec000879700920f8c02889d910220004178830d0006))) (q (ReplayFast.packedGroup 4 0xf7c009801713c2259400786d513160b0c0f4824f0b760edc12f87e9029a2114431833500221afc27c80190422128c4f2898b0006277c00a86d50c6600b454a800a8033130c0b28a74801f00644ec809b002600ec4f38009061a210412f8d85001e372400b89e10dae35141ef8d5b000200143ce800313be18cc00a87e90022006c4d589a5003a0b2423a872d0ffa1f8c3f087e50fce2ac44228331066a184c18c84a2803b33dc00189df02ee31bc00a8bf716e616cc15d8b5308c226340a48c4713ba00144f28ddb0a1e1f140df8435033211fc5838a7d117e008c6178896803700644ec89e701360c3417b832700262f4c004825f002e278436b803b07be356c00080050f3a000c4ef863301ea018c02c89e508c6212c210804f00aa013435f86ad0072083408a81f50c9e020c0684019801e0024009801713c2001400189df0c66279c54f803e801f00240098001000a1e7400189df0516279412f800f0841005e01d814713cd004e4f3800907be00043ce800313be18cc00a85bb0d7e006400986d5131600b40c88a6b04b20cf2009c0131b92356c67b800313be05dc637801517ee2f941c386e917960aec5a9846100321b5c4ee801b1a8a263400b8d85029200144b285bb0012342c000879d0c6627645b9809b0442004447f819d117e) (q (ReplayFast.packedGroup 2 0x275c0028009000e000400189df0c660b7c4f28a9f17aa2762000c001000a1e7400189e3001200345ea89d8800f000c00489e100160c5c00282df13ca001c57589d8800f277c31989af140a001c1b1400b80060014000879d13c600344f0831700122bac4ec4009800200143ce800313be18cc4f380150012) (ReplayFast.packedGroup 0 0x13b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80400008090000000a0005000000004000000084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80400008090000000a0005000000004000000084024000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80400008090000000a0005000000004000000084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 122, 156, 158, 173, 175, 204, 207, 215, 234, 243] 0x80400008090000000a0005000000004000000084024000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
