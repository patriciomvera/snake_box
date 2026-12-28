import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374688cd)) (.fork (leaf 0x1b616c2981b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1b434865) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1be17c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd8daa248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb9d6c236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x102a03) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xba16c2a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x13e25c0f817)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0xda1942682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd1d9c244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb1d5c2b6)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xea5cd252)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc32863)) (.fork (leaf 0x1422644b889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e61ec39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b724c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc2d7e23c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12e8ac)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3746688d)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1a432845) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba36c6a8d3)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e234466851)) (.fork (leaf 0x1021842e851) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2644b893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b124a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21a433849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102145) (leaf 0x11d88a)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2022043f879) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea1941a825)) (.fork (leaf 0x1a22c448889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac3382f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd55a3246)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c23827) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb5d64234)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xee5d5254)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31843) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4778ed)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61b43582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x15226444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfcdf23e2)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3446684d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21b435865) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcbd9031e)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1a432845) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c66891)) (.fork (leaf 0x10c15f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xda19426845)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021c436831) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12589a)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbcd722e2)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43685d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf3de0258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21bc3384f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11a804)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12a8a4)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b635c698c3)) (.fork (leaf 0xe619431823) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e440879)) (.fork (leaf 0x1b22644a889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4581300)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfbdf025c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xc21742d855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639471863)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x122814)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1b432825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c32863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1cc2a853)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b324a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21a433829) (leaf 0x13c848))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e470881)) (.fork (leaf 0x2022043c841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf85e925a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x620bc1682b)) (.fork (leaf 0x16625c49883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x124818)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x13623445883) (leaf 0x14c868))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfedf625e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3446684d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44888d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcad8e240)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1a432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c2344678cd)) (.fork (leaf 0x10815f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x1aa25449815) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021c437869) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd9dac248)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xbbd702de)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x112a23)) (.fork (leaf 0x1021f43d875) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c828)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba16c2681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d412815) (leaf 0xba16c0e81b)) (.fork (leaf 0x14224447889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd259d338)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae34c63897)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb2d5e2ba)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xeb5cf252)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22644b889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61cc29833) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdfdb824c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107147) (leaf 0xc357f2fc)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfb5ef25c)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda19422825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021842c821) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb224a)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d21c434867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbfd782ee)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c871) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x102159) (leaf 0xf75e725a)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x13625449883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd5da4346)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee19c31847) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb6d66234)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c69853)) (.fork (leaf 0x1c61cc33863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de33c5788f)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d439865) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12f8ae)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3346284d)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4888f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b435865) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x121892)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678cb)) (leaf 0x17e27c4d88f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0x1021842f851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xde19c27847)) (.fork (leaf 0x10f195) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb024a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0xd219c32829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbdd742e6)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf4de2258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0xba1542681d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xda19416825)) (.fork (leaf 0x1a224446889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd45a1246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde1a433847) (leaf 0x139842))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb4d62234)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xed5d3254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c31843) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22844c889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12781e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f80e)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5d03a)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfc5f13e0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xba16c2a84d) (leaf 0x131832))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba1540e815)) (.fork (leaf 0x15e27c4780f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43284d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd0d9a244)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be3646b897)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe95cb252)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae35469853)) (.fork (leaf 0xce19431843) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x110197) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e80c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x85)) (.fork (leaf 0x20220430841) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1be17c2d81f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xde19c2782f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd7da8248)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb8d6a236)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19431845) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61ec35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120810)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2444688b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xff5f725e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3446688d)) (.fork (leaf 0xf616c2581b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x19a2344580d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xca58d240)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1a432845) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x14227c4d897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x108a0f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd95ab248)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba56d236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x104a07) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf25dd256)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x4207c0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1b42682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c698c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb255d2b8)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeadce252)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0xd619431843) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee1cc33863)) (.fork (leaf 0x1722644b889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdf5b736c)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x101147) (leaf 0xc357f23c)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xfadee25c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1a432825) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e634c59873)) (.fork (leaf 0xea1942a835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x101153) (leaf 0xe75c738c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233448851)) (.fork (leaf 0x1021842e821) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdc5b1360)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21a433829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x103145) (leaf 0xbf57723a)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2022043e879) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x12d8aa)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de37c6784f)) (.fork (leaf 0xc217c2d84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7e0dc17827)) (.fork (leaf 0x12e25449883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239454869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1bc33863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb6565234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e42c839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31823) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1b627c4d893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61bc3582b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x6b056)) (.fork (leaf 0x19226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12f82e)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23344684d)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x116a2b)) (.fork (leaf 0xe21b43584d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x121812)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1a432825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668cb)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1a233c66851)) (.fork (leaf 0x1021842f859) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xea1942a845)) (.fork (leaf 0x10e195) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdb5af24a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbd5732e4)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf45e1258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xc21742a81d) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x14227c1081f)) (.fork (leaf 0x16224446889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x123896)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0xee1bc34867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4561234)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43b859) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xecdd2254)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023f44087d)) (.fork (leaf 0x1722844c889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba24c)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61b435863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc4d82302)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5b036)) (.fork (leaf 0x13224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfbdf03de)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x7a0d40e815)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x122894)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc728e3)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1298a2)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c32863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61cc2d853)) (.fork (leaf 0x10d197) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdd5b3364)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc157b2f4)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5)) (.fork (leaf 0x20220438841) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf8dea25a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde1ac1782b)) (.fork (leaf 0x16626c49883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x124898)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8569236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda19431845) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfa1d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac3182b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc8589310)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfedf63ea)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3446688d)) (.fork (leaf 0x1b616c2581b) (leaf 0x130830))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44680d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcb58f240)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ca1b434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c678c7)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf21d432855) (leaf 0x1458da))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e2344678cd)) (.fork (leaf 0x10aa13) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021c437831) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12581a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433865) (leaf 0x126645274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbc5712e0)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c8a8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1742d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10210418821) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e635469893)) (.fork (leaf 0xe619431843) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b924c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1b43582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc3d802fe)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef3dc)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e23c4580f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xcf597242)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ca1b432845) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe7dc838e)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae27c4b817) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee1cc29833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdcdb2362)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21a433849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc70881)) (.fork (leaf 0x2022043c861) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x104159) (leaf 0xf7de825a)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe17c2d84f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee19c1b827)) (.fork (leaf 0x13625c49883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3ac7186b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd65a5348)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xce18c23827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11b806)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac31843) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4768d1)) (.fork (leaf 0xf21d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x11e23445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac3284d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219422825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c6a8d3)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c234466851)) (.fork (leaf 0x1021842f821) (leaf 0x10de14266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbe16c2784b)) (.fork (leaf 0x115195) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61d439863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdbdb035e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11d80a)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf55e3258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x15a29416825)) (.fork (leaf 0x16228448889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea39452865)) (.fork (leaf 0xde1ac3384f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd4da2246)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1a433847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb5563234)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43a859) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeddd4254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3345688d)) (.fork (leaf 0x1b22e44c889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12789e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11f88e)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfcdf225c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1742d855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19e27c4780f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x140850))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe9dcc252)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xce19431823) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd219c32863)) (.fork (leaf 0x13225c4a889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdedb624c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21a432849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11e88c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12e82c)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe17c2781f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2644a893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd85a9248)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb956b236)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x1ca19431825) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394568a5)) (.fork (leaf 0x17626c4581b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xea1cc32855) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x120890)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2444688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xff5f73ec)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15b44fa42cd922a245c07a42cb8de6279a164c20b041a03ca162c7810f0a278c4f3804101cd0546131815104750b0e106808c857f1fa43f780f485771444231849e856b132c26680f6856727bc1aa824b13c90ac6426885301f103164f2869f018a1a6a157c88d13e10ab613280f685570a343b942a793e203e432081ad11250a964a787df127d0a8e11a8a1b04710a8638c89e8853f130c51a84bc806700cc4f1429d8fba03d214dce411c8626cc4f842978fbe247c49f4295916227ca149c34f13dd09fe6068c2284fb315c1348c5884f322dc53c88b084eb22544f842738b1208e2138c6c30d7109be71581071c5909b607c87b31129046e08d89e484d7350c6ab425f92d21f5c4a042519b7204146dd424f92d22522126ce4d049904260848e56849b042472a424b921227ca123c7bd116909164fa85a303dd09063928729140108f6083823c847f37e42678dfa847b142426385250a9508ae40d8a891031042672881091ca508a63a8874f01e9088e439887101e9087e42288471401087637889e6843726fc4e08a0083df27d410781ee840327cc45a8a97115d07f63bc89ec834f069c4f841ef8b0215ba0f5c95503cf25a43eb894083c727bc0f18a4d069d078e1a989ee83c315ac4fa41db893e129c03884cb01ed075e4f4816f0a62048a0eac16f0971074e4fa874b1362265a0e6c849108603e20e5c6051092207a0e3c5a30acd06b645d81ac8383109420681b187160e3407941a7834e22440d6c8bf01f106ae42b885b01e906a641d89ee834f27c444680df1121068e1ac835f01ed06867398e82824f049c65c419f824e32da0cec1271969066e0938cb28333049c658410d821a2f420cbc10d179d06160868bcc830704345e54181821a2f22089c113178505fe0898bc082fb044c5df417b82262ef20bcc1131775045e08b8ba482ef045c5d14175822e2e820b9c117173d05c608b8b9c82c704945a14161824a2d020aec125167d05660928b3c828f02cc590411f823e2c420a1c11f161d04860908b0282530484580411595e604a408a8ae4828304a4570413f93be0b8209ec9e90e4229d438f412b8d5e1ac45004127995a0004657412383ae27a208ec91f124203d208dc65713e5045e5cc80ff1735044e5db8bb9022305c44f5410f974e28bc5d4410d978a040c5e3400b80162dfc5b6400b825604440928b4502322cdc0918b27023e2c5c08e810f0226045c08d810d00163a0473f8aa68017002c55a410d821a2b0a08dc11b1599045e08b8ada8227044c575410f821e2bea08ec11d1611044609281190166047c0908b5916b62d245a18b33166a2cac5918b111606049c08a811115c62b9456f8ad3016a2b42093caf315de049a095cb5d16d504a60948acf01f62b42094c11115a5049e34489e4824b2ce40808b3a823302cc0918b24816704940938119022a044457a8af715de2b8c5728adf15a602cc568412782422c12092c11f1625048e0918121023a2c1a091c11f1629048657e800315fd047e58580fd16190476087811915f1043e089810f15d1044e08b811315b1045e08d81171595046e08d811d1cfe39f4552411d80162aca08dc10d15810466087811515cd043e089810f15ad044e08b81131591045e08b81191cfa39ec551411980162ac208bc10d157d0456087811115a9043e089810f158d044e08981151cf639e4550411580162aba089c10d157904460878ac50222044c73b8e751539044e0058aaa8223043455c410f821e044473c8e77153d04460058aac821f2aec086c9df156d002e4ed8aa880130024536800a82170024535800a82130024534800a820f0024533800a820b002452e800a800f0024523800a800b0014508800682070014507800682030014506800680070014505800680030004504800281ff0004503800281fb0004502800281f70004501800281f327844ee89fc81ef277c4ed89fa81eb27744f089f881e7276c4ef89f681e325cc00540e18f9a001a06fc7cb000d03763e3800681b71f1400340d98f4a000a06bc6dd000d034e36d8006819f1adc00140cd8cd2001a062c661000d030e3198002818318c400340bf8c5e001a05dc62b000d02e63148006816f189400340b58bf2000a059c5f7000502c600385f5000902be00385f3000902b600385f1000902ae00185e9000102a600185e70001029e00185e50001029600185e30001028e00185e10001027600185df0001026e00485dd0015026600485d500150256227800881270bdc002408b85e60012044c2ef0009021e1768004810b0b9c00240818562000203fc2ad000101f6155800080f70a9c00440798546002203bc185000901d60c1800480e70604002407182fe0012037c17d000901b60bd800480d7050c0004069827a0002033c0bb0009018e05b800480c302d4002405f8166001202dc0b100090166056800480ab02ac002405381520012026c08b0001012e04480008093021c0004047810a0002022c081000900e603f8004805f01f4002402d80f20012015c077000900a603a8004804f01cc002402580e20012011c06f000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x348c1bfcd0d065f0bdc67b419b9992066a0c2ccc70309060e6628182861b33040be42f783320c341978cbf05ee333a197c32f19b90c361868cea824f323c093417b991a05ea0b9cc8b02e50cd66438158833310fc0cc8335190a0dfc64a4335866a328a21fcc6f087b316c21dcc45087330bc21acc210863302c217cbf7030305c45f14179971205020b8c301085e06040bc8bab170e05c2217cbd317a90c065b882fb96962d7a094cadf0251068656e812882c706840b182fb1cd1058e0b18e708343068418082fb1ccd0c060b18e6e84df09bc71483011c3d09be1378e32866f0cdc71383011c390cde1378e3085f30be471283011c350be61378e2e85e70bcc1818db685e709446e2419f833e0c0c6da419f84a2370a0cec19d060636c20cec2511b7d066e0cd819d05ee335a0cec32f19c9066e1868cf2830b06140cd82f719a9066e1978ce2830b0c3467841838306061417b8cd2830b0cbc6704183861a33ba0bec17d03060bdc6684183865e337a0bec30d19d9049e093817d06fe32720bec335195505ee0cf817b06fe326a0bdc335195105ce0ce817306fe32620b9c335194d05660cd815906fe325a0acc3351949050e0a1818502422ebc0be414397a62f620a0c141030605ec0b98bac82832f4c5eb412982b20bcc17c81430252050419b442d8086278a125c24b13c9051e2c08597028d051607f819302d20512046c0fd012202321a9c0ff08be05340a242e586a627b201fc9e7007e0b92138c0ff04e10b0e07e82c2856f0004160845d056d002600489d48857270c0ea89ea830f14d400484370b7a173a0a9c103099a05940f28153030d10864fa856f14b615aa20fc77513d902f608080bc883b1c6c4f444198e4227a220bc56f13e910562b389f488171c7c4f444098df2279a203c0010f4d041e0838978880b00143e84401906a27ba085c10b0b9503a607489e287ff1ddc4f643fb8ee627b21fbc89313e10fce45a89f287d722bc4f943e9916e27ca1f3c88f13e10f9600082b687bf22444f843db907e27ba1eac83d13dd0f4641c89ee879f03fc0a243cd820a115a1e5c0fd0119038e07189e281db03b44f140e581ca278a073c0e713c503ae07589e2806303ec01841dd83ba27a21e4c103030d0f1e083854a83b307644f441bd837a279a0dbc1b713cd020e0018082836706cc4f341b98372279a0ddc1bb13cd0aa607f86b884af095c4f5425984b227aa12ac25513d5001e00382a884b7096c4f5434d869a27ba1e2c6f513cd0f0e37b89e687831bc44f343bf8216273a1aac35513dd0d2e1a589ee877b22cc4f943bb915a27ca1dcc99b13e90ede4ca89f4876b1de44f643b3933a27d21d8c99913e90ebe4cb89f4875b15a44fa43ab81fa18f21d4c6a513c90e9e34d89e4874b1a8c4f243a38d3a27921d0c69f13c90e7e3ba89ec873b1dc44f6417593ce255437a415d93ce1ca44ac86f48087010c30389e6824305d40ae8b8f16ba278c5b68b7316c204845a380cb169105760ae8b6c836b06d44f3439b980e1cac604439988ca03ca1cbc945151624f219bc33715e105760ae8b7685370a6c723433d8536391217cc2f916390bce1798b2c86170c1c18582ff067a24f21cace210a7e388a1c4c237146208ea1c3c9f108521edc44a438582aa01dc11c43619a3e0d8469043839ae223046b9438193d21e3c306872086ff324c0898c9086fb319c6218c4a86ef347c4258d2086bf102c512841486b31e3c3b843538cf21dc21a8c16f09810d3e0d88572869327ac12d82530982016415a43478c3e27921a2c95105d5077e0ef89e8867f25a415f893c867b25a44f7433b917a22e450041c7838e27d219cc2c70996128a0b0c9e301da28540744147933221644f8412593d6098412d41198a6e063428341178fca180440d411393da1e5c4f2410f82b60a8a086c35113dd034607d85fa8167347c1b88d208017043c19c810d0226047c5da811702c2051c00580b3023204945ca8b9716ba0cec5a38b83163203444f1433b96422cd419d8b49170a2cac34189e486772d0c5988b4116ae2d9c5b68b7a828f051c5a88b5d16c905865ae816116ce2df40058b9686732f4c5ee410f97e22fbc19c8bdf021e2f8219cc11f176205fc0cb817797a62f6a08fc177067205745be811f02c22da219ccb9302ba2ddc5b6415d823e2d745b24121822a2d3208fc115028e2d4a08ac15d06720cec08f8121066e045219dc2f9163d0ce61798b2e866f0cdc4f28aed0c3e2bba19bc9ef066e2794577861d15d90cde4f48aef00ca2bb219acc9f000e3282197ccd9000a336a186cce7061a339c18b8ce8861b27bc3ed8ce8860727946d5824b1b590c0670b89571c310a6e14d8e430b06390214dc29b13e90bee731810b1cc9058e73580091cd905860a38b5702c60bcc08c8b32828f058417d82f9028d0bee1798b3085f32c644f1809f16350bde4f982f7199a0b7c66542f793de332c3e18ccc84a7094c4f542f588b2076a179cb2902362caa036cc07181201b40fd80f685e334646968d2f1a3e34846898a551a110bbe47788ed14010bb6000830505820ada175c945151a24fa174c7d7129e250a060c9e90e36035c06080f885cf27c41738a9311250b9e44589f081af27a415080d70e350b9610481b285c327d44ca8a931335097612e89ea85bb019c030823485ab)) (q (ReplayFast.packedGroup 6 0x27fa310c3e7150a0f7a30fc86510ce03d227dc9e700820a1c27d461193c6109401b80e487d30b7c1f4460f860a0c24079460b93d21e3c20c4609825217140bc827f03020e6c5fa435d86b60d744ff460783460b641aa4603813e0aba075c9e301ce286c07545b58b6a27ca2ffc09704ca08ea2fec157008214840df45fb93da0e7c1da8675045117e668589ef1a5a34bc2fac3611a2633d467e45f38212115412685f488ef1f4c3ec80f48017171423b85f917e617dc2f9800a8bf3050c00545f783da2f7a2b5cdc708ea37221cac39513de388c2b585e2825304a44f145878b0e27c22face6102c517ce090811e8a97152c4f845f18a5e141a2f7c6130a6917b61cd8be08bd714bc25c40e193ce00d428880df82ae06d206ec0dd01c20fca019c051006600c206dc0df01b60fca2f4cd0b1a2515062a085311281179e2a08531128d013e019804f0061179629885068b5f253c2d745e392d227a210ec9e712ba1b3410e45e193de25a430d84008adb03d436a856c8bbf0b6c1f245dd8d561aa450045db80ea03da2bdc57b10450d9e1b380f68bb3168c2b9408f8142023a2ebc50913fd16664e085988bab1c8c07c45d38236094a2e8cded1bfd07ee60381fb1811173e1cd8bf5060504565ae81148927124c26045cd808603920d0c1f50266001a094c1a1008604a22e5ccfd1a2517266038739181100ae074802b01c907b660381ed1811171e2b384a68aab27bc42485548b8b2ea40ad8ba68adb04742b645c3822212f213cc27913e517062d485a3076112f625e8a4d098116d645f8653077916ce6ee8dec859f27c43dc89db059d16c64c0893e8b5f25544ab859f13cd09de04b8277071116b60ab82328b5716042b945a5923e164a2cfc157094916664b280088b2b255449f40cd84ea033415745938f5a101a2c8c54113d1163618a830f01e50f464f783d1150e06a2077c02f01dd097e4aa825e8b17366c2778d9c8b0f32ec3dc8cbc8acf13242b345858f6e24c22c1c04301cd15fe35d82a88af729bc4104571970a2e0c098c131026e03da2b7c2a901e907e60fc83c68adb03d435e82a8879735a46bf408f811e0f2a289c05d0a2502ee1e080bb078515562aa89ee8ad738842a08e228ad31384228810908aa05dc12681968acf131c4ff44118822293c206455b986a312a2aac555150e27bc30889690351155e40e8a85103d15564f7861112d20f422a8c60101e9153e263852b09810ea64f981ad01f21ef41f4426d875229e41d041a793e2069c0d6864704d9152e0d680f90f660fda08cc5110231152632a83aa8a4f149c2834259818e0324079425784ae28cc12c4547818e032427f454581a203d210cc219042e13aa0dec9611296251a0dbc9e7036e28b40de45438a6a08a209cc13b027227fa29cc18f01e5030620083d101ba030229ac60101a1117622f845d01e511d6491847513e914b60a5816b079d14a60a58189079d13d64b4893c88c70c1c06484f48733118c1cc451b85220a644ff45158f1a1dfc20f4513806a03240c580308a17086410b80f28a0b044c1ce43ff8f1a1df41ff450182d20f3a27fc47308e203ca27dc9e70a42055c0d98a39036907960f281e901ed13e64aa82ea89ef27d44d68913075d13d601b8195006113ce33883aa89df23c44f844eb86360c7407944e99236247407a44e7923611363df8406889735946a28d4e85f337f417c44499bb237ba223cdd91bd506766e68da1033911166bb8d8a8887352c6b344419a96358221fcd251a7510f60ac8d0e887733e4687433599f23452186c335061910e662e8c7085f70bec62344359862311a218cc31189906060c08c2282e305c45ff437f97ca2ffa197c17117f10c0e5f28bf885ef0c0c17b844d1b9d0c0e1818dda85ef0bdc0ce844b1b450bde17b84491b190bde17b84471af10bde17b84451ac50bde17b84431a990bde0cc84411a7906660be837f1a4d05f60ac832f1a21056617b815902fa066466142f785ee33ea0acc42f02b210fc644442f87ae10f463943d7860210ec62f430185f610e462442fb85f610d461942fb830210c4612418182f210bc607417982e206045fd417182f205c45f342d193da1e3c33a87708537170c1eb41418b820b4208ac11516e605041808b8a82f304540bc82fb16e909be137829a88a7114c14d445784de115a270c45308ad137e6fb8e0689bb37d470344db9bee381226ccdf51c09135e6ea8de689ab37546f244d39b2e0bca268cd6f1b0912de6b68d84896b35bc6c144b39ada360a258cd431ab112b668d8d308957347469844a99a3a34ca24bc19b1a09049e63e8126892b31fc093447d98a631a223dcc5518d511e66158c3c8017002c60d44778016306208ac477022a2d3a23bcb4b16c5058e72d8162832f39640b1417f9cb6397a0bbce591cbd047e08f8c028287047c600400b823e002c602412182862fa208fc47702ee065c0bf8121023e2eca23bc14317d911960a18bea82c739740b141099c9e042214dce3f0535115e71e829a867b38ec19e44559c720cf2137ce1504dd114e709826e866f384419b44519c1e0cda17cce0d05f1113e70582f8860711346e542f39b520bca0cfcda7033d09466d28251060636ca128c2511b811136225844d1b3e0c0c6d7444d84a236f2225cd89089335d4223cd5f088b3524221cd390883) (ReplayFast.packedGroup 6 0xab41c44749805e03da3a2c78f0bf51d0e32d8df08a73064429c474188720c3239fcc2d04fa30d4332473d8b0208e22ffc157050e17fa39dc85913e51a7e34f83d08e73053c0a2473793de14dc189834a8e6b187c4f84733855a09722b5c56b0e5f2d1c0658b48883330dc62584188e4b186c48188408e4318e468b459f8a22167a38fc7df0fca03d216aca6105a91c763a1874501e91c6e04f83e68e3308a44f64715832606540d847138866106c20747118322063c0d84339858e0ce451884a68e1b279c01d802703651c2e0b98c6118e901ce03980f682e7161c0b9430d8b0e0c320bdc58702f512562c38494824f161c093417d8b0e05f221ec587087906662c381988e0f1e3c20e47058732143c283470380ca184c09142f19a320bc2349c9170d251c060aa84cd094915f61c18d5c8a67301c3a08c0881af27a430d878f01ad106613e8c6086cf15f408540b39a3e348405983668817106420580650a660d2a37ec4090df729bc1e143a98b6a0ea237cc77f0f0e280237bc6f1021d016e02d81608deb098c11c43a78caa0e9a379c16f0cb11bc6133826113fd1bb600a801103611b9629f81d48dc71df43c583b48dc3252c4b189488dbf1d2c3a680f48dbb37742e842b19a3e0ac469046db8a7a075236cc9f50d820eda2c3cc83051a320208fc587023e1ab45fe411f823e3052356cc0718122fd451f8bf2846b1ab435980f880f308cc03c823488df082c237863287cb290411842d785ae0f920eac5a303a91b5e4f4818d02451b4e338867501e90fae4898229133d01864f983bb151e0faa029c05b00c2014c05e46d1804a00bc0ec46cf84ae1b2e6bd8d7d0706357422046c792d22522032c06513c9089e11389f28d8321d44f946178c2e18541a546bd8c2e185414946bb9bfe0cda13dcc5704f6316223dc47b1886313a35cc8e510c2237a35bc597135a108235ac6710cea047231bc0cb07f5135e30a83d089ab347c4288d20836b128c0dd81b5005a0ad2269c4d309ad0bce17984d683070bcc26a417382e6060a0a1c1431829161e08f8c1689af18dc26b42518c6e378a0cdc2511aee36420c2c1850b0e066c68346b1830a340a31cc1851a0109461288638833f36540cf45918b5227aa29fc53f13de25ac2c8428d851a278a33bc0a90ced199e24084850ccd00264b380088d5f27ac2d486288bfb0a1c2fe45a58fbe1692355c50f12ae0baa1ffc3ff13d9139e43884e68d471d1432184f28a5b062429645158a2a27b21a8c5a306a10c4618886a28c4318844f84599920216621bfc46506fd147628e851913fd1aa64d883b08d4f1d1c1d746a5935a27d2351c46d0bbd1a866c9819e8d3f0afc4f7469d8b520eca0e9c9f51242074a34dc61b05411a6602e80308d2f244c4d683b28d2b21644fa46938d8a0aa2347c9b9077d171e08585c68d1b1b542bf446788ce11a407940cb8196278a339c4d309a90dbe339836f13fd1a2e0bc818104fe07b45f9461d93e60e0c4f8406580ca18744f4405380a6016411b416193c6025c0b046819af6095e31c8d8f04a1019e12b89ea80c30184033823680b7016c03182368cff22ec2eac7270ba919f60fb80068cf7007c00e857113c519b602d866c86df347c1b78d208cef0b343d884068ce7348468f836b0cdf0ddc4f744459a3e2954690436f90960dbc4f7419d888a067214ec7e3053919b603182348cd713340b384bc862f0c5c3ed89ee8cd3159c09781350569199e15a805f8466017c11c466598963182178c2f10bf106fe01d81e9037d00263cc8008855b098c15646638972021c260466192c6259c19d442193ea168c10784208baf14342eb465f840a081c4ff465d9afe38046c98df1033e196e31b8de08cb314c425c46578a621302044c08906d203da04fc09f13c519463a389b1133d193e4f181330506038a326c2870465192e0a7849e8c931f0425c464592aa2522320c28d046518fe016802303b917163e084c28b1700f407b452793c61e043c289e70076039a1d0c9ef06ee34a21a3c0e500b6039a104c5090a4d080e6038c090406082407b406f846601bc11b42df8c360e82032c065068e27ba113c7c305be27ba112c227044a127a2b5c11516d915a62c085d888a719d430a8534824317145fa89e913ce2f840f6812117fa30421cac3950ad10bde1ca84528253162c2b585c50252161c17b8dea89a7162c269419d8ad6162c0ce42f9872a0be2227c395089d09462c5825088cb1714232430d8b0e0c320acc5c50b0e04a40ac8d148307161c0c143d78b8a04a41eb8c76830b161c0c244978b0e125a0a1c5c5028518f62e2812082e304a42e28170823f171408f417d8b8a161c094817c887b04a42e2858708790bee2e2812905f50c062e281290601066609485c50b0e066469d432f82521714197442f8b8a04a4217463b825217141eb8c7083031714094818082f317140948178822b1714094811488f3002c23c44e1872a1382137c39504dd115e1ca8456866f0e5419b4451872a114226bc56b09ad13562b584d4833f162c0cf42f38b16366417946398ad6374231bc56b1ba518d63dc89f08c6705b41e7463193da0b443c780f50ce20e72317c1b5005a06ea1acc35913d918b64f18425005518ae07b82b5058e1282314c16f04b5189e4f880f50c3e1eb4157462584fa3192311c35d079a))) (q (q (ReplayFast.packedGroup 6 0x20de0c980f2906b0554151446380ba118a419c6f1054520be3a38781105b0fec53d83b4904731840bd482188ea24f23c5c6390f15207e020842501cd207669684b090331edc2f0481593de34241bb87989023106c2b3436f816609dc1b7449593de342c1b087e6861f0c3c24a40df850e037a2cdc7830769058e2c7859a821304240b14295877a2a1c14a480f8cf21e7a0b9cc4302e51e5e02085788c8f191c3cb47f59af6067a0c7c6b11a2d052e0c7814a832f342c4f78cff0eea344c67a83610fa105de0bb8196816f02dc07c4235970a08d45c1444d922a11323d2c60f08191e7608a83028f17345c3c4cd2d0e0d1b7e020842501c904e65c2813917051b3e67a877489af110c36742a18f7e1062067c9ef0fae14fc1cb891f1242047406787f509ad06666b58d7e819f27bc4f4878f0332186c3df82a1019e1b7a2f4c5e90fa11dd619a87d10f220ddc685843a8843116c2c08420860330b418087410eea18ea3c2c0cb08790de645f83f286e71bc41bc837288df301c2378c0889bf09446f8823f1c02137c3d245df8c1a107224ac38b0bbd061624a8184824f049c0c24497892a125a0bfc127092d0426084817e82ef04240bb44b18f0a12c23bcc7851aa91c1e3c28d528287050c3c5411f823e1e2a0bdcc7b02f5102e6098788827b04f420546df8f3a27b22b6c6df0ad90abe15789f0887b10f44f6444d90ae11322bbc57713e91b6636c89f4833306644f74415813a105233bc70713d1169605286768a4711640c685110bc9085e2348216851f16dc14742898a460a22229c7d908a5106643285a4827f089c09f430d883227aa17dc2fb06191c964f489e51206186c39280d7018a07323acc7790d451d5e3ac87570c41202610a8807812208ca402cd7f1ab635a20c5c18b031203ca31dc63b0619138e2718df890030e34400480384a6016412d48018362119c10b4419988610621b9c37305591ffe6ad8d6487af040c0d6417387ae05ca3cfc8fd0f3d16b62c085ac887309fc21842fb85f609f421c47f58a7a27bc3eb8501100e15023f9c9e70902122c0dcc1bb142606e2090c1210f111e466958790858b0b141da47f193ea047435347cd88ea116c3534579884a0cc228fcb8517061f342b8428f8a3e15e4213828f02151fbe0208521084a183c1984755936227d2222c4450619085e0c4821687bf1d4c3aa83de8fdb09446f844458f8210e21d0c791088a0e823f5c03513c51f9e68987d082772e1409d8b828fc7032c1ce47e18ac2153411947df81960e723eec1330cd104964f582910249108e63c817a851316dc21182888e7b055c39e47db98221e223eac941153224f23e8cd290f211f3e04b82308f9b040c11a437386e61bc23e5c63d023e1e2c61d84a68f930c0c13f47c784260854079444b889635ea3e2ca4104a9138e2718dfa872b34b425987850ce6354c26c8d6907291f0e13f8c368f8309fc21a44d59a3e348426a884f14010cf6227824d867a09323dcccff1a251ed669487911a9d0abe4d682ae8cbb301c6048203020211ba1cac65d07291ec610789ea8f57359434047a998ea05ca3d3c27f186e312a3d2c4510be51e8e2c789fe85130a241b3442f885e0c32272c5210bc1138e27184e501ed1cc639884d88a031b4c07a861501a1085e10b85008cfb19f41e247a18f321102325c5810c951e7e47287e111bd1e76369843c8d4703d421fc6550d4510f63c7835915020e7a0bec43d02fa10fc3cdc36119e9166e213810a8aef166c2bb84168f3310ec21f4797917e1882353c9f513621a9a3c9c9ed0e8e0fea094c129049a0be419e43cf829e0f3a322c7d70c890ea64f9890307511cc625986728bdb2fcc4f4832f0bd911363d8844c8e5b0cdc2f945ed84fe17b4304425d84c2097235dcd650d4235ec32d82571be237747008ded0d7617ca157c7b7055d11be396873101f1052e0a5846e817f16a42d183b2816f02dc05f841c8eb7040407c474d82ce0f22397c1570c311a2e21e843e835327bc0d48a7307b5115622a824c8aeb27d42ba859b082d18662cb89ad093d182630c872f0d15161e30c872f0c110e563ad839482531d3439786190b0e04a221fc74d087d056630c872f0b0e05621ebc72f0c320f5a258c74d096109ae3a6826a82e31cbc0b8443d8e5e186421e42fb8e5e186417d43018e5e1864180432f8e5e0cba217c72f0c3210ba31dc72f0c3218ea0c0c72f0c3206020bcc72f02f10456397811484ff186413f44798c3211e2005c619001630ac61f41098eb60422126c75b04991e463a68d3e8f17186461447898c32309a3c2c74d1a811dee2cb8581075d093e4a789130fae093a3bcc9ef12061854200414d829a0f3a2f0c1570b02127a0ccc9030bc1057e0af83ce82fb18643a6872f02fa10fc3ae81988be71d6c22b85f28eef11d42f2477584fa31023b9c20f13d51dc64f4860d0e621c1a3b5c6010e0603423b4c951127d1d9e30d80c501811d9630c872f065e09fc2fb81808ec727a430d896908391b663a789210db11d864a78913127d1d7e30280f88ebb34242228d0a8eb739242c88e4a8e9b27c469a89f310ba34da1becc5106f91a7e0888591097918964aa89448a0305342804619983a084460f44a793d6310c6278624842308444f54415814627bc30c869e85ab27d416a84148947129c51884a28e97) (ReplayFast.packedGroup 6 0x13446bf86730d42136432d8df11c0217cc19b85d11bba095c6bd8d651a9e1dd43a084350b0e2db208bc48313ea1d3c3a8871f057a0b3c0a0839312fe165c3a3821113e6216408b88f110f6104c13c8391044e024442f848f0465045e3a787510e3e120c3a38635022e15ec1148829080e089c42f8355091e0dac2e6422b8766072e281811d1276247c35a85350bf6044c3814133907227d44f988590866092c3a387510e9e16f42dc86350a6e04cc141856710be089c1f4841910f6045c11440d18a6e27ac2418107042220e44fa87470e721d444f9817b09222164146876d01a20a3429b8483042220e44fa87470e721d443a789f310b2165c099871f057a0b3c12c81cb028223c443d8393082609e41c882270122217c2478640839720e44fa897f0b2e2db45ae828d02de14dc241883913ea310c3a387510e9e08446eb85bd0b7227cc42c8e350c6a13b408b871f0e0208a42b884070c9216741b7822a81a30ecc0e589eb02f60fb41fa816f042220e44fa87470e721d4429b8503023a24ec07d860101a20af4079870301220b0c12183888397047449d80fb0c02034415e80f30aae1af404883710e9504ce2cb8537090616f42dc824b08660f741fa85b5026621ec1f481ca826727cc241863502661c7c40d41cb90be123c2e64107907227d44f9882d0f022d743bf87870a6e27ac2488dd7090605bc0e588ed0c0a16a44df89c10436310c41d84bd0ae2133c6368cf5185a11e42b58465023e30e423d817f09aa09f46278c65084618e4255823f1bd2361c4f983831ab638d46a2826b096619cc26c8b6d18da09f4616856b08ca047c61c8c4f18ca108c31c817110921cfc3d48cfd05e2112c3e887751a261d046858435043e161c3b28bdf17ea1bac4b481068c0b23c429b89eb090605ec41c89f513e6216441687810efe0a342de85b90762051c4d1887b04f2089c42f848f099a133c2e6809b0cd2181441588271062155c21686e701d6041c3ef879505dd072e4f5816f107227d44f98859105a1e0414686350dde27ac29b8483107227d44f9882d0f022d743bf87870922375c71a89a3039616a44e08c43107613542b8822b16d9072e5b6883913e605ec4f585970922072a377c3b10c0616a425e848f0912152a302c4330a6e1cdc1aa805701120ab43e745cd8992131c26685670de2146c11880970343068407b454b87ca1902115cc6d19ea30b423c856b08ca047c61c847b02fe09f46278c65084618e4255823f1bd2361c4f983831ab618d40b888490e7e1ea467e82f1096212cc33984d908961f443ba8d130e82342c21a822b0b0e1bbc5ef444b847e37a46c389f30706356c3bc8d691afe1a8432d8df11c0217cc19b85d11bba095c225423d84b2104a0e5c83905c214dc241882d16ba15ac232863509da24ec380881b0ae21bbc621817117be072c42487ca826705bc302842d0b9a0d1c075809f0a96040c07b802f026600e411e86690d2e27fa359c9f310b2047435a86550a9222041de449193ea2164248816f0cae164413f46978b3a195a241c08b010a217a0bdc17b13c50efe4d483be82f720e40bd83a913c905ee4f2845902f50f5e21680ea875327d44f98859101d05ee67a8b6d022a119408f800b02322f7c2e78c3b08f6129c24b8c430a6e25544f589f30706356c41c89f50c6a0ea43a3874f0ea21cfc38f817b18da18e43d48cfd05e2346425484b109660f5c2158987137e27041138949083208a436981170c02145417780f10aad0f5e4fa8b5d18da361c4f988591c6a09fc6eb867319ea04542e787470e7e1ea467e827d185a361c4f988590706356c6f4823f09b235143838d691afe1a8432d8df11c0217cc19b85d11bba095c6bd8d651a9e1dd43a084350b0e2e145c1867b0d6604dc15a885f044e021413c83d70ae10ea65b6811508ca047c08c8bdf0b9e30ec2538c430a6e25544f5883913ea27cc0b781cb085616a403e84bd091e120c2448507032a20dc416828d0f020b24403407f88661c4c1af807f04b10af63a3874f0422000403e82bd04521b4c2a1885f08a61804032848f0912155c08682a306e20ab213fc69713e9072e4f9883913ea216411f8de909ee375c67a8465023e002c2e78c3b08f6125c6c383831ab638d431a83b105c226c44d489a31276247c49086b5185a1cfc13e817b18da18c428a839d0c721ea45fa879519fa0c0c26a82f1095612c4259867309b2218c67a87750fa21d0468984351a1609fc0e585c90751218e3bc8d691afe1a8432d8df11c0217cc19b85d11bba095c6bd8d651a9e3512430c9ff0de20a0c11b423b812208ea0c3c5a70532061a42fc16f097d215e07b81a306af015c1ab4853844e1b6a351c5f3066e17466f4823f0ba106ae0d586a2906f065441b484f855209c40ad84a4909b0ca419680ea8a5b084c29648498b9e17dc3ed45e982ca195a1a1c21501190b8e0a082e286670ccc1a18d1f0bd1014e04b8052908f0c9435e8534908b0a34072484193d6168c0b782528c5327ac2d186288e3b1e0438e83fa907f083c4f54665986a19943d445cf86fe1f6c2e7840a879f064c109816b079d20f611383ba9077059426684bc906b098c41a425b93d605bc12d81d700ae0ab241cc4610b7e0c4c29b883b0e2a20e4283483b93d616fc10785810bb120e64f5853709060d42382c2c10e0a)) (q (ReplayFast.packedGroup 6 0x19d41148c6d0e9e187c62189eb0eda2d744f186710cf21ad44f983831ab605bc0c3823f1bd209f4616856b08ca047c61c8c4f18ca11e423d8423030a361c71a89f50a6e2554150871f0832342c4a482270c921eec42f842b017e131c26584cd04fe2db42cb85711bae05c4424873f0f521ac468b84a90bf212c4259867309b2012c397861917be056c2c380bb078610d4384874117ea065c3bc8d691afe1a8432d8df11c0217cc19b85d11bba095c6bd8d651aa205f42e4875b00d9012e28684ed090a1c4c419403193d603544fa816f030e278c025867914f6032c35a81fd05c20a342c88657006214342768713053500c606a89f513e6216435a83af009218640ad85370a0e16e439782e108560b6c113816f0b22195c53d89e303fa1dfc3c3828d0ef619d43388249030e032c20c86d3055200c404d8105083619a410d80eb01d210b404b815d0c7e076a018c16f0cae13242a7822b017a146c164820d0112017401886ff085a05d2025c6790cea032c12e808d01aa27d41148001106e012c02489e313d602443a7861f0422061c0b7804d061e0a2c29b850308321c4c113856710bd023606a89f504ba01244f186750452000441b82110cf2032c046811b13c627ac29b8209030e0a0c14581ef13d605bc1258433017a159c2c88193097d0c3e4f5816f030e278c29b8389061e099c20d84270bae02f42b384a30b2209fa187c3890056099415682b505b212fa12ec0cb01aa0124416828d13d6061c0b7820904ba0124065882d051a03544f9820902de061c4fa885908660f641f6830f01aa27d44f981950a6e0b2400080810da610ac36c430f93ea13dc27886b505c21dec2c881250b8d097612e819501aa27d44f985370592000404086d308561b6212ec9e30cf2032c4fa85030d6a103c38982e1084e164405e424993ea1adc122c4e9075d090e0968668841305bc0c3819513c614dc1888837059202440468389048609241a4802b0836109c05e41ef93c6140c1af40d593c627941878371048a084423085370b7e141c06a8747074a27aa06ac53708c20dc42df85070a1a255c10483a307160e341c78245042216044f5822b01e6096407d871304ba03540f785751436168443043a586a2168c240841684bb1d3c3a889910e321c7c12e43a38b02091410884610b7e0eb42b989831326264405f89ea86e311842df8715048a08442c085d913d50dbe16982a2848b2794122830f865a27ca122c9e313ca09143c0882c848b0124230830f048a14dc2df836f0a0e0f3c155883f04b20dc40d880330cce0d444f543718b0216fc23085d913d50916122878110590916122837087270b6426242458b0216fc06587130a6e11841b785070a1a0824122856513d6061c378839106a1091623085bf048a27aa1c8c48505450dc62df858108c20dc410789ea86e317644f5436f88c216fc38a8581107e17644f5432d90aa203a195c16f13d50ca61d783b304221aba171c9e3050e1b7a16ec26b0965028608a85cf0f022d74616873f0b0e1ea421a8cfd0e820bc419a87070fa235a46a78d7f0d75019e050806685a70ab41b486f082831e1c0a042cf8b9214cc07c42c38096094a15ec56b0b9d0a76146854a8537132c24084850b990a4e0b78b85170619ec09c8137056a1a5a0d3c9b1034d0a4637c840884bb1eb4429840681ab14dc18987150a0e1434104838b0b020464115820f03de15dc2d081b104b201740188713085a1bc428d85d710c2043c06a867c80930c4c0244053855a014c07b422b84161ce20f9c3a514f60e8a09ac2ad026a1bc20e5c16f0cad012602489e28327089c0304089906e03cc02e81d680ff07cc07b407980ae0a4a026c29104b901264f28459107227d402489f30b7a16e40448463065a0ca44f5816f10b214dc16082c90e7203cc12c80fd012221140c9883913ea27cc0248089105e0b0423189eb05921ce407980fd065a0ca412c8091108a20b43a781330a6e165c4bd8835009a104c0258079044e01fa0c9c193039602fa0c9c4bd024a19a4426417b844e0fca0a0c8ef077d04be097813501ed02f625e81250acd01fe3a7871f083208a4369884680f3120c42f8857091e099433682dd01790136048816f04960fb4161811b00c2089c42f8659091e0924151404988b220e44f583a9011227d4231832d06520cac29b85e5032601fc160870504b203f4208840f009a01241258437108a20b43a3874f0e3e050424784c70992122403c89ff051608ca0a0c82d0e9e05bc42f8657044e164420c80610da6150c34885fa811305ec27e8088826719e447e8132811302244f14133853a1ae2044c08913c9045e4fa87470d51022641c89f513e6216440789550111041e30b854281a30b8c167408993d6041c108883913ea1d1c0bd89f30b7a16e429b848302de034421585a900fa20ec25e8125091e132424486690ace0a8c219841b04ca022416783cd05a6230414d83d281a327ac0b78537020e20e44fa875113e605ec42c80d1045620e44fa89f302f627ac08382110e8e1ce46c38537092204cc6a2897f0b2e08fc2418de918da33d413e8c2d08f2310c23e817f0ea21d3c6eb85bd0b720e0c6ad8e3509da1c7c3808b5d057a25242b8856b04b2119408f8c39189e31942118639022e0a1c5ef85cf0e7e1ea467e82f11a321c1c2548d690962) (q (ReplayFast.packedGroup 6 0x20b44f64349884227d21a0c85b087d0cce00d801700fd0cb6010801d00fd0c9e22d83508623044c12942ab851a00aa0ddc4a5055606ea187c6e313d90c364aa89408487244c12142f986aa00a41a542f58e3a27b20cfc6cb033d0bc629f8944848317b4120406980d20962039c1df004e01ca16bc74513d90b0e4b4864485771b5435f856e857337fc71a872c856f130c51b84be856703d438f86d30a69098e08985fb13c9054e1318152855718bc2ed412d8cd21f7409682b485372154407412593d6083c092402783be009c0914293873e2a041ce429193ce0a1c0ab80bb147206ca145ca3903b10a0612c861101e509de489876884bb1ccc4f5425b85b60ada124c2d90db509166b584d10ce61364270810908aa11447008df10cb61a843ff8d808487253c49f424197e627a44f38bdf07361f22115c9ef0a5e0b6c1a5407b80f603da104c2b905ad076e07b82c703b5080e22382f883f7065c3d441f7823a255436341ef81ee0ad42f441e184c609941b9837506f603da0ebc3630de1070e14082388373055c15d406d80da27d20b1c9e70a22055c0f2818d02c506de15a80f7055a1d320d0c2bf0a01065e2b5846517fa1f6c186419388a217ca0c3c9e703d200ec0db406793d60b24156806682eb310c31d41638372279a0aec0910095051e338839c820f33d440a40e184220e2206fc9e70482037c37c86fa81bf279c120829081ab0db41e340bd8852278a03fcc071812080c4f3839b13d207ec03f40bb81be279a050c9e7050e038204dcde909bd022611384b881031c7c2d280f4800f0c4c003406d8b460782003c0d513ea001c3c0806d0f2501ee15a82d9098501b64f280d513ea001c4f988590d6a1a9a026c155099a1282024c9f5135a0912003c00713c900c641a8052800f278c22c89eb13e605bc0c3803101aa27d429b808d000e0134108874f0ea201242d489bf138210ac05e8227020a14544aa84190e3e050411485431402180435e885106b6155a024c0d513ea01343a8874f0422001c046845913d627cc42c8187045600c4024853700da03544fa804d0ea21d3c1088007011a27ac018845913e621640b781870456012429b8509026601ec284821108b214dc0008311010208a442f845309961204242836f06a901ee12c8089044e0b6413c88c100f613042ce80d513ea1d443a7853709da1c7c20c87190e261424278851b0ed5022642f84cb0902121415182ad05a60d5a036c27f0946131c26480bb0136106c33489550e3e01b41138279083223041148623079a18041b5855680db1d443a7871f12aa106c0368001054209641aa836b06b60f5c2ab407b8992120424280bb0546106c1698135079901b60838228809b00c44f5839d0f1e044c06a89f508b227cc0b7822b009214dc155804d0b5210ac331865705b601ec044820d04b501364f58c6d006203544fa8c2d105a15ac232811f18720e743c78bf517fa2124253842318861cfc3d486b104fa11e423e818508b227cc42c84f71bae0aac089808d030e01241db83b1028e268c02684a30e02132c0ae804901aa27d422c89eb13e621641d8827d18da00c4621808d000e0e7441684f71bae2d742b5878f17ea11945fe88490e7e1ea4616811f1872129c23c847d0846061435889a3009a1cbc5ef84a30996051c380857109920edc49d878705561e543c681130706356c0c3823f1bd238d429b807b02c6019402b81c305ea2db46038097060233fc6a282f11a321c1c2548d6904d613446bf818309b21e7c26a85351b0e01b435980a1144a240c1598cf5064e0d7409680e280db140c636840f084a375c13e8c2d022a119408f8c39189e31942118cf50c72361c23c847d030a116411f8de9031a13c45ef84a30b9e132c6a2873f0ae21ea42c38cfd086a0bc468c87410e0e12a43ba8d6904d6353c2688d7f1aca19cc350806c82c727cc39b890308a61aca0aec1d70eee015c02e82f500a6025c164831107c20ff412180e880f706540b78459045612bc16d8259059202241618208809b1e1c3ca878d08b227cc1c18d5b030e08fc6f480d51c6a143c288850919ea2f7c149832d09aa33f46c384ab05e22db42588d450e620282003c08d01aa27d44f5845913e621640b78187009214dc1258433000e084405e85910b3a02ec42f822700c2046c02685d704fe128a003c433011a27ac06a89f508b227cc42c81870062012429b839d00f6044c02b805d0682217c21584c70ace0ad41db86f1050609dc096829b0592001c18881c307da1dda03dc04908b227ac115807b07de0c4412c407b82de00c429b839d02261e3c36b81d703b227ac636803101aa310c5b6811508ca0e743c78bf517fa212439f87a9055610cc22c8187009208241f883ed07b2361c6a2827d185a0454232811f1872313c63284230d622f7c5ae847908fa06144fa845913e621641c18d5b047e37a471a853709e213dc6eb84a300ea132c2b88587086a1d0467f82f11a321c1c2548d6904d613446bf86730d42136432d8df11c0217cc19b85d11bba095c6bd8d651a9e0ccc379842b0b820edc0a38619126e171c0ad81f700f60f5c1e240bb898e132c26685670de2146c14182770341023628685b90516058a036cd7b09b2196c12b8df11bba3804351403188b200c2025c1570c9900c64f28049019600c410880d513ea) (ReplayFast.packedGroup 6 0x1d3c38f89e30b4a361c13e8c430422382433d80970bfe1d2c5ef80e106fe264435a8c351c6a2dbc62583af0e161d0467f87751a8a119419a855704d61342035c7510e9e1c7c0ad806b0b2e1d443a7871f13e221644f180cb05c602d449f86b513c9056e4f385950d6a279205ac80d1026180a035c7510e9e1c7c3b089e3067e032c3a389eb042202d4143804109d20b8c2908157006208e41638225093a11d404985950fde01ac05d40b58e8e08443a8874f0e3e1d844f588350eda279c2ca8955077211d405a83c102b6043c132862a8b533824268456397e6158a122cde904890d363c4855f0eba344a19fc9e30b5227a43a8874f069a27bc19f86b513c90d363a8874f0e3e1db43b789e50bf61ad414b833f01c216541cb895713ce14fc01d815703661c344f880450832089c086c10d149e0d322d4c7510e9e278c4f286750b7200ec2d489e68b731dbc3b689e313ca17ec33a825c8b531c7c1dc425d8ea21d3c38f83b9052e255c148402d805a008c0ec413f855a097408d813e8b4b19e44f245a189a2116c71a40e1850e16544f34085873a021414980e08b37047427a45938072078a19cc265056a0ce22c4c5890f45102e22c84a286ff0dfc3ed840b0d5a0c0a268cd4513e2353c6b584d10135048e09189e88b0f089c1ea45858fb617dc08a457b8f8217dc1d7446d88da0b6c2f545778a5e0ada1bcc9f30ca60de21b6c95d0b09075e0eb836d05590b4e21184a883af075c169457587fa129a030c9f312060182252cc410f8109ce4ff86f104e512862528a49094115ae4f58c4304fa15a66258822822b04543ed840b0d5a1e722b1c53517fa102c2448be10f3912561c787c317c20e6c24a8bde890b11e4242454387a60ff423d84a70a8505c629a81708abf34bc38345579a5e1de2258cd2f0961152e696877888971ac422544658d62346221ac639089510c663187a88287050c61c4401828630ea005c1430015047e08f8c3887fb047c61d43d3823e002a1d4c3a908610ebe1d48434871f0ea461b437f8ad60dfa15dc56b08c9045608a837e80e701cc4f5409d813a0ff2055c0ab07a50606369838e80cf005c0334173830205ca140c20b0801062622d828082d706240b54169923a0aea062c20b02d1021606583ae80fb021403e40b7818a02da29dc12117ea050c29d452597ea050c090852518da049c29d84228a93165c2e0448588f612122a2c7d709e9150e2118126890b121409342e992d20ba229dcc3b094d14de4f58c4304fa11f2204c40913d114d608a8464868b244c1a2452d93d6310c13e842e8a530b6c0864525801630ec23d451388b2118a1f8c5970b020bf21a9c85913e50a66146835682d705ac1a94247848e27ca02ac12d13d227ac14c816f07e2015415a440f8dfa279a1dbc5110a72141a183c425060e103a08cc119076d127e38f859488d311a432544138826157c20742a38aba158c20641bb802600343e3815c80ef01dc151408b811606ea0a6c5390299080e101824c8117022c24f450d82b6027c3a986408a03044c1ce44fd8dca178a279c27d0e8112560f689e8874312541d087d088771f443c8875d087513b616d86da89d3278c04882e282a30a1c0a844df93da1d3c1ac44c58422032c1ac44af93ce257430083c08957032c1ce426984d227aa145c53f0a621f5208bc9f510b2045a091c28b024512a668589ef089612b43cd863889230b1c07b436586ca075a247c75109e512264f48bf3073610fa242c4a7084511ce3c087eb13cd09061208434810f0be407b407393d20d440ea808700e5118e16c84cb056d1136239852c889712a4255875d1a2d0b7e16f89e4860715ac18144478b6e16ec4ff43958c7212b468b826b072910fe5fe87da817f1cec05f42bb8146029c055874f05750f864f8827511e20f82213c42710210ce619c82ac885f313c632442d93de34241bb87e6881325a420444298e3e1d821ebcc2d04fa10ba039c9eb02de009c314884100b201ca0b4c1690a5101e64f781a30a7a01e41eb42438e3e090a210c9ef1a1602cc256426d84da27921f6c3ed13e9105e0aa86f488131a6c4f4422390e615220afc921023a088c2a441498292057a200c14f0c6508764f387810439026e4f98d5b070635946bf8d7b0d42095c179809a816f035c05b40f1880203c41ea41b9858206e2203c525098e0ada031c0750e91015602a806304a90ff604f873507550fc64f4853b02de1b420e3c2110e8e071a1f6c91307d90a5614a89f280e701cc0b280f687db26bc1ad43e7823a27d20a6c0f3073205321f0c3e7013e03921ebc60701ed0f4e23b8592827f1abc1dd40d18f8a094a03ec07d01a204fa1e7c7e908990f1e3d98824877f18d440c43b9823a16521dbc00713cd0ebe146841e875b05bc01342418ad609021d4c5870c12279a11ac70114920132056c0af015a08d44f243a584fa27aa1d1c6c9126624c21c7c0f50c261512067c0cf13d9050e0a18c07023e18f45f08bdf147a3022033c01300cd07de3eb81f68503083c2b441978502278a0c0c181032d07ee0c081fa86eb21543cf437393da1e340a34371905e27b21b7c81f13c50dae23983ce86c71b7c4f1435f8c8e27c21aec59b13d90d6e4fa83b9152e0eba149c29313d90bf64ce89f484b70bf412d414192be05020f9c1f313c90c5618a851286af))))) (q (q (q (ReplayFast.packedGroup 6 0x35120decbe106fd05364f589e506e20d22039cd0913de356c00789eb02de116c2d1854f047e37a44f989f113ca0d041c18d871bae0b3467a87d706ee0b544f38be1051e18f4636814d1c120bec42e838d071620046a2818b01f60bd41ca8e370e8e159408e859b0ca206f417580cf06ae254c1a880730efa086c26481050a350bee0c489ea85eb2f841bf414d93ce168c22d81cb0a460c7418d84cb02990b564f589e506e20d22166c4fb13ca0dc41a489ea85171e0c4a9868e832738dc67a8d871bae27bc68483770e422074259867309b2064c7008df10cb61a846bf8d690c0e35120d5c53d0b4105c621e86b509e9026e0b887da80db1e3c5fa400f93e627c40d5800f07da026c18a853d129e27ac238850b13ca0d0416682d514b624fc3b08475051601b216ac00f13e60fb44f8809b0a7a27ac4f28341059a1d844f983ed013627ac0d5831508e2142c2d182d4859b1f9438f82cd0d8a0c9a090c1131005026e5ae89f313e20e0c0d581ed001e0fb470489ef1a120f3c4f585a302de31b44f2834112062db4621809b13e227bc4f589e513e6003c1e78341091a0fb204dccf5129e0a6c3eb83770b8224fc2a08d870bf6169471b847517ea19d430a84530cc60f4417a8be10a4a048429d88430ad60f04256851f0e4233f417d8d5b103a10b408383350966026a246c9ef1206253c3eb893f0b4a11d448b86150342202c1e843278f6e253c4dd85eb064d11fe13584b488e311c427641ab93e627c40d589eb13e60fb44f889bb08fe14f44f386cd064e133c1b641ab922e24544f386cd0f0212bc0d589e488ff003c4f589ef13ce0d141a4446199ea1812007c9f3001e16fc1f64219862a13f20a6c8010299003e00783ed13e5003e23089eb0a620c9c00782190e2a121c2f24219841e1232007c5310b4605bc10c831d063612340d8847f001d123629883270b4612342b946098b2220f415b44ff99fa10b46a742f5860627945f0845305e913f627f84ed01e50b5616a89f487ab015c29b811305250f464f783d107aa089c27e45eb899e24c20a6c45913ce06340b7850b0bb205342f587f28c0f33d44f78d0906ee1e2a302ccfd08590a9648a82a48517116c145848d06a117ee4b487d48bdb16042fd81da892734244f7818f0bd911fe23f8492874333fc68983a08c03160411a45fb8b021c02158c3770d1509a662c826918ad02c6010801f015902be05780b1056117e600b8019015917ce4f881ad0bc517b61bb878887db27d43a383ec866b33d436783350aad082610480f681bb037420245eb811e0792279c3030f8213ca2f4c7171289178e321885b0c41176e032853f0e2e048a2ebc1b103110b5640082d48b9f10ec6a7458597fa16122e6c74713e90f0662183c113d5171e18a8800872b15d42a18423072915ae3e1856a8b831f5c3b045bd9a8e1e222dcc7d10aad069e4f88859034d16a606583fa8b4b253c166893e8b4320ec03d4489831e12221a6ccfd069915a630a81aa87831f0c1e0455f8f8610e22a3cc350ad114de0b7853d0245144e1b889f4869b11941a640b78fa602da273c95705d502864f380f30a72028216fc78f05bd102e15a840a89a30d4c4cf438193d21c9c1c0444593d6310c13e844489131e242fa855e88df09f433243c198960cfe13e870a84bb067468587a0848b14bc289409b9ad2354404d4225870635746b241a7834e27c2029c01f003a005c146878100a6278a0dfc67b00fd05ae14381570a2205760c681be828b27bc4f982a113e1003e007850b0289056e67f8334816f1ebc27340b393ca186c05b82de815b02cc337406b8a8e0a8a002c00513e500d61bf848917c10016636874713d609f46168c430ea21d3c38f815b048a30d4625870b044a1d0400287c107822fd45f980350b2a255412f84750a82118c4f7403593d6278c3a8874f0e3e1d1c6168c6d04fa310c1228c3518961c2c1128741000a1f041e08bf302de056c00f833f056a1db43b7821113ce05ac4f289f10bf61ad433a8859000210641cb825d044e14fc01a84bb01e616441f8815c800b31b43a389eb04fa310c6168b5d0ea21d3c38f8245186a312c38582250e820aec08f852d084601ac67a8cfd08ca0cfc0ad801f000a008423c8537030a10d42d28d870eda1dbc704846f0ea21d3c38f8747185a310c2ca839b0a66172435a89e901f22dbc0f680ad093911be4f38be103da27c46a289e904d611bc05682b5075e2dbc2fd86b508320a841cb822713de342c29f80b31a260adc3c487d10b4112765ef83ae848b0dfc5f089e50d6a1652112c15b003e1d1c61682bb023e14b423c853718da108c0c2806b19ea10d43a8874f0e3e0cfc2d28d87056a089471a899108b616042d7893e844b33f423283350eea12c42ab85a882b71d1c61682bb023e14b423c853718da108c0c2806b19ea10d43a8874f0e3e1d846eb89e3067e16946c389eb04fa310c1088e0902b6138c07b807f106a35142c0826b1c6a091461a8c4b0e1633f4112815b0e8e27ac3a8874f0e3e0cfc07b815513c6084441a85970b0227c442c81b7055a0f045fa8bf303920ca435a89e4844b119422282248783279418186b50b2a2f82122c2bb06fe2f7c5f081530911089619a87750abe353c122415b867e27ac3a38c2d16ba0aec08f852d08f214dc6368423030a01ac67a84350ea2) (ReplayFast.packedGroup 6 0x9a4385404f863a065402744bd93da0d6435a82c2896f0dfc2ad87a7185a12dc181438f93ce0a1c01d838f01d512ee4f38517008206ca05dc9e70a2202ea25bc00f17e502d605a82e283771aac2f640778b0206ea038c07100ed003e00789ec843727b43a3811d061e086c32842e593da1e3c17240c381860eea1eac7b907a912d6067875d0f110f562dc879b07a90fee1ff85f507f512ce3fa8d5b1ac912c627a891f0c61122e16e848a895f1ee4216879b0f69129635a815e87330b743c48398892b059c041449183a608fc22443e1835a0f82232c5d5081d04ae2ee812a88130b741a683998ce60f2c3508de9047e0c9a19bc9e90e4e177a129c11108110896350844308c9024e3ce833e811714440ab808b0b3d01ee335807a810f024c0434199833208941294149873214e40a441d59a12063c246417789ba10fc0ea817703a60cdc11f8dfe85bf1b7416f400b8286002a200c401001510c62288400867f157c19f84a508610bb62d986a10fda19cc17640b393ca240c059448b8796122a246c9ef06ee0ffa23ecd0913de1ee423e44658d021192245c6730d420c9a216c15b0b9d0fb61f6857d08590c9e3a18281064d0d3e684834e864f075c2248326891306740be8440890325a406b44619b0e1a846ad846088cb1d0c2d982ed9bfe1374176846488fb0ddc2dc447b86ee1ed223cc7950b31119619e82f7021111863a18d6508921a0417b85b302ee37fc19e445785ee0cf40bb44559bfe0cda0e3c903048d05ce3f684dd038e04240d4823f089105660b9817519fe056214cc2bb053200d2228c5630a6a16120eace0303a909be701826e85db380c17643379c060cda227ce0103a906f670081bc88933804176443f9bbe37b221dcddd089110e667f8464867b382419e41c79c12071a0ebce0903ad0bde70482f6849b2074126442d89620932135c26b04990ffe40e84b287f712c425943ed896212d21bec7c306f90f5621d855687a71f446a843d1851a0fea085c28d021505f60be82b08013241c004410d821a27ba033c01f00cd011e04d8bf5065e125402389e8879f0614147437b890a0a3a023c4390bee011a0fcc52b06f607e21e0c53d085502c612580788137026c01a40af8f120d3405880af0cba0f021e3c7e5127d0e163ff825280bf055c2c0805f070a139217dc20105f609e20dfcc2d13d6310c13e81bf0e810eae21984370acd0ea600b801900f104fe09f89ea83f3131c28c81f8874b143c2054393856a0e4c07b43a1985a2f7c02383a50e15070e13081c2870b12440aa838509410e5625d8a5f09710e3e01781b281531efc054434f869e353a1c5c1cd078e03e215cce01057109466ef82508563342415889ee86cb27a44f7876713c9066e0cd874306c900d615d803486cb38046ee8ded05730a0415c4009938200221a7c3a108c10cd616d84be864f074c084431b8846063a17dc5910ba5058607581610b150bd61138080825704ac07c429985320dfa176ce0908a10b7e7008336837f1f040df857a848f27cc45d8246801f27cc00789f10536279216ac9f5137e045a166c5810b5d0a662fb843e8527255c2a0409b822a17dc04d42579bba095a147cd0913de0ddc256428599ea13fa0cdcd7b033509461288df28503196c26d42578cb637ca129cd6b1b0109366b484b6849311e423e421787a611ea005c00b08f5079623c847a83af38d427041d59c6a115a0e9ce3508a9071e71b84e0837b38dc22b41a99c6e11520c9c09f075502ce05989e8813b029c04e41718bc627c20a6c2df13c9048e29b89e881570d940eb40a9815202aa033c00d00cd034606889ea808f011c1d440f188be0a02067c4890925011e1bf838e801f27944f5800f019e011c4f889f50e8e27cc42c86a706821fc435a837105a20f544f3404793d6033c29e816f13ca003c4fa89f306e2279c18a89f1022e216435387cd008e164421586b505b60a4c1648120819f003c4fa89e513e227cc08b885903a61a9c1a089eb0f9a164448f80f113de15a435a82bf13e627044df89ef12061d1c1ff8357019e1e0c215821f0b0d03c64f789f306820afc49c86f3044e1d62041c6090981011e4fa89f310b2011a039c4c10a921282023c9f3022e1f342c881aa801f27ac0b7845b0b46153c4f2800f097a11c412484c900e6279c14782170b8e0c5410c82590a16023c0d581e500ae00ec07885bb025a020c1b484470a360a14023825281e3142c4f382170b46116c0e3834f0902122c14c81b2808f011c076407393d627941b88348801f356c4f5816f0b46003c11f845b1bd227cc4f889e506820e0c4f78d09120601cc06480cb18da2db429a80f113d627941b8834881e3279c5f082171002045412c83fd094e150c211814d0b7e100c21e82931c12044c3ca878d0fae0ddc25680f113de1f5c481816f08b6148416082ed0f2e089c42583d10bb606a2078c1930e8e158406786370622075409187830236089c032820101e20cea0a6c9e713d60324400818880e734244f78d5b001e08fc6f489f313e227941c18d871bae01cc2df8e0918da05344f38be103da18f40b8814d09f505c667a87d706ee06f41fe84a70a86108c256872103262074259867302e213645fa8303078233f4216854b1ad235fc350865b1be23804228826f0212093422785d11bba095c6bd8d651a9e)) (q (ReplayFast.packedGroup 6 0x247c490863113c9003610c81db13c6070c27d858101c2029421282a3001a03fc00889e3038613ec4f2863112aa0a5a006c05d001a02441c68343038208dc02c855300560784099405d8022278c052806f036200dc10c8425038613ec0ed85590dda065c04b809f01f627cc209824b054627b44f8817504061e1c3bf89e5094a07844f7883b0a7a068c02e8699021a07440e78625044e198417d420386ae27920cbc0e1032d01be10c81db0b0201bc00889e313da070c27d89f102ea027c4f2835906ae1ad43c3877f040627ca037c0e100de02944f1842504320a8c0cb802b00b608220edc0a513c610942b282150425070e00881db013e070c4f689e913e205d44f2835906ae1ad43c3877f040627ca109c2130ac21e9210cc0cb06b22792101c30d0c4a1fec3fc866107ed0786008825e83b700444f481e103b616040708565071a08cc0a7819683c3078418b82ff061627bc49084b113c9078622d81db03860294008858101c2278c21289eb041e168c0c48233046e16dc2dd814f04ca078412c823d0406244c4a883450932126c17889ef066200f403d420388b603844f1842501d3098413380e90056025428e833883b7070c00889e903b6097c4f741db8dda096a0e1c0e113ce06744f489e70022278c03b81c3062e0bfc30789ef01fe12c44f241c393d2017c4f5419d8f6216b202fc01113c606744f380e102ae1484144858113e205d410781c308b60efc27284a100be0c94263870d03b600444f184250ff6204c1c7893f13ca032c02741db8c0626042a289ef03c610dc2198272833b00444f189e70b0205d44f5820f0096027c0ce8760818b031410c419d8ff60aba0bac35313e103864f68011051a27941ab89910ea21d3c4f1871f01c105166ad83830f55029605289f0826706ac4f7412993ce00ec1484119884a0582052c0a513c9033603b844d01e502f6220819d0179029605289ec817b0a04128843b089237fc17b833d021102a607b81db0526198a052c29b13e5004600889ea812726b448984d081171144636870b1886156a040c9e313ce0a1c04540518de20e22008c5bf00220c4c23580510a2217c4388818880a327944f38371010227940528050810302044f68de9047e16fc0088d4513e20c4c235811913ca2d744f4858113c6083c41a852f08c615c40998d8704fa260c4d68dd713e60e0c6ad8c6d16da2f7c08a853507fa30b4253842313ce024c5f989e9073605d421c84b507961a843a189e5090a112c16e82f309b212f468584af1aca1a042d98dff08aa09bc0848203033a1104621817c810327b40288de9047e16fc0088d5b1a8a27cc4f8838318da2db45ef81150a6a0ff461684a7084612144f3831308d60464049844b05ba27945ae8bf313d20e6c2c089e3041e20d429784630ae205d421c84b50796168c2d581331b0e1a8417984d90cea19c4065878f0d8209f41da828d00a6124405684bd0d6a342c26884af188635940be868108821fb40ce843f1bfe11541378109040604a46eb8cf50f6e09c43168081113e1c6a052c9ed0cea08a43b6898b132216fc00889e70626083c2c0846b0b4616ac4f189f1023227a409980cb0e261b044f9852f014a0404132810f01521eec2ea840e815327b433a84190451029604689e713e60c4c03d80a90832089c3dd840705f2092c21b85b50dee1192028c9ed13ca0044189846b0b7e27c408c89e90f1e01444c1839c80a3051400889ed13ca0c4c23585bf13e204644f484df0b7e00444f8831313da11ac08c89e513d20d6423585a3041e16fc2d583d907c602f4008831313ce278c2c089ed13ca27c408c89e90f1e107c4aa828d009e1b044f989830ea20b9405280a90f5a189c30180cd04ea143414e88bb029e17540d883c5008603b4028849085cb279c4f489ed0ea213844f2414580220c4c2df846b0a5e279c4f18581041e27b44f289f1023227a43c7841f12aa1e1c146804f0a2a168c2d589f30d8212441ac84df06da0b0c3a882290e3e10644a482270cc20be41f7802b0f5a1c6a028c0510b2504ce4f989ed0a4a0b9428d87510265013e4c88358802300444f289ed13d227bc027874f097a0dac4f181450dda0e340504145841e168c23585bf0b55013e4f7801113d2279430d89ed13e6240c0a2878f009e1b4c3ec836486d727bc00889e913ca186c4f6878f01fe052c4f3845313e6013e4f289ed13de240c0a280158da60e9c07a40118b7e013c00880150bad013e1b585bf009e00342eb404f801e278c107816f0a62168c23585bf106e13ac0798507009e072c33182ad0b020e42292c9e50cf227b2291c22913e9067e221819e86eb27b41ba451b8e9e0d621bac9e50cf227cc1ba89f08323064401944ff84ca025c27f451996ba0cba027c0c9009d061e143818d030d145e23680f28a1f2f8425b40bb89b6060402180ba89ff0e24118859704220ec2276c00f185a2db4228855b03290db63f285ee84e326b4361827106da116c267869e89c31c7c26dc55103010c364aa830d0b62198431044699bae37a411f846086cb27a44f7896906c90c8e08d89eb0b46034218fc60f06460c7c234407180e205542504491848a00c2134c9eb04fa310c6168535023e14b4134400f801e278a049c11513d22fcc1cd8092863b0a340fe4269822a151a0ebc7ed09ba075c2488108832b) (q (ReplayFast.packedGroup 6 0x116c4f7846313c600c40238d5b1a8a005c2fc80391bae168c3358571047e27cc1c18de9185a342c67a8c6d1b0e2f7c31e8b5d023e1214253842108460b7439086730f1213641e584690f6a172c1d08b6c809f00444f683b5000a107a023cd45014a16ec01c8dd7004a16040068011005e0e5c29f845b13de118c2d1866b047e27cc1c18de9041e30b46858cf518da361c4f1828d0062005c19985f9008e260c4be89a913460aec08f821702fe108402789ed06b219c400882d10b7616dc012858108b600bc4f9839712c6259c29f83530b46083c4f789e312aa1dfc37c82970cc2041447b83e9098612e426381110dee15ba027c9e717c201dc1bf80c5094e2fcc21183030e420cfc3c485cb08fe1ed4339819909b21a843a1844905ee042419e8dff0b661a046ad8d64808f00942c0800d002202944f6802f072e14fc22d89ef08c6083c4f1828d006217e419980170072375c2d1866b047e27cc4b1896706a609f46168d0b19ea31b46c38c43049205fc210804713ce25540a0877f052e0f1c33082290c4208641ac899f013e14343388237005615bc13084270d3d011e621828d1a8a27b422d83831bd2083c13e8c2d18da278c03b85ad018a027c5f98621028622e445e852d0df2108c5f0872106fe12dc18180af0e16111423f84af0f3219cc0cc8224807300942c0801113da00bc1cb853f08b627bc23189f306a6083c4f189ad129e0a943db83c705ae08a41f5828d043218c4138803102d2279c001803b07c100be4f686b5009d00964f9800f002227944f6802513e227a421e86b50e8e0c3c277828b06a60e5c1ab86610ead00964f289ef13da1d1c00789e9043200e40178025044e10644f84025802227b400789e908b6000421e86b5072e14fc3a383570432278c01289ea805f27b4008800f13d210f435a802f014a00444f68747001e27a431880ff087a19c4168856d0d6a0e5c4b1853f0f1e0d741ab821913de278c18b877300d627cc4f585a300aa003c4f4801113da10f435a839712c6259c29f87470f1e0d74338835705a20c3c16d804680ab015403d800313e2069c1a988ed043500be49f895713d6168c4f9801113da003c4f4845b0e8e18c407f837113c610f435a839712c6259c29f83570f1e0d7433882d104320c3c4f78059051a279c4f689e30a4e0aac017803b045e06ca02cc07b00b20b6c0234039814a154c2ac8410804b27bc4f684b902da016403d8527004a00e4086405993da0a341a384730a16015614689ed068e11cc0d8808f01e5011e25c89f102220d4c19d821b055223b41ef400d8022011c006899109f2011c4f68011001a26443a78751057e13d44f484fb13c5011e4f782ff13da00343a787511322004424f89ed001a27ac3a3821101c2278c4f384fb0b5a017c4f4400d81c2029400889e3084a27b4006800f13d20864023891305d21d84152830b13de1ff420982a3043a10dc4f28041051218c407389eb0d2604b42d185c2808f003400789e9014a27b44f18219084a27c42c0845b008e00344d88353001e27a410c801113c6097c0f380b513cd011e4f782ff13ca104c1b8878f086e279c162828902ae04b4250400d814a27b400889e3038613ec070842500b201740ed8413054600341a28061123e248402385530b6e16ec4f5816f0a9e279435a839d0a0a0c44314811b0de203a404e80950b060682023c011014a27b44f181c309f600341a2805900ba109420681db0b020a8c030855901c2016c038817513d605bc4f286b50fae114c28280a907720c8c0c9802a801b02944f1842500b2017415184130b02076c070805b001a070c4f889ef13e610cc29e8047012616441e089eb035620ec16c816f06a207e408c812509920154243844706cd011e4f180a513e2109415189ef13e60e0c29e8413086e16040ed80e100b62d746eb8071008e154c2db81ab00360464096835113d5011e05289ef1ab62db46168bf5028631b424284a7084612a4685823f1bd20a8c6c3801113c610342ac8d4503560b7400d83330ce615c426c8047065e06540678445079612bc2304061802213e202ec01113c6070c27d805d068a09dc03789ee80bb278c4f681c309f61f8c08989eb041e210408d85a30b0218dc02980c9018e119c4f289f11bae018403789ef00ba0ad40dd829f131202f2030cdd70022278c4f681c309f61f8c08989eb041e210408d816f0b46160431b8053106a0324063846713ca01644f881750152017436d8595044e262403080b1077502f6113806080df00444f189ed038613ec3f1811313d6083c420811b02de168c2c0863700a603240638467019600340708425035614f427e803d0da225543f2829701fe038c04e80f480bb006c5ae80a50022278c5b681c318da27b427d800d17ea16044f5820f106a15c419781bf007a0ccc3f181131082046c2d180c9018e119c0b7854f0c52310c27689e5019627c461680e1084a361c4f7805d0b6e16ec09a80e309f2114c04e811c80bb31b40a184a708461214225843908fa34243dc83ed0ce608fc13e85d71a8a27cc6ad844d069e0e0c6b28bdf033212cc34082b10179016600889e3038613ec070831704ee01641fc8403031227aa02cc9e3060a0c243e38581084a016c02c802b01220c7a02cc45b0c02160421285ed0c560c840a780e50122183a006c00d0616) (ReplayFast.packedGroup 6 0x25a43eb8555082a17cc3f8405393e21d544f685cd001e27a44f7811705aa014c4b487d701ce024c187821f082a01c40b8889b113e0f6a00ac01513c905161ff824d070616f20a0c3751b0d04fe26c87ed00ee03446eb82de82732f7c181413593d6310c23741338ab604c207fc0ff094e0c6c1cc40c5818a00e4027871e81ff121407f8377095904c6636870a825b082c110825906c504a61328230824b016402f83b0824714fc0b786d081c704c4071411d830e279a08cc48113d1039e477828a81a3039c068844e821b05844f14109801e06fa083c3fb091902fe2d180bf13e904162d1869c80fb0c640c8400d83ae00340b9404d87aa11f2010c4af069d00764f88021003a058c00380190d2a14c40b28459099a07bc25f8591009a003c61689eb02a62f7c31e811f0a5a007400c8155004206dc0f8845903de16742d38211106a163c09c827b188609242988165099a12fc1138d5b1bd227c40b1800713de138c6eb86950706351419689e516da240c1348115027e0614147855b039231b416e870b17ea124c5ae84f307960ac41a78183033e1104221819a809b01342cb83b0809b08d403e804c81ff129c24282d281eb220414a40ed8fae25544a040e781ce0422074cbf513d2003c616814281cf074c00681a881cb0a5c4fa40e1897a27d206bc47913e9034600681bc819b0f044fa4009801227d2062c27713e9030e2e089f4816f02dc4fa4005800a27d205ec34513e902d626f89f48163057c4fa40af848627d204ec09d13e902ae1dc89f48153098c4fa40a583ee27d204ac14113e9024e15089f4811f00341a44077849e27d203ac6b513e901c62b689f480df10644fa406b85ce27d2034c42b13e9018610089f480bf26fc4fa405d923e27d202dc98513e901664d189f480ab219c4fa4053938227d2027c75113e9011e48989f4807f24844fa40398e9e27d2017c7b5004900b63eb896913c60e5c0f581e71042279c27d8957102e203440982870082055c0d989f1005a255c4f189e70082055c14381b309f610942c085e10b5e0b1c4f280750f1e1d8c01f80f7012e0d1c3c2819c805b27d4490891f13e621644f289f313e225a406b87710302240c32a8247054d009e15d85750a5a00d408f800f185900960a289f2802314e42fe400d802231b40068cf5004a1f5c0138d09005a264449089eb04fa27945b6802f0962172c4f48bf50e16003c2288c2d1886156a017c02f004a0ddc3da8d44805f35144f5820f002200b4489823f1bae248448f89911bd2009c684800d004a1f5c1bb8cf5014a27b46368d8713ca2db425886d313d22fd41e8800f086230b424284a7095a108c3908607005e041c01c85ad03da027c02389eb002200943eb802d1242264425889e902de247c4f686d30b46263c2298501023a034408d848e808f2f843ce8444807327ac00880250fae00b44908991096227a40b7800f17ea168c23a8c6d13ce2f7c4aa879d0a822d7433181be805f27c46a283ed0332135c176402d88b60044012854513d21f5c4f5802f002200942a289e913d6083c3eb8595005900be1a882cd0bcd00b600789e713c6054c2ff84cb13c603dc2738128804f0044012802713d2151401789e4804f116c4f58011004a1f5c4f689e30db6089c4f989e51206009c00780770189009e4f384f908a6263c4c889890d6a0ee4061815e804b27ac4f289f113de00e44f48027004a015c01689e70246044c0274025804e00e44f4816f13de14f42d18025041e278c22d8581106a0e4c090804e805b00444f68955052e0d5c4c883c70451009e4f7803913d2168c012820f13c60a34016854d0aba011c052802d0b7616dc146800d19ea31b40128c2d00722fd4005817f028627a468589ef1b0e00444f1801700320ccc2fc80570842014c4f7803913d200b42ae854d051a00944f1805513da00444a78913078e1edc4d68003005a1574146803913d205bc4f7853d06a600944f1829713e611c41a8822907d60e8c13881ad0da60e1c38d850500561f84034802680ab279c0ab88090189014e6eb823f00a627bc29e820f062a113403b873d019a1634055852880a7279c5ef82bd1bd227cc25383831ab60c0c211833f0e42172c1fd85b90ce60f2c26c86a10e86112417b8109067a37fc2d986811aca1ed46a2404782de14f40188835003e0e4a016c28d001a33d46368025185a00e45fa800b02fe050c4f4816f13de14f41a98d0b002227b44f1804713ce2f7c4aa829705320c0c2538423086a1c8402983330bf20cfc2e585b907da016448989ad078e08a41f589f304e21b4c214850504461b44016809f00a9016600880a51b0e375c11f86731a8a27cc6ad87b507060f2c2598d6505021a0412b844908ae37fc6f485b280a700e402389e713d205bc4f7853d0b46009410789ed13c6116c2c0883500a60e4a02ac0ed144a038a023c9ef13d2278c18a844d0bad00e62d18025041e09f46168d0b13de003467a8011014a27b46368d8713c61e3c6f4802f072e14fc4f9838308b608fc33584630b0200e46eb804f051a00c400b8d45008e17646ad838d00aa03145f9800b02fe108416e867309b22fcc0a185f9006a129c21187210f120f2c35087430892115c6ff85b30d0235943da85cb0e16310c2ad4055814a00942c0820f13da00443c7804f051a003401783970a7e)))) (q (q (ReplayFast.packedGroup 6 0x1ae032861b03c501a60a289f280c716d4044837880af021c1aa404b811e27aa01ec9ed0f0e0ed201dc0b30f7a1c9201bc28703720dbc0318010802b27ac17f853d001e00144f889e302de27cc34a8069007a0b843bd8591072a0b6416d803b08be297c12c80370a7a05bc4f8803d05c216441ca82db13c600ec22f8259044e01a44f9805b05fe13ec2128003075227944aa83970b2a01bc1e3824b0f1e17a438787f90ff60c7400a857f005606b404f806a806f03dc1568155106a00dc1e4403b8a7a05bc4f8803d05c216441ca822713e61a543bd806909ee016c17f89e309f6001401d82350356133c03c804b0006279412585950d1a0de43fc87f701f206b4202403d80d227c44f9869509ee016c0b782ff0a7a278c27d8425000a11d402e803f08c6015c00c81f90752279402584e1086e10cc03a8589007a195404e864e80d327c44f98695188609f4074842f17ea003c616824909ee375c02d8d0b0706356c1b083751b0e0a642ad882318da061425484ed031e0e646a24057856a03dc0aa8072806f0b240e280370d31012e002805b13de14f44f5846301ee015c4f182ff09f6255407281f9007a279403c8433086e092c0b789f10d2a1094369850500d2195415984e10d221b440254069810613241ce878f0da2076407581f50b520fd428e810b13fd016e4f184fb017a01a427c8475000a0ad402d803b01ce02c44f2406993c613ec03480a913c901a64f8869513c6032c06480c713ca117448180d70a2a025407684f90162114c29f896107ce01a419d865502f502a64f184fb13d6356c054803f09f102a64f88093120627c41c186d30152003c61689e309f602f40148bdf0c7a047c2968c4304fa006400d85710bf20ccc10b8dd706ea10946c3828d06fe04345ae855b1a8a04dc5b68823029a06145fa813107ae112c21c8398815302a44f184fb007a10940758137029a048c07640b189f227c4049869500ea114c1f385230162195407a83b0815718f408f852c80b7039c29f80ec8053039c014853f01d900a602d800500520ad401f805d08ea039c055816f13d502ae4f5815301ee120c25181af034a097c0ef81dd13e627940898065029d00ee2c8832b098100a602d80e71bae02ac074800f185a2fd414c84a713c600ec0f4803f00ba27c4076853f01fe0694636848508462794369845307ce148c4f5813501fa14040b7844b022e062c0ec8cf5060a0b04014857881ff2794076853f007e017436984530a4627ac28083ac8157097c073405b89f2039a02ac9f113e6356c1c1848a809712ac0754005800a2792006cd4501fd00166368d450096279c096851317be18f4616811f0a5a108c02589e7025a144c6168bdf0c7a047c0f28127000a12a40b48d0b019e00340b289ea801b187423f8d0b025a012c4f3851306ea361c6168de917be27c44f48bf307360c0c222802103321a8426980250019001602589e7025a144c6168bdf0c7a047c0f28127000a05ac22540058096279c09680bd1bae144c1ba8d87185a2f7c08089f102d605b402a85910096279c09689eb02d602f46eb851306ea361c616823f1bd22f7c0b7800504220d5c05585910096279c4f58265020227c460482cf0dd20bac03a805b0a0a095408d81c713e502ae090807509f101564aa80ed01ca1f5c22984f912c22594055852300ea01541b98357076201641778171181214cc2e486e7071505c611f8de9024105b602589e703d627a2090c61d06b22fd418184451ab610e425a848a800b012c4f3812d13d6278c2898097003e005c3a58121051a0c74002841e82d7012c4f38513185a2f7c1bf813482d3012c4f38bdf025a144c6168135022a2db20b2c12d0096279c28983751b0e278c04b823f1bd2187400f801713e209944f98d5b0d2a122c6eb80470d4a13dc1948211000a044c3a5828d083d05864f389e907362fcc2898c2d17be0c0c222412d811e27aa066c5cd0bfe27aa025c9e518da05844f889f30d2a058c0b280e9185a2fd44f489e3050e05a427b8299094e108c2428157047e375c04b829b1b0e37a46ad861d003e005c4f581350e96012c27f844b1a8a1dec204848b08ea33d424980cd05b604b20b4c9e3012e007c00b82110e9627aa0b2c9e3050e025c00f801702ca08443a589ea82cb1e3c4f18359076a01d40ab89eb0ef60a720b1c9f10d2a003c2e686a7068227a416883e682c3023c4f5414587062012083c1450eba041a0a2c9f31ab605120afc5b907d9012e0ab828707ca012a094c0970251053e481845300290506135857d08fd02262c88088805f351401740e781ce023c4f540e793ce003c4f1828702ae039c10889eb0bfe0504298818d0a2211640b18483036905064f1800f09f633d463689e71a8a27c46eb81ed06ea361c4f983831ab630b45f0863d023e085c0bf852d084610d44f5827d18861024287870a81cf27944f1800f09f633d46168be10c7a047c10b8c6d02fe14b4211843513ce35144f689f1047e375c0f6837f026a0d3408b814108b227cc34a838308fe37a43398b6d1ab60f2c3508743057216cc012842d088a1e745fa835900ea2d743bd81790cf6039a08bcd4513e60e0c14d8d871ab61022073c9e7031a0202038c16b13c5014e029808f13d5014e4f880530d2a27ca029c9f300a627c43aa835f13de07344f6800f13d2) (ReplayFast.packedGroup 6 0x27ac4f18459048a0064266866b082e1d2c2bb85910b2e024416d80e507e203cc05e80fb0191001e056810f13d6278c4f98c6d000a2fcc4f68b6d086202cc4f4831313ca14b421184510a6a150c0448c2d026a112c122800f00fe000c28180f1070614bc22c823f1bd215c407b8519088a10e405d800713d6278c078800513d227b44f2878f019612ac12c80b5017a000409840078066001c4f1800100de024c079822701220be41ee802a800f001c05180a7011e00fc024877b1bae020433980a51a1601343dc80690d421d0c07e85b3005d001e4f189ed0c6202f4098400393d6278c0028bf313e627b45b6843108a20c4c4f489e50f1e31b41c1852f08b2091411f8de9000627cc4f689e5000a27a404489eb06ea278c636800517e62db421883130e2614b421184510a6a150c065813b0a32091461680790896003c03f8445021e10e44f989ed000a27a44f2878f073a02f405a83831ab608fc6f48d4505ba001c4f589e3048a116405480b313da02c4082866b025e10cc20d89e5000a27a43c7831301ee0da43db8077079a01ac0f188c104da008c38d80e2800f375c33984b500d21a843a180fd0b6600940108d0b08ee25a401d4003800610dc2d3866b0ae2146400b8c2d001e129c242807f015a01ec211833f0896111421c80bb000e031c06584ab016a02f4006836d09c20294037822705f100364f3851102ae0edc386808a800f278c1ba810f1ab60c1c67a8d45010e056c350802f05e6045c3f6825d0215000e4f589e3000a2fcc4f98b6d0166023412280070de200340018019066617e42b88519006200144f989ed13ca02244f4403180a2027c6a2803113d6043c6ad89f318da00145f98b6d0862114428c837d084610040c28c2d067e112c1c18d4505ba27a413e823f1bd2055c5ef8b5d060210e425a80690d420bcc6218159005e045c3f68d0b0912042a018c2390b2e18840d6810f1ab627cc636800517e627b45b6843108a20df42118401030a30b419f844b07060b744f489e5016608fc6f48119088a342c067802100d2009435087ed05e6137406884550b66375c08980eb0086227c037401793ca001404489e8801f278c4f58017012e1d2a006c00513e627b44f489e50112278c4f58007000a27cc4f689e913ca1e3c059808d0a5e116412280510062025c116858901ee01ec15a81b7020616442bb81ff07e2089c4f38279035a24e419b400793c627ac189800513d227cc4f689e50f1e02cc2978459048a101c11382db0112001c4f589e308b2101c113852f13da14242638099000a27a44f2878f011a0354037865f0086279c1ce863100ea037c3bd869f109d001e018874b0b2e025c04880f700f60edc0818591017e279c13c8939066e06b2002c00d000a279c4f6800713e10036087800f185a00145ef863d023e27b45b68115094e31b4211800d19ea085c24b84351ab627cc4f8838313ce02cc01c8dd7026a04346a2400d800a279c00689ec807327c40628112800b27ac087800f13da00e40028d4513e230b44f98d5b07062db429a811f042e019c07a8dd70052054c68580ad001a33d429680ff001e30b45b68535023e14b4636842281ff125c25480fe81eb27cc01c80f480cf27cc01c80f501cd00e64f1800f062a019c01c89e313da27c4003811c80cf27ac4f189f1020e02a418a89f30166052c0338591016203b2033c9eb02de019c28b410793da27c400380e6801b049c05e808f001a127a07ac94f01620f1c4f589ed016227c405480f5011e02f405980bf0a7a05bc17a8394819b02f40a340bb9ab6041a045c31308da094c115404393c627ac04780bd0e3e084404689e50f1e035c05d84e10da6060407d84f113ce022c0218157019a06cc01c8207040a09ca098c71f01750226059808906820b4402587f0825b27ac4f189e70142055c106823a825327cc0878d5b13e20e0c6eb8de90896015408680cf19ea342c016812513d100e64f58245007203da028c05113d5043e6c38374808f1fb402340ff8e42043a074c9f10b72057c3da8673070a1a8407f40df807e037a045c28d073d0176636842280b7278c0ab82870bfe04a4108877a807314bc22c803902ce133419a404f93ce0e6c6168c6d02721112023c5b301f9007e16e81d5000e351a00dc01f00360b1c1d2403993c60b240a88091029203ca00ac47b087212d41c2400d809600544f5804f008e375c02e89f300b6342c4f883831ab609f401c837506c2003c61689e309f6361c4f28b6d09c22fd40748c6d01160032093c04b00290496025805a8053012c014405580960152091c04b02c1033602580cc8243012c0b1411b8096049200ec04b0039031602580c48127012c049403f809600fa08bc04b027d01de0258076814b012c0524113809613da087c04b0731043602584088217012c0bb40ff80960c9a07ec04b057100260258008816f012c05b40b5809602d2057c04b015d03d6025835a81db012c17e409580960252024c04b009103ae025827e80eb012c03a406f809601ba072c04b0761037e02582e080c3012c03040d78096148a02fc04b00bd032602583e680b3012c02c40bd8096013a059c04b0d2902c602580468153012c352409d80960eca047c04b0071022602585cc810f27c46a2834d00d100be01789f080f330b44f58c4304fa04ca039c10f01bd)) (q (ReplayFast.packedGroup 5 0x7c339874301fa16cc0128285003615c41a787410032000c00789e313d627b4636834f0e820a14621809704ca2d74010810901960cbc03680848033008c5ef801880430034010402b8d421d0c07e4017802e2db2011c51100e2008a00bc00d18da005c09a89eb0ac601c42888153004619ec5ae809a804727ac29884590816120c07b402196ba0b8c24e401996ba0eba00bc00d17be04546368134801f09f44f5400d985a00260018052800f000c684400593de000e4f9823f000a2fcc00189f1016627944f68c6d02422db4616853508a210c42968543026a35142118007022602f404780ae800f04a44f6400393e227ac087852f08b2091413e89f3047e37a40028bf313d202cc1c189ed18da27945b6853508a210c40018211041a001c006806e800f02242628359022618c46168c430a5a150c5ae800700ea375c06f813500ba09043bd859108961d043358439017619cc00489eb13c6043c21c8dd713e602cc02d859f1a8a02b401b84b519ea01a40ad86a1005e011a004c9e70012012c070400d93c627ac001820b0002096416489f313da2794059852f08b200144f4822701b20adc006807d0112016c15a400d93c627ac0028bf313e62db42288401086227a4001820b041a0004050839b13ca09143dd851f0a320df46368423030a1efc2548d0b16ba08441c1827d17be07ec0c780bb0013043c636800517e627b44f289e916ba0e6c5b68bdf03f6342c3c789f3016608fc6f48089001207f40918113007a30b408d8c430efe01343dc8dd702fa01a433986a109aa1d0c1e980fd004a16ca001c9eb13c600144f989ed062627a44f2878f01660234297845900060a341438283083e279c33a8671063a02240048075011e035c00789f313ca00144f4800913ce1e3c059852f08b21a1c3418685002e133c00c811100c600344f389e90baa107449a82cb078602e406980f8803327cc059800513d227941c0860b0e521c8c0d683bd00c2017c3dd80950255005e4f589e513e602cc297800513d215dc041822702220fcc1bc867f0c15003e04a8955014a1c7c03786e1044e1eec15b84cd001e005c12588f7114e015c04e83f104ca0164039401793d60c4c00289e913ca1e3c4f9852f08b207cc032861b0c1a005c51b806f044e17141d5834a802f27ac4f389f3016614bc22c8313000a27a40418063099e005c4f980b30019005e2ea80f900de103c113864901a604f42d384330acd003e4f389e90ca61a242ea860b081e0b2c069875e801b22ec06d87bb01b9001e4f189eb170a15c43438683099a1252001c9eb000627cc4f689e50166091400289e90112140c00780f1000e) (q (ReplayFast.packedGroup 4 0xdec211800b19ea0ddc39080e90b9600346368134801700144f68001005200b44f44001801a001c4f8810f000600244f589e31a8a31b46eb8017001e2fcc0a1800b094e0dec21180cf028219cc00a828702ae052c00e8285084a006c0208013000a003c4f4801100021f5c161803f00322792008c007021e00344f889eb000600144f689e3002e351400e8285001e31b45f98143094e108c6eb837b019e0504339801513d2052c4b4825913ca186c33b84e90e560042009c4bb003e27ac4f1814b0a22004c16087ef008a102a00fc259014204b404880ef055900760038003001a043c4f88d45002e003c6368bf30286129c2118dd706f6033c0a08673070a1a844f8810f1bae37a411f874301fa00942d9401993da1e3c06684da802b001c00289f1021e000c6eb8de9047e00643dc834f002a1a843a180fd004a16ca00cc00913d22fcc027400b9bd2043c4f8800d047e003c5f9800b0286005c6a28c6d0706375c00c8003069e27944f8800513da000c00489eb13d225a40808c6d0166240c30d878f0246030449d805a803300942d9852d000e000c4f8810f1ab6108c1e780cf03aa01a4339802a801f2db4007800713e2043c00189ed13c6003400e80171a8a375c6f48c6d01ce27940138423019e01a4350823f188609241e78d5b0706) (ReplayFast.packedGroup 3 0x18001000a012c061400393d6002400089e313e227cc0598003000e002c14381570a2205740a980f70162016a005c9e5000a27b44f8800113e602dc4f380b308a6035c0894007800a000403b89e8800727ac00189f1000227cc26584590166001c0e58591016203b2003c005000201dc4f44003800202a44f8400193e627b400280010016279c001812504be27a2001c0050006043c003800d00162f7c31e811f042e000411f8de91a8a31b46eb8cf506ee05fc05584ad0846181c02a400b93da00340018005021e001c000823f1bd235146368dd700522fcc01a8143094e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000020000040040010000000000000a0085000000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000020000040040010000000000000a0085000000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000020000040040010000000000000a0085000000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 84, 86, 91, 101, 103, 156, 170, 182, 205, 230, 235, 250] 0x4000840000020000040040010000000000000a0085000000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j6.mp hpred)
