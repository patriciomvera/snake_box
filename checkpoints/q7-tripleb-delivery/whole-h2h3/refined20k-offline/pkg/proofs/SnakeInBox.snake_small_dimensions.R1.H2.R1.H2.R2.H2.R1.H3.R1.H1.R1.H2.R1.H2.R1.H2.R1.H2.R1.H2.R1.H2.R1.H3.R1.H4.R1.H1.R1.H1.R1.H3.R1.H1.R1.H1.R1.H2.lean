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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11463c78774889f21dc165444d92aa112e4b484498fae25021a9c9ef06a629341a7435386a627ba223c2f10b69029e05389ea888b15ac4fa430386060bf41644443893e129c05884cb059910c64f4816f0a620cd2157c8ad055e22ca217c16f097110b64fa874b085726c44cb44238e6a1cec1e8442183b627a220fc84910860b5220ec46b0833168c2b3440991e623ec50043ef8b4a27aa1e8c8bb07a10f8e47388e114010f6e212840d07ab0e2c1c682c885630ac444883d1917e0b521e7c9eb0b460f3605282528797048409182cc879326f44d8856e878f215c42d82ca878b27ac12e8a3704b10f0e05289ea878320ec4f742b193e222341588890877f168c4f5435f86b20d7c16643bd9ce63a0a19bc33719710eee19b8cb687730cdc65a43b7866e32ca1dac337196104160828bd0876704145e743b1820a2f321d7c10517950eb60828bc885ef0bdc5e143ab85ee2f021d4c2f7177d0e9e17b8bbc874b0bdc5dd42f985f22e921d1c2f917450e8617c8ba0873f0be45cf439d85f22e721cdc37316850e661b98b40872f0dcc59f439586e62cf21c4c33316410cee19d8b10870f0cec587434186822c0a1bac34116010c2e579837506162b921c2c37515c10e0e4ee86d08703278432c437f93ba1922170c9df05c1019e4ef8066808b276c022437b93d21c8453a871e86f31c8c36386f6868b0b9432188630c790cde6568001195d0cd60eb89e8864f044c017811885f7247c49082ca836306c437c42f997320b9c5cd42f7976e2ee40b8c17113d50bd65d38a2f175104165e282eb178d03ce0798b6e8017002c5bf8b6f05ea002c1b7837316fe04145998b4316aa002c5c08b5d16cd0bd65a38a29169104165b78b2914422caa005c379020a0dcc5a2836f166e0d14593833b162e0be417b82fb064e0cd417a800b1d0239fc553400b80162ad217ac2f515850cd619a8acc864f0c9c56d42fb85f62baa17bc2f715f50be619b8b08820b0dcc1b7833306760d045ac8b5b168e2d245a18b33166a2ca45918b111606041418582f915c62b9456f8ad303322b42082caf315da04121bccb5d16d50dd61ba8acf05ba2b421bac2f915a50dce59c82e916750dbe199834516490cce1b7837306660c2c17c8af515ee2bbc5718ae515be2b4c0cb8ad086e70d04582436f86762c4a1a2c34506820cdc583434586762c521a0cafd00062bfa19dcb0b05ca2c3219bc2f706662be217bc2fb05ee2ba217dc32705f62b62193c335064e2b2a19ac335066e39fc73e8aa4866f002c559433585ea2b02199c2f706162b9a17bc2fb05ee2b5a17dc32705f62b22193c327066639f473d8aa28667002c558432785ea2afa185c2f705f22b5217bc2fb05ee2b1a17dc2fb061639ec73c8aa08617002c55742fb85ea2af217cc2f7158a0be417d8e771cea2a7217dc00b15550be617a8ab885ef0bdc17c8e791cee2a7a17cc00b15590bde55d82f593be2ada005c9db155100260048a6d00150bce0048a6b00150bc60048a6900150bbe0048a6700150bb60048a5d0015001e0048a47001500160028a11000d0bae0028a0f000d0ba60028a0d000d000e0028a0b000d00060008a0900050b9e0008a0700050b960008a0500050b760008a0300050b564f089dd13f90b364ef89db13f50b2e4ee89e113f10b264ed89df13ed0b0e00589d900110afe00589d700110aee4e9800a8573274400542b58f9e001a159c7cd000d0ac63e58006855f1f2400342ad8f8e001a155c7a500050a9e3d18002854b1e8400142a38f3e000a150c6e3000d0a263708006849b1b7c003423f8dba001a116c6b7000508ae3378006843f19a4003421b8cca001a0ffc65f000d07f631d800283c318dc00141d58c6a000a0e7c6330005071e3188006835b18bc00341ab8c5a001a0d4c62b000d069e31380068347189400341a18c46001a0ccc5f90005065e2fb8002830b001c2fa80048307001c2f980048303001c2f8800482ff001c2f7800482fb001c2f5800482f7000c2f4800082f3000c2f3800082ef000c2f2800082eb000c2f1800082e7000c2f0800082c3000c2ef800082b300242ee800a828f00242ed800a828700242ec800a82831734004413f8b92002209ec5ad001104ee2d5800882731514004410f88a20022085c44b0011042617c8004820f0bdc002410385e60012080c2f1000903fe177800481fb0bb400240fb85d2001207cc2e7000903d6158800081a70ab400040bb8556000205cc2a3001102de0c28004816b060c00240b383020012058c17f000902be0be8004815b05ec00240ab82f20012054c177000902760ba8004813705cc00240998286000204ac1410001024e09e8000811702ec0024089816e0012043c0b5000902160598004810302c4002407f815e001203ec0ad000901ee055800480f302a400240778116000203ac089000101ce043800080e30214000406f81020012036c07f000901a603e800480cb01e4002404b80ee0012024c075000900fe0398004805f01c4002402d80de0012015c02f000100a60168000804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c3e44989f08e1b22d44f9470b915e27ca384c8b713e51c1644789f08703029c1c0470380020ada380c89113e11bf617689108df720fc4f746f7907a27ba37ac83913dd1bce173814488af0bb422b46f185ca0232071c0e313c503b607689e281cb03944f140e781ce278a075c0eb13c51bb616e803083bb07744f446b985d6061a0ecc1d913d106f60de89e6836f06dc4f340838006020a0d9c1b313cd06e60dc89e6837706ec4f342a985ce1ae212bc25713d5096612c89ea84ab09544f54007800e0aa212dc25b13d50d361a689ee8dd71bd44f346e38dee279a370c6f113cd1b7e17989ce86ab0d544f7434b869627ba36ec8b313e51b6e45689f28db3266c4fa46d780122752368c99513e91b3e3bc89ec8d6f26744fa46b5933227d2359c99713e915a62b489f48d630b9431e46078eea27b226bc77113d9134600485ce8743134426b89fe872f279c4aa86f48683279c39489590de9010e021860713cd03161d080c5171a2e145c189e3025103161cb89e316ba2d841a08b47018a2d22357c77313d906d60da89e68d5b0c4418c82c8819b033c06682c88d5710a4472840e8d5327a40b181f103b11a96603872b1811119623282c888fb01bc024847c8bf70b743ec86190bf51a8e4f180c3024e039a350c945151624f231ac63515e1160e2c18e468d3f160c7224397872e2de2314c6291639076e0ed8b2c8d3b27c43db88f111191a6e710853f1c451a3611b8a3104751a2629c852913fd1a1e4f884290d0b1edc44a43619a3e0d8469046839ae223046b946818e62082416a8005059919fe649829f192119be6338c43189519b668f884b1a4119ae2058a25082919a64fa8939132d199e4f180e51446038a332c9c305b6130a331c78f0ee1198633c87708cbf1e043b9465982de130232bc3d50ae519264f5825b04a6130403e85de8c7f254430e4621883e188416a41df83be27a231dc9ef05fe10e42fb463992d2018c49e4637917a22e4500454390b2217420cc41913e90e6616384cb09450e264f180ed142a03a21b9c99910b227c21b7c9eb04c2096a1a8c537031a141a199c7e505f3180440d429f93da0a7c3c989e885ef150c4fa42f582b61742082c35113dd03ce16e85fa81e3218c42f82ca81a3347c1b88d2080170bd431b810505ee0cec5da82f907320e24005833306de0dcc5ca8b83172e2d1c5ae80f1168e2e0c58c80d113c503c65908b3501e62d1c5c18b2901e103ce5a18b3116822d5c5b380f316f50e261c48b5116ba2d921cccb5d07322d9c5be800b172d18de5e98bdc85eb2fc45f7863717be0bd45f0463786762ec41d583b307472f4c5ed433b874618dc1cb8b7d06760e645b4463797260e5c5bb8b6f17222e145158b82872f0cec5ae8b6486830c2c5a6433b86160e245a9430b872e18dc31c833b068218d418546398c522c7a31bc1db165d18d6576806115dd18ce64f8007194118c666c800519b518be673862f19ce0c5c674462f93de1f6c674462d9b5610f46d645af9c2e255c70c45838b5e390c2c18e408b5f16bc4fa462b9cc60bcc732439b9cd60024736439987122d5c1cd81db06de2cca1c4c3990c5618a41c4462b83b62cc2314cb1913c6027c58d462793e6189c66682df1995189e4f78ccb0f863332129c25313d5189622c844283b72ca40538b2a83af27a40eb809d03b5188e3da88948c431ecc411461f91de23b4500461d928a2a3449f460f93d21c6c11f81c705a918364f8837d1526224a1bec88b13e108fe4f485cd047e1c6a1bbc37d06ee0b32301c9f5132a2a4c4cd425d84ba27aa2fcc08b010e08d22b6c56d13e917de4f7835f059a01541a945f5922a245c16545f38de6279a2f8c05b069517be105820d059117b61e5803d01cd17ae3c0878513c6279c02080e68bd3098c0a8823a8bcf0f2c166803d01dd1796106808c80c71fa43f782ca80c3018c03089e88bc71444231849e8bc312842efc4cb099a0b3223bc47908ee0b222eec84d10a60b522edc9f10f6e239443089ad0bb322344f840a984a6096405485d784ca0b322eac28d0ee5174e4a787df127d174611a8a1b0471173638c89e88b9313340a984a28b8f13340a984a48b8b130c51a84bc80c7018c31089ee84e7315c1398c588b6b1cfc39d8a00889f21e422745b3886227aa019c03313c516c63ee82ca8b5f390472189b313e116b638f8a710e3916ae3ef891f127d169645889f2869f0d3c4f74595981a308a134cc5704d231622c9c8ff11bd164645b8a791161163644a89f08b17118422945878b1208e22c2c6c30d7115fe71582ef1c5915f614b811c8af70b543d988948ab7287c08b45559a86355a2a7c9690fae25022a5cdb905da36ea2a4c9691291151672685448a8f27bc29b834e89d313a472b454589d239522a1c5711486159a144c9e70de60a2437845338f7a22d2291c9f50b46114a28ac9691281144e3c587250e3d142e39287291401140617785008a0b37e42678dfa8a03142426385250a9513d64f387010de513be40d8a89103113a672882f11ca5136e3a8874f059512c643984b089ab27cc47c88b4896321c416544a9908a211c500449b8de2279a24bc9bf13822802229c9f5041e114a24ac9f3116a2a5c457426d98ae09b462c447d82de14c40f1447b93de20dc544883488ab1de44f642b1856227c2229c5810add) (ReplayFast.packedGroup 6 0x206c0d588228af727c415883d10c8e15ea464c3d105aa1ecc38743518a220d42463c6550d61149e2938506918b27c44dd869c9187031c06482c8916f022404280ea916b095c51982589167031c0648844916303cc16548af8432085c41a41bd92c2252c4a341b793ce06dc51681bc915b228c26d48ab842a084c41a48a793ce145c0ab88a7032206d2453c9e70a2e055c16081b5114b063c16442ad8b961bd4156860e91471804079489788be11741644475924611d44fa48958296224e0b586f29123052c0c486f2911f25a449e488d8f5e1c72445c2c90bde0512328c6510c7922264a8894888cb0c1c064883a88c7118c232488785220a644ff48858f1a1dfc3944883806a03240c586ec90f3086410b82c890bf278c143809101c9215e14f84d68e271e343be8712909f05a4379484588e611c4164484193ce14840ab81b3147206d20f2c1e503d20b3241fc9550c3920f64fa89ad12261aca41dc037032a1bb241cc6710d6120de47889f0906b0c6c18e82c8905f246c48e82ca905b246c3df871c858b0b1440bc9f111ca1762408c9ed0f021b3a314cdfd0c511e4e6ec8dea876f37346d083b68f1335dc6c5477b9a96359a3bccd4b1ac11dde6928d3a8eeb0e1c687477399f2343a319ccf91a2918be319862e8ee33174638476998ba31da325c64b188d1d966188c468ec730c4626462b8c56308a1cec39d17fd1d865f28bfe8d030e745fc467f97ca2fe2318c6270f2635e2313c6270f12358a313c6270ef63532313c3b50ef234f21dac3a70cfe349a1d3c3870c6234421c3c627070e0e9c1da8cc28c4f189c67d43878cbe0e1c3bb8c888cbf19743ba8c728cbb193c3b98c5e8c9f192c3b48c488c97192c3b28c328c9718ac3b18c248c570eb43b08c0e875b0e741d68bfa873b0e941ce8be68bdb27b40c6865f13cd0c0e00d801913c6030c2f64031801e003416e805b060600c22e1c72d04061a022e0c9ed0f1e19d43b845af9216193a2c1c9cb0cb90f5e4e4864a86eb170c1eb42d18b820b42023c5c1008d0c2e1858b7306ea18ac5c543a586160e942d78b748aff15fc2c1479b8f36160a3cfc57f0f3d202e3cd879e901337dc70348059bea381a401cdf71c091ff66fa8e048ff337546f347f79baa37923facd9707751fbe6b78d848fdb35b46c247e99ade360a3e8cd6d1b051f3e6a18d588f9b346c69847cb9a3a34c23e4cd1d1a651f1e1d88d04866f31f419b47c598fe0cda3dacc5318d11e9e62a8c6a8f4b30ac61e400b8016306a3d1c00b18310c2e3d1830b169d1e8e5a58b628737396c1cd43b39cb20e6a1d5ce5b1cbd0e8e72c8e5e818b03146014385818a3002005c0c50016301219dc38517d103163d183a307660eac062833b17651e8e1c28bec8f430e145f5439b9cba0e6a274ce4f09d1160e71f85828f3f38f42c1469f9c761a7a3cece390d3d15fe70a857e8f37384c2bf46359c2218d23cbce0f0c6918a670686288c5b382c31443bb9b520eea1dccda70771152e6d2854b0c5a36ca2a5c54b1b811e4e6af87899a921dee69c87799a4619fe68686318c4e33da1d8ccc907610ebe66383ae875333141d4462f99820e9a313c3b50c5e18c465f8627199d18c63188cdc8c5f18bc6754337991e0cda1cfcc8d073d0e5664583948c67321c1c343b58eee0ed43198c850cfe3252319c63319451dde637877598b61dce6228769985e1d96610876398161d865fb83ad873a2f8a1d2cb8906e90e763158761075a0e945d58b8707391d865e98bd48c572dc42d7cb4b16bd076e56f81da877b2b740ed439b877a0e6c3158e6887370e6c73843bd877a16bc3158e668b5f0e6c737457f8afe38a42d78e1e8aff15fc71946358c6a389c2d78e1c8c6b15fc71846298c5238942d78e1a8c5315fc71743bb877618b46db43bb8a9637121dcc3b90c5a36d21dcc54b1b850ede1db862d1b610ede2a58dbe87630ec41db862719ad0ede3188ce4876318bc67943af875e0ec43138cd4876318c467143af8c5e33c21d4c3a9075e189c66943af8c6233821d4c62f19dd0e9e1d383a90c4e33421d4c63119bd0e9e3178cec866f0cdc1d3867f19390e9e3198caa873f0eec1cf867f19350e7e3198ca8872b0ee41ca867f19310e563198ca6870f0edc1c3867f192d0e1e3198ca4870b0e141d880c5175e0ea21c2cbd317b10dd61ba83af074e0e7c5d6437597a62f5a0edc39503b618a41c38375070a18d23afc04313c5110622089ef120a27ca1b9c5810b2e0dca054c0a913d50516173819302d20512320c9f1135a1a1a31ec2e50c8218f2322c2e50c8a18f2046c2e5012202323adc955089119864f6878f0cc110f621e88d308211d26173845f029a05123a1c2e5017e0294046473f8cc227b22c2c2e70b09179617285e4856f0004160845d056d1cee47c89050186104a004c00913a91cd64e1842f13d5173e2df894086f30de44f3441d883a27d21a2c67b0e8a0d1229ac535001210dc2de85ce8adf03fc08384a2830f0bac266816503ca054c0c3456b93ea15bc52d856a8ab7156c08d42af855e27ca289c51313d11ca63ba89ec817b0ba405e471b8e3627a2390c72113d11c962b789f48acf159c4fa45718ae227d238fc71f13d11be637c89e68e3b00043d3471985de25e22e5c83513dd0bce17985ca8e2f03a44f147138eee27b2388c77313d9))) (q (q (ReplayFast.packedGroup 6 0x2a7c6f04adb82da26d256cc53109712b5e29884c095ab19f433d82ca9447027c40b41158226288c08a4ad3814e1b6a449c19311252b264f6867d15912b4607f836905992b2656489ec959f017c2a34acd8a22127a565c0550ab5027e04f89e295931e043884ac78e8e26c44cf4ac5918227ca561c03d1485287e416852f13dd223648d888c84af27ac12d8a1f04ad2b06220870883bb27a40ee8a1703bd2afe1438232957b053c24f488d8fba22323e0c7c109712aee4f687470f021aba55cc95512912ade1468232956b019401681dc956700f41664ab1852e0cd2557c12313c51e164f187810f0a279c01d80e6955b045c03d8112889f19f42274aab93de19b46944aa98232156c05180550bbd0ace41181ab05660b52553c9f50b5227cc43586b48a4f039404080e6841314242934203980e30241018209059902be11980af046d2886092812713fd1f0e6f487fd101613a46f88e010f2e1e742a28a2085bf1f0c16f89ee844b089c112849e874b0e9433b492f8b022772480c6750c2a228a47ac55b07be290a228c67908a10cee4e18bf513d2279c5f081ed06762ff4608469b8d3623d23cdc69b0f351fd649787f4876f240449783b68c531a6c314462d8d3618b22a5c92f0a951e864e187a08c5f248c31743879386248c0ed83871a290ea649183a88cbb270c0ed865d18ed0ebe49183ae8f8f248c3e3438593860e12552c9c306750e760ed89c3073903164e180c4874f270c49181db074d1dd60ed89c312461dd2325c9c303b6192a327c9c303b6193a313c1db1246270c31343b583b6270c49183b51a751a060ed89c30d01197e4e181db0cbd2a8e0ed89c30cba31c2315c9c303b618aa1d6c9c303b60eb21d2c9c303b60e92185c9c303b60c2a3d2c00b0f49202e34d880a8aff1a6c2bf479f8d361e7a31ac69b0c691e5e34d87968ff324043fc47f792021fda1dcc92f07710eee4978d9907752a864808dd0953f24046e947b98f7227c254ec5a70a5a10ec14d85bd09a12a4e4f18123007603b2546c16d0de52a2e278895712812a264f685c10f1e0b2c33884d694ff06d403281ba8cc7198c4f64a7d859a177c16384a094f305bc12d4a7593e20b2c53487ad0bb129ce1348c6494e30d7422b89fe94db03ac509871694d71c14542870094d3219443382ca94cf030c08c4a6593ce1be453f85f29083279c02082871081298e4f18425006e03921e2c29f13d6083c1e24a5d85be1c2252cc30506120b2252bc1db13860eb42ca862b0d4a2fd2528c9130d6d0d761ad835d13fd293647c88de94970d7c16c8354948f027c2ec4a4393c6039c50d80ea8ca7194c4f946098c1217f40794a3b812e099411d4a3382ae28ca51ac16f03bd28ce0208521037d28be4f686070d9e19d426d4a2b86c2344c67a8cfc8e7b301c0f6873d13cd2876274879d0a8a28823d1c7d30fb20b2a005c9c30f4628ac5f98a29143a002a515c385001528a60f68bde9203371c23a8dc88d371a6c4f78e23120227ea0edc1db13c5248e49189f0944339841cd4a1d86760312464c8c913e1285629785069423107c2ee8352941f1a945f04a0d8a5e12e2505c9e7006a1444504c1570369014602880330dd915062a085311281251e2a08531128d19de5c28129170519ce33986770595256e472895a940f016c5014a0592d2172a501c0350dd9214e424885306a5013e019804f0dd927f629885069337253c4cd413f8942127c09f88e893f725a44f449f993ce2574366849a93ef27bc4b4861b0b951af616586d50d79279616d870293c302d41664621883e1882487c90f1045277e1b382cc93bb168c2b940a193ce1c8c363837914de1be2047c0a1011d276e28489fe93b31c8c16a49d78a0a38024eac7a90e39274e6f68dfe93a3301c0fd8c08939f1a945fa867e86172d7418549cd892613024e5c04301c90ef60fa8133000d076e1de804303b5272667e8d128e73301c39c8c08938f1c5c02580e483db301c0f68c08836f279c16681e5007606da4e2c8e9094d207e4f78849103d270e5d4815b174d1af617d86bc937b0f4432045918b2227ca4dbc5a90b461ad24dac4bd149a13024d9c9e70d8e1ce43714653917e194c36e49ab9bba37b24d3c0970bbd0b3e4f887b913b60b3a4cdc95512ae25d44f340df81be1a3213bc09704ee1a324ccc9090dd5265e6038731181126560ab823292f316042b94977923e25ba4bac157094925ce4aa893e92e3163410f85d892df1eb438e496d8a8227a24adc7b90355256618a830f05911bd605180bc878327bc37a8a870781253603480ee8a9f25542a74943980e1cb4604493580a60762497cd9b106e3672491ccbb0f7232f2474c4c911d12466384821b0db524463db89308d771aec154462185aa18843d9890f94de208209bc03b059904c65c28b83026204dc166490d85520b2a35ec2cb0d7a0aa2378cd691afd023e04786f0921701744414139827227fa3dec9ef083e0b543de86fa83531b840d486e2903f207c4f7490994fa17ca482c4390cd5240671085411c4523d6405879709d21e741d18545076523a626389fe91cf1044527840c91c330d4625481f91c22a1c4f7861112d20f0240ec81d150a207a470c9ef0c2225a437a48d98c020b2a295c4c70a561302469c9f307a20b543de8708838f181440e81c70be517fe2ff80f28357) (ReplayFast.packedGroup 6 0x10945da4bc78f1e28ba5e2cadd1be10f8e1f1858c914b06444524bc38ee218ba137cc5704de31625e0c58104712efe0ab8bba977b11842c087de97770a1c51d4a538826294c2084bb990b227ca5dbc4390186103a5dac4390186104a54acb4716de19dc1d6470b93e6169454a870a90db0b2c436871c965f2cbc1e04bb3829e05125d8c9ef0a6e0c4c1a54baf94d227c25a4c5d704b90e961d28b47968e032c5a44bad986e312c5c54bab90aa27ca530c96d1a2d25d63c88a008fbf14444ba465b8fbe1f9416543d787020dfc1eb865a8adb29842b6437d93e20df45488704975327c4207840b11e221d42c64ba793e223942c64ba5813e1c125d1c4db13d92e860c9819507a92e7e219841b081d2e760c8818f07a92d664fa846b15d52a0e16383991462129a4e1c9e7007600fc0d9492380860104410463193da1d1c35743779a3e0ddc690454b872a318463a40b381660b321cfca830da1076e51f854b1386248c0ed86311b210e5651f8394866f28fc3d38c51066e31943e38c790f9a0e7c2aa896d0fa2345c58a8d2d0ffa35045ac869a8c5f28fc3174b9b947e0e7a3e2ca3f0f892e6651f8336874f28fc1d34775947e1dd21daca3f07692e5e4f889b10bb12a0e54186b6972b118c28785069727033c02c86ec849f093c123868c972301843098334885727d4430842a971f27d45c6c86b0da121fe0aa84cd094921f63418d5c843f087c43f887d05651d066038741181108fe4f4861b0f1e08fa5c5c26918c12bf60d48afd0dc529be4f988bf03fe1b72068cd1f1a4203444ef46f98df229bc37148d38ca6234a5c4c77f0f0e28025c3cb7d05e92e1600282d4810302045834b83812e03ba055c0ab09852bee04b8afa9703022412c4b7f82de2b625bec26704c227fa5bdc01500220f525bcc53f085d2dde0518b0a96eb0a343674b7393d6098c0b38256943327bc1aa8a1902091d363be878b0d9d1d2e3a5874d0595177668f85dd1a412dc64f7853d00be0d2a5b6c9e302422c1a5b5c53d085d2a7e4fa88750da1036621c805b0dda036408b4a3f99060a3464040c5953e031411a8bfc818b031460a4235980e30245fa8a3f17e502e611980b904692da6105846f15192d9e1198b65948208c25b1c417084e106c4ff442f8b4610ba2ffc7e30bfd2d860c888948b17162c4fa4b5f8ce219d416541eb93de017c21c834a83cf07ac0f389fe9613244c26d899e951f27cc36d8a8f0e15021e0408087161202f25adc02f00d207625accd531c0235a46f88d7f16622b725abcbe10ec2279c6088c1303da2fcc33f4b558f5a03c438e4b539af635f43418d5d0ef12d464b48948969f279c39186c90dc50b7e16f89f290eb21d44f946178c2e18541a54b4d8c2e18541a74b4b98ae09ec62c47a78f4e310c6274b4591ca218446f4b338b2e26b45754b238ce219d417d47f981961c423fbc615078106d625181bb036a01942ef47f58fea1fe21ddc3bb0ff10ea61dd87f6872b0e541d44385870a305254fc0c5182d1fe654f87f895432a7c6f143b18a9635dc6c843af875e248c1d88d06943f0ebc681496d875e34022a5c54b15410ee66ca83b883631d7c0d8496b8b5227aa29fc53f13de25ac4b6428d851a278a151c2a3143d2be60098b2295eb05e457c4aa78902121457a46f5803e1bd2004c967001129462d18aa6946727ac2d48a78940f29444fa4977850e28ca44ac0c1140d20e63ef89768e271c4c4f6482d90e220b23a2c7450c8620e2442c189112920ee44289ec861b0c3441d46598b461962188c3111665280e02c8a02911b21dc44645fb8c0217ea449c46f112529ae53589f086ff027c1bf473d8e7a30223b0c7a10ec12d0e051811896831fcc3f882ca967f1edc4a7881a967b26c435a4b3b88da11bc1644b398e8e1aca59bc9d914c92cd64d689f4966711b44f24b319b260ee2597c06313dd2cb62d486b6965727d4490842c9653186c2e64b2780ba1bb2075c9e3006e03aa592c2fb0da12c8e42289e49643146c26384a6963f244c4d686b6963b21644fa4b1b80b6046a4dcc9b90dbd271617989c48e4306b40d187208d771b5435d446788ce11a41644b198872105a58bc75f0dc1032e06589e2942f046450b811a962b1fd43fb4b138bae095a501c0c10316280a588c03501d92c3e1d6862b0b2a07b45f94b0d93e61a0c4f84b0b8232286408e4b0980f201f411b4b0793c6025c1c44b059af62c0e5508d8f0a952c0600f80170c0e0a7c05480a313d522d600f801713d6175c05188b4810f021c045823681030204044823693b31c9c4ec4aff83ee001a57ec2a105a92bee00f801d002e175c37a4131803e007409889e295ef020457b48339a1620cc6844af98bea1ec438e4a558cda27ba3c4cd1f14aa34821dbc789076d21be43789f28b631f8c2d84af7811208d2536c4cd02ce26d23edca6d13c50c5e18b87db13dd04be474812f026a177a57ac5df15e708cc042823895e3312c63043a593c62d741d24799955a0792139c03b03d206fa004c799001109b6139826d13fd1bd61e586f48baf098c2eb4aef897203f42604aed92c6259c31b4aeb93ea168c107856a90db21a443682ca95d327b416584db0cf6135a573c125024e0e841e549db8a1a276a572c28d08a311444f64ae3958a111a570c205040e27fa56fcd7f1c02364c6f883b915bb)) (q (ReplayFast.packedGroup 6 0x304e6018d549817300c6a94385870a302a062c0c518152e6e63d8b9a980b304c602474b986227b235ec74b0d7903a614680e88297082c0a547318e6227c23bbc77713d92eb661f89f08aef15dc4fa4a9f953e27d21dac3b513dd15b60b0856c95f323e44f7844100be0d3a57ac17515e924060088af88deb007437a486588b2063428889fc842f11a410b42f38b6e0bca018c0c1006106c60ad81b08fb31f64480483990ca20e2170c2df05c10e0e0ad83828c972eb44f5462f8076048c0f4805301051386325862e89bf137c27083ca8c17182c0894bfb97f630ba662c8e514992f465108bd113fd330e32d8940998328845334acb82462b2a3acc7590eae29aa65fc0a5059132f610a809104651d0e048874299770a7c08b4cb98b0215a265bcd7f196b356c6b44cb38796045a658c0a5022500e61848038995f062c0c482c895472a8c3174bc985fe10945e48a5b176d00e60c5803889c7138c6fc4467871a119a656c25300fa096a233c3d508ce085a655cc610ed12eb66218bac8cbb356c6b243958cba0e52654c8fd118926562c08994867b0cf419f81128ee316543b1464b8c9609a43b84c33918229aa403c53d13de1f5c61988070a81329e4f38481091606e60dd8a1303710cee19d8c0496af2d5c6024c0d9a563032652c29f0d9d328e4fa82fb1671328614988e8945b23a45164c9f88ea116c59c4c79824e116c597844295c31f446b48c78945b2cbc2bcc4a7145a128228fcae105990bce28f8579084e0a3c1794331808214842128a59066132764d889f499370bac0684aab955618ba10bc189042d326614b811297172e2c4f54c979a12344a3aac7530eaa1c0264acaa11be12aae63487708f1330343c48aaa992700d44f14c919a2631fa641c4b31282255c6414c8f93d609a46304c8d8ac215341194c8b8196135a644c133025d321e17582cc990b278c2668ae7188931e66bf8b1516622b743e1436f93d60a441b74c1198f22e6a5e0c15717812a666088c048967250454c893c895712cc2558bce9907116c4fb414b82962a32640c5c3181131fe6948c0c98fb025c1184c778cfe165263ac213042a0b22639c291000d31c6520825489c7138c6fd469b9a5a1f446018b151aa61ff46b4869a98df165461b4c6b8f1e2ca2634c5950ec91a7e31685458d3e1512633ccff1a25317e6948c0d1a9d1cc64d6873095bf301c604820305d21cb234dcadf0d35317610789ea98b735945824c55935a267a629cc75072931462ca8c37189508f62eb823c989b1e5c50e4c4993ea1d2c2154c478b1e27fa32fc65f0c5d139629089f689c7138c27282cc988b290c4f1803b134e1f6a61fc7b7135a25c261ec91311110c3602c80c1061930ce5af82cb0c2a03ca365c7b7129e1b2a328c6710ca12f4614a8116842f085c5e84aff95fe1baa018c0370061182e14f84d68bff182c2ff4abd8b022af2462c8e50fc2237a10fc425129e26ec46286870c86196c10f4c3196be1dda617c2cb0e8b19543a247778f1e198c54086068eeb1dd41d3877718570d8467a4c29884e0bca2bbc59b0aee1c92365c6cb1261309e3b98776984b22fc5354b3993ea26c459c4c238796156a138cc5704e23162610c75f17251b5e3c886d6983f27b43a38710983b028c16646f3829e1bca55cc7d71571234e4f9890311a5305e5f98c1713d1306e5be8256982f1a0460b4c198c6a287260bc595141e295a12ec26104b91cc63db85d88e5b1cb439882d496d3052c5b4471b8f6220b213dc5a90b461ada0d6cc5704f631620d1c1a3035a1c6a60ac2e905a9303e0b386b897af24ec3594a2782ae2c3a019c033144d2f563ba87768f3b1e742a24b4793ea15d42cd8724965f15d42bc89fe961f165c4d6849e80cf01840334a57965e2d1c58741db97aa2cbc5a381da866f2f545eb83368f872f5c3e14a3f965e2d1c52b469b97ae1a6a3bbcbd50eed0e1e5978b47147e0e1a32ecb47165e19723e7cbd50f9d15565ea8554873b2d1c1ce4775968e2cbc3ba464b968e2cbc325464f968e2cbc327462797aa2cbc5a38a3f0c4d1a065a386808cbf2d1c597865e95472d1c5978aa28c572d1c597862a875b2d1c1d6430b968e0c2a2cacb2f0b291e9659787a480172cbc0058c2b187d13a65eb84e88a8b2f5c2a24c0d97aa34fa605cb2f185130165978c2698072f546a04c018a5e27ba5ffc5970b021aca2a4c94f12261f5c2a44bfb93de240c30a85ca948b0b9c1ea4a27809a1bb22b8c9f50ae229142b44415881a289c20a414d829a1bca01cc039172527de0ab8581093d102e149812b16850ed648189f682bf057c379413d819a102a09cc4a30272127c09e84a2874f2cbc5ea8b47074e1ddc5ec83b4943b2f5c3cf8a1c97f311d44fe4bf784d231025f8c20f13d52fbe3008b9101e52fb64a8893e97d727d4430883c8ed31da41ca4a9f8e9e248454f4be993ea26bc59c4be7929e244c49f4be58c0a0b525f1c7e1127d2f763db8ba697b727d44308b3c97b334243c48d0a97af39244b58e4a97ab27c469a89f310ba34da337cc510cdd2f4e0b8896b13692b3e56789ee84ff25544a2427184e227aa13dc27f04f60b325e8c14d109d2cbe60e8211183d29ce4f58c43189e29ca108c21113d515b60b989ef0c322cba2b3c9f50ada159a5e7c4a71462128a5e6c5d70d192f2e03482cc9793) (ReplayFast.packedGroup 6 0x165c29b84830b7a16e4220843307ba0fd4329863d10f6297438c463d93e6120c3dc863d0cb6206a38ccd39091e2e3a277c2f91a0227d44f98ceb0f020a3429b89eb0b7a16e4241816f09de23c438c87350b5202ec68289b50a56123c2448b8f12b6056409789f513e6216416782d10726017c14b80c3176a047c05283908e3323c429b89eb09060be468089f513e6216467587810efe0a342de85b90d6a0dcc4d1887b0b220b7c69c848f099a133c5c78159025e31f44158827106220743af86e714861c6464587950c3d13be4f5816f1a0227d44f9885919d61e0414687b9190e27ac0b7853709060be468089f513e633ac3c0828d0b2e13bc39a85a9017634144da852b091e256c02f829701860f2c08f80a5014633ec464888a89df14dc4f584831a0227d44f988590f72017c14b80c3087213bc30288191206234c17583cb023e029c547882b10a5321e35a8a470b5226d42478489139531f6219853717620d5402b8ad10bae31f25c7c4c9098e13344748b7d110e08c404b83bd877a0b324e5cb65156d256e0b785bd0b7210cc1fa88e916fa0dbc118820d0bde025c67d88c980a20b32429c827121d2066061829713e607ac56782df0176164446083d115f60bac1e582cd023e11f40528cfa89df10e402f89f30a6e13bc40c81eb159e214c16f83710b2223041e88afb190d18f60b786050ebe272c2938a43013e232417582cd00d204cc0368501025e18f44ff484d93e6216417d8b230caa231c44086dc8dbf16746588bd103e2078a31ec59d15ad120e08180f91a710be617c89e2879b26a436f42f993d634044f98d4b1a92116429b8d010f7223944aa82f913ea1f844ad890f079a1d3c3a88cef05f621b416f81ea879b1f8414b805f13ea216429b83cd123e248417d8ad5198e10e40618353022a343c42680a705d618f416a43cd82de0a5c4fa8537171e1cd42d480bb136a120c283819519f617bc1e64d4b93d634044fa89f310b214dc02f829710c62edc21c80c301fe034c16782d107260e4417280a500e601dc08f812301ba23c43dc895513ea216419982fb16722f323f1c75f14850be63f182f89a9327d44f988591091350e2198b9f0cd6034c4614d418e8e1d3c108800101760af426d8b5f115a34e43ec860100c2123c244881d020a17441b885d6963f2c7c4fa4d3f93fe2df414182369a7b024411d4d3b8b4e0a6429a4d3982de12fa087c0bb01a60d5c25f8413021e23a2057c0dd015d34de3dc80bb0582349269ac2df0e3909ae135835c9a670b341af8d3180ae0d5a692c8e51a4934ae14b84309a530b7c5b54d27943a18d44e9cde90a0a274a387c57b07a21c3a617c3c7185d33ee0ca8cfa9a4b0d2c1ab87d51096243a13ec329065a290a13cc27d04f20b3239bc7370c6d348e4f582971a21221610988849a43273c68fca291531347609384569523059456b45b58b6a17ca022c75f0089241604b80ec90c70c4c48242e385a20b8a043c097010d07be0f786b881e32a4443180f10b620be268dc325169a228a68ac28d01c934464f585a302de094a53cc9eb0b4629e2659c20f13d52bc661a8af118a5273e3b08a99139e30120ebc1d71965343e07f8cb2984703fc6114d0d8326084c0b586f29a0f0b7c36d40ff81f203fc1ab4b7782422dda682c165099a26d267cc26319f1340e4f5816f04b610c402b85d6996306540c982c9019a32c2680c4611a0104f621c813c9a0316fc18985371a062e8468085069a0727ac2df820f0b022772680c9eb0a6e120c32c4b9585822e5467dc193059133e60aa85d088cb01742324cf783de07d41664cf38e8e1e046754cf190b227ca677c7d710b2331c0ba87bf123e0a9a676c121168533ae3888a7b0d9d31866308b9a99d3061c1664ce788ea24f2661c9211985332e4b68cca84eb09d435c4ce5808210940734ce393c62d7454a4ce19a5a1f3a66fc7b713ed33763db881a99b727bc684866d184d105621284148823106c21a841099b3106c47443379a120cda66bc9ef1a160d8464847c5861e1f12504c287141130a63c186ce8757163c614439b87560e6a543c7e11281169636e8a870b49212633c8ca89043165c4d88570834327bc42483c10342208266acc430729334e04f869c984b191c61242b392e20acc2c645938cf2164a668cd7b07712c660618b1888f3287c68b4477841e11e423b83d50e85326e64d85dc8f7b27bc20f87bd0c220f025b4c18f16d10ece0658b6c87470e8c1d941a383460b52667ca5908193336185867e9997345c664cd2d1815323e020842501c9201e67a8c808fef30b461a8763191d1d2e3df8838845b27bc3eb853f0d42247c49082fb045a201c3fb43b59ad635fa116c9ef13d21e3c1da861b0f7e1734116874a998f2b546624c818c6631fc606866d1a161dca575c45b0b022baa114c9eb0b46083c575822904ad31ee33d8cc498f30bac1e54c4d985a193c5e18bf715452d564f580390592086610c8b54987f102c4744c31824204940918c7894ef23945d3870f94ee1c3a601c01f0153028c0544b5593d60a5c1e74aa19902301a396cc070e5a30224f2caa11be21414700880918991f161c589e481b3032418a80d8854f1f740bd8b5485470a9c43882a2875f1f141d74b9997320eba3e3c7c50f8d13a65cc87c6875713a41d543a389d20e8a3e7cc030f9d)))) (q (q (ReplayFast.packedGroup 6 0x1e041a886e11376057410f815d01e217b4564867b0bea03c43c086cd08c225441a886e313761edc49882a102ba23940d489f310aa1c3a10fc5070a1e1edc47286010fc2208c10f82b515fa191c3ae822b06f9087e49885f50cf61c420aec0f10f021b34230895106a21b8c37089bb119218044318bb7071e0cb434e821f0c860a842fa86ca81e316fc0ae8929124e24942c0846100e614dc1e180f102ba244c44540f18a0e244c49d8915122e121c2878499104e2b5407889e30baa2394511823319ba308463a85b505b6155c26143c382ba2494489887b19d505764a885bf1056017c2c0846102ba185c43083c310c226b42c084610a6e0a344f185b3135a267c1f7858108c214dc469857316f633ec65e84930aed16ce28384990f6e288c469823287870f0c3f089490d9e0a7c38a85b28c2f20a44d6828d0c2e278a414c9e3087226b402f8bb70c2e030c36780dd19750576415882702ba20a21e1c9ad133e0fbc36788d3053e15cc5bd8cfb07863442469c20f13d523265d0886313c520a602f84610a6e10e444585070a1e1edc47287e1121e25244f1882901862b3c3678367053e1c540eb488b88c201cc0ca8ba10b690576415815d104d1bce06086ec82bb0a3402f858108c201cc29b84391116141c28784990f6e23943f08d25121e33744a4875f10522e4c56780fb06e205743e28c7482bb15a457983d5059a0574379488b88c201cc0ca8ba10b69209e445828d13c6209c4f5488b93c610e402f8bb701861b3c14f811701ba209c4f5482b8b7e33ac415828d13c621ec30bccf1133e1604230853713e61cd41f789eb05b20b6c682830d041e277446180870c2e0f5243dc87b10a627ca43dc9e3051a209c4f5485390aa2122413c58108c2209a415c5bf08c226b429189ea904f0ccc2b8413d87aa04f240cc16f13d51e5635986b7042228ca38cc9e3050e323a2cdc5550fa109664f5820f0b36099c12c46df853a13421acc2d906b20d5a355c5d706d22df2348c18d03ca078a31ecb6105910cae3c3832a8c2f2e8402845e58e721d0416a45b593ea24041e945778cb227aa29ac9b303b113f603a825289df0e944e7448f851a272a237c4cb090212145c744658e4e1baa215c9b10af50fd62ce84c085c722f417143d398ea32e21e6c5a10a690e4e16c82cc87231eb4694871c86eb2e841c5858106260d444aa8d0d07aa230c02e80510dda1aac3af881b103a1b8414487b71422056c25082e90bbd0cce29b83131742141c2868209071616041a8830d041e114c2bb85a107aa230c02e86ed173e1d7c5be888713b634fc17a80d515fd0cb61c582e711860b9c36183d500ba220c58b86ec80e70c4c039432993ea1d1c21540878bae021c166430d84162eca148c2c90bde2eca09ac5d7026a2df213ec16f15ad01ce03989e284bb0a5c02f8537087203346588117155a2f2c0f1410f85be2a3a05eccfb0592017421840b983e60b32056c057069d01de148825c80e7043c4f58325015a116468089f500e627cc2de85b9021e1194196832913d605bc42c8537058217bc5d982c911860b940488d1504fa34044fa89f300e6043c67982c108ca27ac2f78bb305920b9419683291186024468a8ceb0e9e06ac29b859712f633e403b841300ea02e416f80bc84fb09f4199827a84fb26d41b7812f04f902b6186829700be05bc29b80c3087204546118357014a02ec67d82c903c611bc05a80ad15ae09440a2432b91de0f3217cc9b506de23a205ec74f0cb620e426d8b5f1a3502e62418d391a66123c1328af70bf202f203bc09102de11041f685e5014e2a3c16f8d3915b2123c12485d080e7116468089eb1a92043c4fa8465065a0ca4195853713fa064c6a182c1172a230c17288e7081e01dc0398441086e345467587470e9e196c17c848f098e132424480b913fe0a2c11942f999d61d3c0b78d3915ae0b7c4b58839151e2d7c4568691145d043e17c84fd021d06ae33c88fd03550b8e45c83d10c0a16d2087c10f13c506ae2d88b44821f06ac17c810f13d50b4e4fa87471679043e087816f052e017c29b85b90b7a030c21c855b1a1e34dc09386df1a09043e0b7829700be14dc2dc85bd018610e42ad8d0f024a049c682810f0dbd06ae68089f513e62164424895503550b4630b88ac859f0b8c16741ab93d613bc1088d0113ea1d1c17c89f30b7a16e429b848302de06ac39a85a9017634144da836f091e1324244812f11d21744219841b04ca2b44167845705a623041ba83d2835727ac0b7853709de34044fa875113e60be442c81ab072234044fa89f310b20be44f584ef0a6e25fc0d587510e9e1ee4281865b1292017c14b84310f1e25a41688a2e87231adc199c50305f624ec48f8b23114628bc14f8b9085a334d40f541ab8a6e27ac24184ef042234044fa874717661d444f982f910b20a343b683f5051a14dc24182111a0227d43a38bb30ea21d3c4f988590b2e18f432d8d41059e230c0d582d111e221ec1c984130b220e4416f80911a72123c55b41ab9a0227d43a787510a6e27cc42c8747051a18f432d84830f720ccc26d81ab0e96017c40c43f58d6e1c644f582f907da0fd40b782111a0227d43a38bb30ea214dc28182fb12760b7430080f31a820b245c880910bca090c346471985f624ec16e860101e63504164881d169a02441b88bcc8c7b) (q (ReplayFast.packedGroup 6 0x10e407889eb00ea11644f9885902de34ec18680730a6e14240d5810f0a12084422c853700020c4407a84db1a721f642658481090a03641aa410f9186043c16f82d90b22230409a84c10b3a03544fa87510e9e14dc276865b10722e8c5cf850909e2221c5f7410f9a72132c24084850ba2175c3558d30817b2c7c5e784c70992043c0ac841b025e255432d80bd05be164441c88c109b629c422b860106d6207205ec7510e9e196c4aa841b017a00043a588c306aa0dac1ad87e3103904d62648481090a043c2e8841b0d5604d422b40bd85a2136a02ec07513d6135c3c7829f01aa27d422c89f302de0c3403985370baa01742d4873515de2b5c16d813f017a0834681405d93d601d406a89f509ae1e3c22c89f310b220f42ea829f01e234ec03986d106e6087c5e7887f0996017403980d513ea11644f589f310b21ad403a843909ae20f43c7821f179e1b442ea829f027e017c4f98bb112061f64426405d88622fe402b805d0c4a021c04b85ef06220f841fe81c70e2d04fe0ca816f08b20c3425782db118617bc05e84fd027d087e3c7829f09e210c402f410f898e132c26688e916fa221c1418277077903c628685b905160eaa03ac45900e903860ab8abe81bf038406f4075819601d403b89ea811b165c67c40778872017c14b80d513ea27cc42c8aad0ab60c3403985371a7605bc04682db05b209740aa8d05099a01dc4b58b1f0945023669c835700da177a03bc5090a1a278c5658a210bbe0fd203ac07501aa27d433a84db13e627d429b874b10720b7c0f5407593d603544fa816f1a76278c03a867914f6032c59184550c060a344b58ad700ee14342768b9f08dd01de06a89f513e6216459186b300e62c3c0ad85370a0e16e451386030e6a0b6c16f816f12d62b5c53d89e308aa1dfc3c3828d17fe19d4338821f1a76032c41c8b5f055201dc0ac82ed083604bc24b8a430e2e1d7c04b8341156a110a03bc16f15ae1324295830d05f2221c2f7820d017a017437686ff0ebe0e5a03ac6790cea032c121808d01aa27d426d800119f601d403989e313d602443a78a69042234ec0b7807704f20a2c29b850310722e7c16f88e91a71023606a89f5048601cc4f1867509b6000467d82110cf2032c04680a713c627ac29b813f1a760a0c14580f113d605bc220843305f223a44b5810f097d09e64f5816f1a76278c29b868d04f2099c20d842713b60be44748bcf12d62c7a13cc68d138e09942eb85df05b212fa121c0cb01aa01cc675828d13d634ec0b7813f048601cc0658ceb051a03544f9813f02de34ec4fa885908660f641f6827901aa27d44f981950a6e17bc00080f516be1cd454f427993ea20f42788b230c062ffc4b5836f1389090e121819501aa27d44f985370bde000407a8b5f0e6a2a7a121c9e30cf2032c4fa85031646103c5cf8603084e25ac17c421f93ea2ccc104c82f0d65071e096812e827f05bc69d819513c614dc1888cfb0bde0244046868d0486092432489c70836109c17c40f193c6140c33540db90aa27ca06ac9e301aa084429b80db01e2017c09f874713d60a5c23085bf018610e41048507168e156c28683cd1441064e59784a082bb053c2e8413f827e1604078805f01b6035410884610a6e16fc06184390412141c28688e50fc227ac14b8cf913e62ddc565855b10aa0b34092812702ba237c33e81930ad62d1c2d089fe827f03c402f80db08c204fc2df80c308722edc1be89ea83530dc44ef40f181e2036c06a821108c214dc2df8507038e1d1c0d489ea838f14dc23080db0b7e141c2868957041204fc1c5838d071e0354108858113d60c3416488c305ba2e7c0c9833308a62d1c50d85a11a7d06a632c85a309021c920c9c74f0ea226445d1865b072104fe2c080d5042211842df85690ae6260c4c9899104f627aa06dc4610b7e2e8406a82110b0227744f540d581aa278a06cc6ab0ba1035606d807301aa1e0406c84610b7e2e842c089eb041e277206cc4610b7e0d4429b85070a1e255c47287e1038e10e402f87110d9e236c14f80dd06ea03644f940dd86f226cc21040d98af620844f540d588c216fc1a8813f018610e402f85370b0203740c980d5041e27aa06ac9eb052e156c186811507aa2e4c06c875f01aa093c119833503c6056c3958396832716fc09f8b19083614dc23080dd0a0e143410480c30872017c0c9820f13d5064e4bc85990b3e2f4206ec13f0b0210e42df805f08c206540c98ba1163203744f5415d91f22be407d81ea81bb030c14b855b041e045406b80dd02ba195a09fc0db01e3214c4f940db93c616fc0d480f100e6087c4318bb70b02106c061843900be14dc23085bf0a0e143468683d500a22e4c06d8117142e0a5414e88e9027e276c0aa859909860b64166827905410df62ad820f1766036c37983d4854301fc223421f843e1e04675421f80e611843e2821f0a6e16fc0d485071a1a175465988c305420f540288aa70cb227aa150c5810b7e11844ee89ea843f087c3c08cea843f0a8410f432d869e03ec1a542b585b21312150c5810b7e032c5cf853708c206a4283850d04120a842b289eb1a762df41158658854311842df852313d508ae24285d0843f16fc2c08461043e083c4f5421f93ba27aa0d4c4610b7e2e842c08cb313ba27aa0aec249046d03c62df89e301e21b3429b846112a2) (ReplayFast.packedGroup 6 0x1f845f34a3f8d9a1b8251ec16709810fb616083ec921727a40ca8059121528e629284c70115228e4fa84c113e625ac5c64301803e00844f7830106be0b642978a188937056c0ab849a8b6305842d888a282ff05fc0be89e713b218142f9499993ce2f944cc4a3590b227c205ac0b51795287610785d080f701ec044c08904a9284639c8c150171282e04f8baf0d6128264f4853b02de2d6a4f2c21110991fce21d8a208fe31fc43f98c4889bf137c510441984221d1c20c48898bea22224d7c913135d16962d289f29333279c4ec8998816702cc0b282cc93c327d442c80bc93bf0c7401949af935e1aca4e8c2fb13e9273e18e8a0288fb07a40298123007611f4041414d8592118c0a649cb91ca3372382c705013e03924d9c5a308b629b24b7ca4b05991e8e3d1896e933b28cc36d49938186290a170cc7104a50b3e05d82cf05c1209642c891318a91ece3d9882492bf1ee466f495b85f625ca47fc05d13cd0f3647f83cc92a30a5c02f81e2928b27a42988a34926706344fe456b874a15aa497ca3f14ae279a494c87f14920362493c26913d50dce2c0837313e922c636489331261184e1658613116108b611689ec870b0e1460380c5154a2f845ef8a3d18110f8e1f189f085c70b8c4f344998fae1262387c70f13e108a611489f4924b216c63d462b841e24ba2eac5d513c50e463158390868333ec1a044c58c5613121e9c3d313e9245e42a8ca88f1b27b43c682d0921734ac4f4439586260e52480ccf313d901d642a807491a733944f148c988e63432445cc8f13c521ee61289f090a730a44f646d997ba27c2359c9f50db22a5c35946258c4a27b217ec99d13e90ade17e82b6852b0a7c14a432b92be0caa428c3151215213667589ec8e8708343a1431986322d823e2caeb13e91d1623887c48aef216c3a242a782ea0a9a21ec20308790f0e2bb83c29093006c00b80b89077008400e80b89057116c32c482980860392413c28d138d208e2ef865883d729dc4f841bb894a07ac0dd482185d6171c16a859712e11d363a689ec8fef244c2c847e386aa01241a5478b92262fa2054cb73027e27ac054863a8ed30ee46bd8d7d0d06351c3bc475f8f72291a3aecb5307711cae29f89448ad7305c2b540938126230a0efc9d906f502ce0ef863d01651c565e389ec8dab25a455c46bf8daa1afc48646ff9bfe38d460c408b898628dc25f40858596196c5af88a280f3021403c825480ff022c03f82548d97098c0c34691831a279a0f5ca7f13c104be4f7831303d504b60978c89025a177a327c043148507ae29b81ea8c972154424425f811601fc12f463d83be00fc19a46258c0e2a0426b461793ce0a1c0ab825d147206ca2f6ca3903b1178e10887470bd227aa094c1290d4d17564618a63059116d64898bec87870f0c5ab45b3969227aa15bc2db056d16a616c8b6a8b4335ac3f78b150ffa202c1cd879d0f2e38046f88add166219746c04595852e27aa2c8c94f127d15de54c86a516ad15ae5f989e913ce2f7c3528c76815702ac25c45698a4a14b451045578b462b6a286c9ef0a5e0b6c1a5410f821e0b3204dc9eb0bae0b342e8809b04ad110e16682c7088513f64f68747102100f64f1803d0246039a262c39118a5126617d895516a1124e47c89f2890b0b342ef8a9088df2b4c08e445783f60762222c29716ed10ce5b985f68863260c3304429859a0d7c16c8a1886c70d8c5be442180c2172a1fec6ad0c79058e0b1869087eb1e2c3c8863687c718dc1f143ef897a05c44864281850208e21f6c1570bc50f363ea8b4481ab03544fa43c38f4227a45fa8bfd1a4107ce39581f313d10ef614682110e2106e64f3851102ae07940c681b88757177c1cbc2cd0bae303a1cac31717cd0e461d287a117fa2a64325438f8b121f7a1bec79714390dd64fa88610d650dc64f481df15de07921b7c09f14d5086e5b4883483ff07fc10d8a6a86d7310c551435b814a32620dcc1b913cd0d5e04880e083cf10ec21a81e686830b2441a8b9286670164164430d96de19dc34042f988b2177c3ef42d18ce2135a148c46305210a8667a8cda840710a44f140b9980e302410189e70d4a27a44e880b8853b091c1208112852b029c34a811284f327ac16485ef02da096a13bc05f0ab627aa12eca0913cd090e4f382871415087e5ae89e316de19dc62642099bd227920e3c20f13d505661d287a117fa2a6433f85950fee30b4327839517ee1da209fc0170032006c31d41358cb62bd416540dd8c0a299202ec31300b903562d1844480bb03544fa805d01ba11d459c885913e5037606a89f500ba1e0406e8c1e821f177c16c84c281bb278c065805d0f0203544fa853713d605bc4f9885905a616a439a8d0515de2b5c16f82db01ba03544fa805d13e621645918b3881bb017c14b83cb16ee156c2be85df0d22110405380a50006125467d83d112aa037206cc155099a128205ec9f5135a082203bc2fb157101764f1805d0186116403b89ea80eb1f54662407399f2021a02ec9e308b227ac4f9816f1a7601d406a89f50a6e03c421c805d04221d3c3a880730b5226fc4e0873505f20b7c176883b12aa20e432d832b09b622b45008601169a21441ad881c80e703544fa805d0ea21d3c108843901e211644f589f310b234ec186807500e614dc05e80d513ea01743a8874f0422))) (q (q (ReplayFast.packedGroup 6 0x4c4ac8546980b16246234bf988b22f3a3f7c51108b22f3a1d2c31712e50e86108829f09ad042608483a0846b0e9454c8c05046a19fa104cd4513e2353c6b587ef04112fde2e38442866b0cd44f44bef86120f5431546f785be1bda0f9c1f307552fb63b8854b124a2fa61348bca91c72a64514830a91bf238c46f4a0d98d228a43b2446d88da0b6c5064be58a5e022a488c95d12212f764f588791a4528fe4f3895d147d0d8e1b1836d0bad1aae6088ad086c70d8c355470b93e60f443854bd18f5629ca1d0c3a1020e3472356c9ef0d5a17c41644a3f8c0228fa5e5cc4118d1161e4ff8b7d0b0d2f1e2528a4909412ee64f58c4304d22ed66258c60940b1fac502430b86162a64602823519992ece5c18bfd180a2b3c5f08ccc97472f7c5f081ed159d1e263b08c6f17c21a943c48bde957f1e9455f4b9b8f461eac3d38a7317450e765c1839c96a334bc6054a579a5e304a3e7cd2f0f9d287e6968c128f93287c3e44a0b943e34624b6c96d0f91277e4b68d18925f318c5cd492598c6314a1c2c385187121a61c28c3a80170e1400540c5818a30e23d5c0c518751e8e062800a8ec724bc3b14765925e1d923b0c92f186d0e961d287608f430e943d0430b86161d823ccc7ab059501f603e89ea82c3058450541cb83961e620bdc17b0f45184e5af861287230e4466a48158faa24922c8c3130b211e2e4348a5689b3082c26c45b182e616c2315c45b0c5506263c589f482d706240b544f7862e13da14cc29913d90e7e1cf89f4869314fc1a446bf923a1afa0b4c20b02d1203e06789de859f03e416743c398da0e943d080c5169a0f0c5a8470f8c0a2054407870e949b1f545264bb192e6279a1e4c3c90af52e3e5a987c513d52d465a88bb0947f279c3c08a3e96af165c4db46f580fe1bd25a9cc6d16ae0e943d080c512022d4c5cc8c11171e0f0c5ae8b4c96af2f8455280c518da0e945ab8b5117322e3c6084abf8f4e2afa5d8cb99171e30425d7c7d7111d2e8e6088b98957f2afc5cc4b9592aa2e4e3f0893e972311d44898398971f30ec5394b8d9656247c56a4b8b93d6310c13487b48e3f1c7c4f44b8386161e8231fc9130c7d24ce235893296f331b42748b53018a0e943d04b6b93d6310c1348a1096c30b6c0824b53988627ac00582690f692d460058c3b0f4d2d365b7867707392d2622c8884968f165c2c082fc8d2301743484a0990b227ca3a4c28d109905ae0b5874889ef14fc27b89408a6714cc4f942998f02307a03dc12d13d227ac14c816f141201ec2ef46f98df2279a59ec8370e2d0d6e21c835a957b1444452850691ff083c67c446f884a0c1c207435186a223fa08bc117088211ba2afc65b12e511a62348abc815f0f2c06b80ae8827104c2af840e965315742b1840c86b7017c1ad4b178026003463a8356816f02dc2e84aff95fe06ea310c7390e8218820a6c8a502992c3e029857c95ff040c24f404d859a0f2c026855a956f083c4bc475382b6027c3a98ab68fe324ec3f849fb96f227ea0fdc9e903f624d22f6c9e90a7a05bc579829700be17b249ac9e9052e24d21e6c67907992bf602180410dc12be620d8d1c95ef106c0808d1c918f231c2e549939326278a3c4c1ed13d1070e66b878918fd07060e181c102250126024806d0ab52bd648f861c8ee716fc235857289a331fc6068bd90ee510fe21f853909a12bce4f4805f0a7a2a32575c2db16d52b9e4f180910e312b6e18385bf0a0d17a614385e895b3059c26684bc95af279c4ae86010dc102265a180a3011112ce29f853109652b4e4fa885905a50cd62f68334954714445514ad19a1627bc3e487cd185625b22c8c3170b21289e0a88a1c86cb0d941b140ef824600ec07746a78c361a9a4b7c42505fe2eda380c9f10c1a1c043dc8a268a8f27bc21c896e825f04845c140fb93de04bc189843900be03ec2a34acf93d22fcc3528a7a957f29cc6084ab58f02324c4f34ab190aa27c223dcc6b13d10d26030834908f5135605384d4955b149429689fe954f11642e44aa388c2257a2b5c56b0ec903f63f182cc80fb27a432c842f01fa01f2442c2d90996022a3e5c47311091f263e487cb17b2345a33fc3a50cfd1a9e48186a6952f16dc2dd89fe952327bc3eb87bc822b017c21c8114951b27a40b78ab08d3725b43e68d170aaa1a6a540cb8b18a529fe41a866a8f3307243cc4a7b97fa2a6253cc20f13d529de5dc827a8d7f05cc0bb817b0e9e1afa382c9f10b1a23c438245db813e176a538c42719b129a63ea859294cb0a4c6604a6393e221542c64a5791f21efc36d47ab8f761eac4364a11989e3192500c9ef1a1219b464849f9980e3024397873314011c7e4b4871e935f196c5f349a58e8228420f4cc2d04d2197a0f1c96b163d02ce02b81e903c501f64f5816f0c7a29e4688807d016525be4f782db16e1231e0d386fa912301541a6416982d22242056c9ef06be14f4056896e8fef196c3fb487393de342c06887cc8ecf1fac44741bf935e27d204ec09d037d1cde4d289bf0d691c7e59489e88a1721cc46344b192420bec25888c68847108c39b415f93d21e3c285871e829305240af44d9829e2a32269c9e70f0227e2104c9f31ab61a0c6b28d7f1af62cc458183bb041108fe57384d309b228820d1c23f0345170e2cb87de84e330246038c5718b209c43b385c29497) (ReplayFast.packedGroup 6 0x27c2319c9e70f0202822d0c9e316e60f2c4c94145801e21e40a2457d99fe18ca227c51113ed05f64f9817d14de0ac21acc53d00be10e41ac44158f5e20b21eec9eb183a16ca1bbc307082903460688a54847333841a687ce841322cc59441d98a9a15443354099813227ca0e4c235159e2f82086c10d069505ae4f48059004a2a3204ccc6d0e8e27ac1348c2d18861d443a789e316ba196c0e48239186a312c2a5820917860264634837717ea2fcc0b5897312aa153c23a8541110a27ba0b5c9eb13c62d743a8874f0cb61d1c6168c6d04d2310c11c8c351896152c1048bc3013231a41bb8bf302de072400f81d90bbe1db43b7821113ce2f840b58ce313e228bc591867510b2000441c86a107ba0b7c29f803509760b244b58b4706ad0266636874713d609a46218c2d13c62d743a8874f0cb608e461a8c4b0a9608245e187a1018a2dac608809919ea33f450581d90392007c01087a517160ebc4b6844f1b0e1db43b78e090afa1d443a7865b0e8e30b462189730d4a2c8c4f48b6f03da19dc144457d97c227c46a285550cee177c3b28b6f145e2c8c41c874b0d420b7c4f78d0b0a7e0344689808b199231fc58d428997be1d9211cc7a1046a2e8c3d0823515322f845a68b2312e508260e4801f0e8e30b43d080c516d61e945c58c6d18220ebc04c8cf512da1d443a7865b03b2113c6c385df041238d44c8845b0b02266c49f420999fa282c3198c810f9e295c4d241c98e8e30b43d080c516d61e945c58c6d18220ebc04c8cf512da1d443a7865b17ce375c4f181d9089e361c4f5826918860844704820909c60b3405c8cf91a8a16042aa8e35051230d4625854b19fa08e4104874713d61d443a7865b03b20b340aa89e3042233e42cb858113e221641d585d716ba0ddc5fa8bf303921b2c3ca8bdf1646338a11cca0b155608e21bbc30d0cfe2c8c4b98be085131e8411a8bdf17c21b2c56742398c6632045a88d4f0b4108260ec89eb0e8e30b45ae87a1018a2dac3d28b8b18da30441d7809919ea25b43a8874f0cb6278c2278d8704d2310c1088e090262025c5df8bcd17be15f411a8991164630d471a8b6f18961d942a58bc319fe32046a28a0b0c66295c2aa820881331d443a7865b17ce1d1c6168b5d0f4203145b587a5171631b460883af13c607642278d870eda27ac1348c431c1202642cb8a310b0227c46a28e3510b20a2404c85970e8e1d443a7865b13e221642c78a3113c610940ec80cb13d6084414380410e32234c2908bbf044a24fc5c883cb07561a8c092823916e50a264f38bdf12e625544ad823508ea2c8c4a08199186a2dbc29f85f30dc20a2462586770eca0e0c2a58bc30da61f2467f85af0aaa282c4098d450042007c44283771a123324689880c902707cc1748afb06fe30ca0f9c1f3059920360e18208847308044914225901a204c52340998ea21d3c32d8be713c60764065874713d60844527828700822b9c38c852102ae01cc11c82c7044a127423a810712e60cc404c825c949f1d1c10887510e9e196c5f389eb19f21db44f3897312aa256c23a81990dc2056c17a826514f926967048208933b2fcc5d949238b4e161a2d0cde90b4120064d28c688c7335fc6b484b599922d441a6cbd91a2507664f181d913d2032c3a8874f0cb60d344f7863912d2228c2268cc3131a25fc2b689e710021ffc1438a4715250d363a8874f0cb61db43b780cb13d60cdc5178b230b5618e42be89730d42255c4f3853f0076055c0d989c313e201bc41c82df020b0414527834c83b307644f780cb13d61d443a789e3066e19d4491803b096a279a491c76f0eda27ac06581d913de278c19b8a2f0cea0f7225ac65b12b50f763a8874f0cb6256c2d589570c2d0cde21c8aca83b321242278d8718da032c3a38c2d0f4a27ac13487510e9e38240318de902de07643a7875100c6247c4f184b513c62bd44ab891f12e6185a0eccb5f052e2dbc4f18b5d0246014c5c18d5b169a156c0628a99186a076401d89e70a9e25542a0806483b3290c21283d907ba33d44f88d4517ce19b43418dd70a0a18ac71a8439066d0196032802d03b1113e22789ef0e9e2b54491492d8bae16cc053899c92471d2c4f8444f889e27ac491874f0ea22d0433e82fb12e5248e2f689e6889f19e43a78751168219f417d80cb13d618e44f7844f13c62b2c09183df148612d601d8bb0889f1d443a7867d05f618e44f78b41127a14fc56a800113c6113c3a389eb042212d41d283fb062a279c3a182c9112e15f45df816d110a01cc2ef8c0f098112d646a89e30cf21d1c3a787510cfa0bec31c89eb168224f429f8ad50002113c0658211096a02443a183e513e224b44f789e305b215f44b987ad143203944f38367124524b62eb857d0d1912d617d863913de10e45a0893d0a7e27ac25a832d00b6225c44244b585f618e44f78439168224fc4ab893d0a7e27ac2eb8c0d04f6165c2e884b500b6053c16444b58b2e0d2c2ad82df096a0f2c436892d10fd303e4b58b46981b27ac2eb843916e6095c16683cb02da028c06782c89637082422d8e348afb0a1c4b989e6817f029402f83cb017e15f2067c0cf1635302e6378a0f0ec12c4e29f896913d20a5c0b780530669228e17d888e896f0b6425b84b51625023622c8b490bbe0b340b389b314da228c13d82110e8e02322a3c9ef002a)) (q (ReplayFast.packedGroup 6 0x28046a7421993d605bc10c4845908a2bac1644a0593d601fc57d46e393de1b8c502495188ea22122b3c56713e924c602b8335053e18920e5c53d087216a4575816f06b617b40e58caf12a1216e2678930829b11644f3818d02de21e44ee814d10b6329a570c00b17152b3e67a89ef1a1219b46654aab96722e3414c4a5596ba0c3248ac67716de0c34506480190022f0a1afccfd14010cee47789b8849f093c19d426b84d60d7a47ac7390e8223d22e9c9150ba50d3650f834d14ad12ce22d84b3091a19624e6c58114aa110a48ccd0913de11e448c447f88fe2732546c5051bae34244f78e090f9211e448c855515c1070e67f8d13038529be2c0892894ab160443f45dd8cda2f520c2c021003e03420c1c183030a1772519c017003203424ebc9f107a2190a4aec6b508b225ac57749198cda33220dfc9f50e8e06fa482cd1f046923d65c280b8911b25ac260485b811e0792403c8071895190e321885b14d5220e22d8ba10a62143c56d487787aa18aa2b3c4670acd1dc63b8804c908f13446a7481197fa238a404c74713e9044e621811313d5201e3b08a2918dd1c1e42884668d372f445cd8c110d351b8e38386e282c7058c16647dd98de2ee2066c0cd06b60b223e9c7d717cd1dbe63f8a56885727c442c842a8dcb25544a046df9a0a043a36bc04d0ec2312a2cfc59f08761b7a369c479032512d667e84b48c2b185461743db97de0f6a35dc0a30909044e63781128d2331bc3b84645986a2ed231cc88305910cd60b7853d06690e9618983a48b5f24044fa44b5941612d22d0cc6d0a95166605181210239097e12f8afa8a2727ac2eb8a3289d727ac00b8c0289cf006c00c83cb01862c3a20ac7d30829114623a84eb0893255c30e403f807e01a42ad404b92ae1122016c02d0096156a1f7c9e705922294121437b93d21a4457943458a7e14bc49e42958bbe2fe2127c78f10222f8411a415197e627a44ce8681181502760a8809c847327ac62182691555064e6648a2b16a106461348af08227312c026c2690a9500a62818029001e118429189ea805727ac051876e805327cc4f5800f0b4616fc4f6802505ba00a410884db0cd60acc31583e50b4100a64f1819513d200a401380250cc200ac09080a30ab604741ef829f16ea149a015c00f0b46278c2df846100560fc455b402b801e11842d189ed032a27a4330802b13de23e43358a9d10d606444f38029004e0b742ad8123024e04942ef804d0182001408989ed032a27a4092812711f2003c230819113ce0b7429f84e70a4a30c459787b9058e03e425289f1097a056c19588e50fc220540b883ef121e144c4c48981108e1b5c11c41138116130416f80f902e211444c4837b053e0a5408989f10326056c486867b068a1914388828d049d064e23081930a12131c251445193d21b6c48c829503bd0ee62cf859913fd0e0e35d83d086f71b3c574837b0dca0aa211cc63714c501360078a9d0b4611840b384c109ce1494597887e805729b415984390181003e0ca89e90052009c0158011001e00344fa823908a227ac02686cf0e22278c14f838313de2ddc4f9886b0a5e235c21c83370d5a0a5419682cd05be1b6c4b5845914d90e0e4f68239009a1c440c889e7032a27a44fa82dd0cf612620f9c5df17c902364b58a6c809b27d44f682dd09b601340468011001e003444683830fba07ca1c1c2df0a5e10e435641f3882a27ca046c9ed13ea06540c889e913ce0b743a8804d13de136c3f3808c81bb279c4ae8b4f13b2037416a408d92d22222026c191032a27a44fa89ed047211444f58029004e00944f188f5155e04841dc843913c61d1c16e84db10ee1d3c3a889e7056614bc4f9804d011a0bac0aa897f054a07cc4f88817174e1be445f838306fe16bc36943b993da27d40ca819113d2279c4f782dd0ea21262159c52f169108e64f68029004a0b7414682390eda27cc4f889f513d6136c3a7875100ea27bc4f189f503560cdc19285df08b220e416f87bf1802022a11cc23917d627c211cc23913de0aca11cc9f11a8a27cc3418d5b100e31b44f6819113ce1e04616819517be2a945678c3513d21a945f9867f17da1eac5398c110cc2087c67f8a0b1a9e35946bd86391bae31b40c88bdf154a279c0ca8acf0f5627b43c08c2d14e6304455f8c3513d21a945f9867f17da1f24330821f19fe282c11c89f30d06356c3e883a9077220241d8877913da06444f3878113d609a40ca89e90cc2278c33b8c6d17be2fcc3528b6f16ba30b41598d090cda310c5ea480798da27b40c889e70f0230b40ca8bdf154a2b3c61a89e90d4a2fcc33f8bed0cc2087c67f880703860acc64b48099bae2b7471a8ddd1be620244eb8d26864b278c0908904856706444f3819513d227d43308a5513e2218427c89e30052009c015845909e210e41a7832d11ca1f844aa8a6f0242048c1e585df05d621fc5e785970f720c941594a6f8872156c4f54a5593e606444f3819513d227c416e89f513da25a455c881505f5293e3418d5d1ac927de4f686790eed10ae21589f093bf1e0424740c1818201324d2c9e3071203b459e804319b9248e32d8b3e9167007c00e8017051a1e0404389e2905b04c405c48138cc227a2406ccfd13bd1ebe14381570a2209ce0c682728dd7279c4ec82d50c0a1baa3b7cb81161519ae4f789f30e96) (ReplayFast.packedGroup 6 0x38d46c38c110452074c0e6897684532fd418681130451094e5b78b83169a24145e88c11007227cc34189ef00fe07b471a8d87019a079c08982299ab62a320f3ca95061a2f842a78bf480ff279c03f81e700ba27c20f3c07f13d600e44f881cb8a6211644f3878102de0a5c06189f50e8e27cc569885913622ce44b5873517ae19a44ae893704fa0b7c26683cb037a177c00184e700a6029c2ad8441092a0f441bc8534837b33b42cc84410841020e4fa89f310b2020a08bc4c116ae2f1a03fcb6f17062f7c1858bd11886030c33b89eb007227d471a80cd13e631b46088b9b13e2351442c807f022e0cdc2228082822f1a0c6c38d5b1519020e4f98ad3193e25ac1ce407f96de2f7c1858b5d0dad01f603f8afa80e325543c0833a807327ac0b7845b0b4614ac01c807d136a11c42d484c9022e279c17982170e0e214424388c310f2023c1ce81e500ae00ec0de85bb025a020c1b48a97110e0a140388252837b21e44f382170b46116c20c86570902122c3a481b280e301c4076411793d600e448087c480fb030c68489ef1ab603342828de913e627c401c86831b0e375c03e85bf1c1231b40de89e717c207b45528117037a210208bccf50fae19b40f387ab14e62e6c60887cd14c2045c67087d1162a072c3fe8bf50cfe044c67e8a01143e35a46bf8b3115ba37c470087970afe0e6c2a2862d13a637745818d7b1aca353c6a241e797c208d20dec9eb007224043e2407d9a1227bc6ad80cd13d605bc22d85a30a5614146f489f313e200e42bb86831b0e375c0f38cf50fae19b411489e717c20bcc5528c6d029a382415d885d071a0e2c2338d45195e0b74150869b1c6e1d1c2b282fb11462b1c0de861d045a21344a9865900fa1df424b84c905da221a15dc62b13d50a865f08234829b279c2d1845b04fa219418e831b0996053211ec38d0b46116c13e8ba10902159a114c9eb007224043e241e7908200e448087c513d5062e3c189531371045e71b8cf51b0e375c4f78d090cda298467087d1162a1ff41be8e011be22b745988d7f1ad22b3c6a2408980a6045a02cc20f0b0208f201cc9eb052e030c22d85a300720cdc5bb839c807327ac02c8c6d019a07b44f7866d1a1214146f48b6f170619dc4f989f10d06361c6eb8b5d169a238c3d580390b7e0f0c70487cd1a8a15546ad87d1162a1ff4044818b17c2338c3b0866f1822079c4f5805913e200e4044818b1081079e67a8acf1ad235fc5988add1be238043cb857f0736151431689d31bba2c0c6bd8d651a9e28040898cfc8317116c2df89ef0fae030c4aa85cf12e608a42a089fb1312048432c82df0ae502263e289ea807301644f5816f0b46033422d80c313e627c434182a10112356c0f385051bd2375c6c389ef0cda34246368b6f17061e8c5ae8b4d11c61eac3d38217007233d427487cd0cee2f843b0866f1822298467087d1162a1ff40f685a308b638246a28acf1ad235fc5988add1be238043cb857f0736151431689d31bba2c0c6bd8d651a9e280467e8a79098a2fd42c089690cae012c0c5803504b9079e4e7853110ca09f4577831b0299022617989ef0fae168c22d8297018625542a08659085e167c264812d05be1b144b986d502de14c40c6894506e2079c04442a188b6148a01cc0c300720f6a02cc9eb0b46116c0b789e712aa27bc3eb854115de196426683cb018610bc16f89f100b216fc4b986c50f8901664f589e701862f7c4f989f11b0e0a844f3895513de1f5c2a089eb0b46116c0b78aef0cb213341e5842f05be27c44f9837712e60aec42c898901860a5c08b805300b2177c1ed80a3002a2f7215dc4b313d50a863668859136221ec6a280cd0a0a37a46eb8d5b13e61a0c68489ef0cda2dbc5c187a306161eac3d3867716ba1d843378cf50f8e1f342aa87d1162a1ff43a385a308b605bc4aa87d70a822bbc32c84cd079610bc16f878118da11546088acf1ad235fc5988add1be238042b98989057626fc6218ab90daa312c4b08bf5009a33f45008d4f1aca35ec5818ddd13a618d42bf839b0a8a18a43c983b70ef20a84270873d0c3e1882366c45b0a451b164c4857393e621640b785a3052e045c0298a050bbd159e24589fd109e20d21bbc88306ed12ce22d8522873b14f436f422988b61f5c4aa875b0a822c4c41141cb8eee2c8c4474145873a2a6206ac8f311bd03364f989f10ae605140df822910a214f44a789eb08e221e406685770396159c52d893f17ce11d425980d48acf05144f981bf13e208a429e89eb0ae603342bb81cb17ce27cc0df822913d615cc428847110f2168c2b341cb8fca196c2fa86c50d99033623888510396033237ac29f1959072e06181ca845327ac0b7814513de253c30e8475122608a203cc079116e1bd2366c7b7129e26ec42d882a88e715543f441cb88e6072a238c47115d515ce4f5816f0ae6244c422457393d627cc0df89f1137615cc29e89e70d9a20ac2678910908b11d41144573828a27ac4f789e70c7e1f121afccf506bd05164f981450b7e06fa243c85110890536233814c828b05140df89f2828b11844f58531105605142b98ba1090e27f22b9c20f0ae5051629885a302de22bc18e831b0ae60f5423f81448ae714c441585a3091a15ca579c25119812bc64b58d07011511f60c6829708f92b9e67e8ae695d319e40658b7695cf))))) (q (q (q (ReplayFast.packedGroup 6 0x14ee506856a85c30b844f64009920e0022082c10513dd0a8629d82a08b9f05143c445cb875e10822d8cabf0841111e08084468b5327d44d089bf0d6d167e44d889f0b95166639b89f48aff27d4438891b05f9151629e873482a305442a245758fce1c6a0a2c145039115ce4fa86d115361ad22b8c9f1135a1a122b3ccc9096a06140c18adf0225150e03c8c4a879327c422d85a30a860f222a2cc4b150114d63f2893e8a6719741be451b973a2852257c05d17c1020e61689eb188609a4041449f813e1c02041c08317850b863a7871084a716fc230857083df146c24f84a50206137416640a993d605bc4f782ff0a7a017c21c834f16e204fc12982e1015216cc1ee84af0b3a169c05181551252163c0f74523925a27aa273c50f052910a621489ee856b177c15a82cc8503098414044d9960213ac04c8ca483b7076c13544bb8976297c25c44d58f721fba262c85913e5122e6648193030a28cc0d6854a890328dc1ee447d92ae2f8a211c94b12c62a1a20ccbe107e50d7e6308be9125d05ee3df817a8387070c6a741db83b637b216ac41f0f660b520edc1db1bb909ae700826a845327ac1af8771141e08a21f9cd090bba27ba1cfcaad0a0d0d7e02689ea83931e840e4435d90d229ca135c3c30dfd08f601a812e83df0d7413581ee843308644fa4009938200220e1c1c306bd075e21c832d03ad0866435839e842f0b6c25f41fb8ce6245a08fc05f023d072e1ac839a830304941ae414d94862c1c55940cd890208d205fce090f2d020e634882d141901c64f988bb0a6500e64f9803913e2192c04189e700e227ac23e816f052e14c44f8803913e6215464f80c3017e03342df814c819b27d419487f115a626c44db87351272257424282df0301020e3c089f1007227cc42a8c9f00e202fc041851113d61c44564867b1946085c2df8219106a24ca041c03913e601c44f8805d13de23e442a87810a62327c04189eb039605bc2d1842f00ea0b7c4aa80cd10721f12066cad50d821be437181fb041e192205fc2110e8e27d44f585bf0b46106411e872480e327c401c89f30c9601c2059c9f5137e2b4a041c781091501c60418039018601c409089eb0146285c1ef80970fb5020e01c89e713e2020c4f98855155627d2041c03900e204844f580a3052e299c1f883f70c5501c64f8807113d602cc19b8082816700e44f889f300e20ca44fa891f10aa2cac56a807513dd01c6038803913e627c442a8c9f13d60a5c0b785a3019a14f423889b30b52043c05f8caf0165033601c89eb018601c4066862f00920fc41fb862a819b00e44f880cd00e227ac10b816f13e6215464f89ef0fd623e406188e504320bcc21185a30a56177c32c85c50a7e14ec16f86fb0692212c1f9821906620b045aa43f3859e15e42cb85750af62884175855b059a0fcc16b8638896f16044cd44b38a422fda245c29f0d9d01c6038803913e627c442a8c9f13d626cc2d482cd066f030c19b407193de01c44f544238b46000c2ef86590b8a14fc16f88c680e3168c0b789f1007227cc42a8c9f0fd6279c3c0895500e21d6c2a0896513f6130421182df0bbe13542734481945229ea233c335073510ee4ab8540828b0c2c51481448847279c17186c708461be21cecddd0739108668489ef0cda1f321edccf515cd076e3138d7d03b50ec66bd83b087872b74401439d95ba37ca1becd6b1b010de66b487ec86ef1e8c3da43718f4a1ed21b4c7a30f4d002e00587a686cb1e943d343639c6a202a1adce350f3d0d6671a879c869b38dc405433b9c6e1e7a19ace370f3906f604f86b083032ddc0de417d830205f2170c4b713d505860bb8160849f093c4f642bb8c8627c2150c5bb0b3d012e288804a851f0cd44f4428586ca0d8a129c2ff06b105ee0bc817a845b0b844f5422980f21d8a0f3c78b13e5074e22f84d8839b19f42d841158da6246203cc2350ec100e603c89eb007204540e689f113ea1d1c4f98859167215dc6518b231202170449889e6839b27ac08a853d02de01e401c89f513e624044f3885113e22b4c42c8b39193e020c4b5873516460b6c31285ef0de9045601c89f500f227c44f98ad310b22cac59c857713d6327c4b5891f022a27bc30a8b2300c627cc4e089bf13de240c3a38713109a08b43c1873509521bda08ac9ef13e615dc031893916fe0b7c5fd407f95e2130203cc9eb052e030c0b7807f00f20cdc1ad84450a7a045442885df112e1304442824919d101e64f8807900fe27ac23e8b6f17061e8c5ae8b4d120a1eac5e887a71a8a074c4f5816f00fe01e409180c300a6156c21a843b007227d44f989f110b2327c569896b1a8a2d7423e842506060a1414788e918da073426041d399ea1f1c636825280f327ac0b78297018600e44fa874713e601e422c853113e22b4c42c89b112d61cd44ae8bd70cd20b7c0de848480f327bc03c8cf500fe07b45b78b8316ba074c5a6890503ce33f4636811283a727bc03c866d16de2e0c3d18b5d169a24143d587a719ea2f443e3807f03da00e40f387dd12da34245308ce113e627c406686831c12141471a8d871bae28041a687e9162a1f0c56e8b31196a35fa03cc07f008210944f5816f007227d44f989f110b2327c569896b052e030c5ae80790bbe13046a28c6d039b2dbc5c18b4d120a2f445c7803913e60334341807f03da) (q (ReplayFast.packedGroup 6 0x1c8c488824d06f10e8e6eb8de90a0a0e8a234c0a713d6168c11643238f1e27b206ec77f01b906563488194863f2964191831f08d102c60588155178d1c6e4f585a316e506a64f781a911220b3237ec07313d51a7e15980728b8727ac1348c43185a2e0c0628b6b0b85018e4fa89ad00c630f43a8886717ad00e601c89e28c8b0c2c4f48bf30d4a1a7a22ac28d08a917e62cb89b10bf1170e185864484eb008400e8cf704e90d8e6a2868486b33254402836306b20e6a2bdc6f11aca1c6a0cac92718c1013e18e8195009d0a7611a88e118a230b414e867e8a87030c097446380ba2fca223c12300760a1c5498a430406291a21ec9e70a2e01040d943f59196233439643e3812e048438b438f96da139a12ec9e70a220972178c52d08b2278c1618c85071e15a2161c45913c632143ed85c3148d0a7601c8bf2844b010442f829c83f3089438c40b78b022c5a058c0b1016d05065de8103089d04ee0fc8462807300e44f6410b8276050408542538b02094a15fc9eb13da27bc01c89e90a920afc31980c30b7e18ac5b48bbd050e21dc5ce8035101e0c942ef42bf83d6030c4f9866b13de1f5c4f6803913d2207c4b485bf13e210ac21e8a0913620f44542831d10f62ea42208a90853b279c1438041114d07ae4f589f303d61f12125c29d024e04946188a21165e111a0f5c24b13da27c42d1803913d2150c4f3876113661d1c3a689b108b62154472818b13ee108c0618439066e0bcc0f589ed007227a44fb83370872030c3a3874d13622154472818b0fc2108c33d867d11ae0bec24b8b93158e0d1415f82ed058622e408783e315d2102c3d687ff053e0a6c47486bd0dfa2f4c390857a83d7231431288f308120a7c1fa82f116ee07ac15d86350bbe1ee424b85290a72155c3a282dd197e33023b0c9ed007227a412589f10fc227bc40a80750cfa228c3e2449793da1d1c17d874d092e2b1a39fc3a116ed150e3f0854312e50f264f6878f0e7d092e12589f2849f26741278b6e84971d8429785a307921444230876313da00e44f485bf01860c4c21c8a9d142a27dc0c78b9d0c4a0cdc20b863515d2102c5388be5136a06b4125808e8ec327b44f889ef11f21f5442a88e5007227a440f88c5102a19f43b087c4879327b401c89e70ec61e04367821113d218cc4f888e5076b279c2df83c912aa0ed23b8cc670ee11dd608a8bd919911dc63b78c2b09a118a63148a2b0c4d1d8e4f987630a5e11ac2d189ed007227a43c7829f0872030c19b8ced0c691d8e4f787d513da00e44f4881f13e2239440a80750cfa1f143b0c9f10e961af4215443f853610fa39ec4fd12021cf23adccd11ab635923a4c29f09d5139602080c3084a0a1c2728581025e264c0d982c7016a1292360c59b0d811cf614f8b768e6f071c5b9472781961f6a2a1c9ed0a862aea392cc670e3f1ac46158c5e8e370ea466884668e2721644f9460f853e183a342c59b19921a12383c3cb11a508664f888e513ea26c441c891f0f5a086444f8a6289231244045461991ca21ac56a8a4c86b30d6428280468c23133451e443d93e228244d889ef10f6107c3de83c10c22186421589d70596291421e470587a21c12380c04500d6019a37fc9d90df1042e08589fe8def08fc1c946e38bbe155c16446df8b3612d4342cb150de22cc4233cde90a0a072a1c3c76f08ce1a141c34393936a2f940b383928daf010c59b46d38f7225c2216c91d08591b360b8871e8c0b294431a40bf96621dec05f43b593ce1814393890907691a7e666804c8c9314440ab8aff0fbd18d6536810e876b0ed44f3446583922fcc4f4868108c9041e08380fc8a8719ec33e82fa88cb150c5078c50876b1814232437d876a293c1be446383e20b320d6c2db07f9052623188a50291061668484790d3d018e0318c3c830706140c181ad10010d6e324880506b60e6c1ac86350a0a37fa005c38500151b1e434800a8d8b0334434404d8d2201345e58924835b061451981ac8d0b1bc429986830d0904ae2ef88e902562aa21bbcc4313d609a41bb46c18de20e1a34fc9ef0cda18a22d6cd0913de319c34f40bf960a02fa1c3cb151662072a1bcc5ad13d10cee3b7837906762c546a387fd0d060e1a358c57d108d18b6310887d0c59072e5e283c3039519be4fc88d10e59070e68481c283970d8c02381ca8747361c5988d5b074509c63d081450f5629cc62183ad0a861f741388c60817f2f144d58dff100a02fc337469f8cda1dba19dc76f18be119c299833a8d3719b462f46859a8e317a339c145100d19be31c862f07350e8e5e28d65008e2c1431789ab074637fc31c46698c5e18e41d144679ab618b21a6c90300e10cee58a8b3106750cd664a8805069a0e6c19a8505008d0e1e378834d16620e1c1cd4391985a08a219dcbc507860cec0238466870f2f14023833486d70e441b58cff070d03363d080cd039119764ce8b8310210d6e701835a817f380c05f46359c0618d219dce010675011e70080be808b011c02246499bbe37b2321ccff141518e6704869e869b38241a643639c120d8a317ce090f350de667083788c5b1f3c1bc45558aaa0de2314cce10fa1189e3e787d08c431f3c3f4407980f219ba268c4d114ad18562688d508bbb0a3438845cf9052278a1f9c77507e508a62e7822882fb05f44f8425384a627d223ec51108f9) (ReplayFast.packedGroup 6 0xfa42de83ff07ee16e401a89f50e9e176c4f881090b2e25ec0d189ef03ce1862084c9f513c627c447285db01b6027c3a8874f10d6030c0c389e914ea19f42ff82b118f2290a01ac9e313ea1d1c14387510e9e084401d8035013e176c4f880db11ca01cc2cb8a750cfa23944fa8747042221ac03a878b13dd00d64f189f50e8e1d0c061821103b6055c01d8035050e178c11d82cd04c2036c5b48b3b02120b2416b89f117ca0f044f741db850e0f8a03bc00f07d2278c03b80c300820484521407793c6010400785b907fe16f41f480c113ea27cc06182870e8601dc4f1800f07fe1d0c14380410b7216f41f480c316d2076c18c81ad16762f9411f80e683b727c44f980c1078227ba03bc0db00ee08443a388d30d4604941e58735040213744bb88a505821fba03bc9e301b6116414380c311a60c0c1e58071847e06840f281671119003e06089f313d6003c4f88279078227ba007cde913e6030410c82af13e227cc10c89ef11f237a406089f510d601c41088243030e27a44f7896908b2141462189eb13e6278c061867717e62d743d081c90d8a2f4411e8c2d050e09a4078820d11c231b43308c610b622dbc18680770022003c01a8033157a0c940d082f9044203b203bc9f313de2d7434182111a12375c4fa886b1ab6061c5f989e9185a09a406d85ef045215ac56f8001030a11e45e18d4500ea186433688150eea070c33e89210de2359403b8bff075233445f083ed178a33d40ed42af855e27bc4f9823d13e10abe4f589e3185a2efc06d89f11a8a02e4122427993e227cc4f180c313ea26b443587b70db2230457d844703c714bc22c81e30c6909260df89f2848b27ac63689e304d214146eb8c430cee061c5f989e916ba0724470854b1ab627cc3418385188627ac1348a1115c230441d784210b36246437883a913de27d403a83cd102a19f45b7830d0472070c6b28cd1178a09ac4d583b10ef2126420c423d93ea21ac5958cee8433061c4f489eb13c627c410c82110cc208f210cc9eb018227d443589e313ea2394297845913e6192c19b878b15a60864595874712d62b5426b87490c6908f619b83190872116454e80c301e217bc16d8be50bbe32142058a708347278c3a382870ea21d3c10880db00e627c408cc1ab066d030606089f30c9627c2060c11912d627cc4f589e301820c641228b6907a90306230811912d627ac0608b9d0345030608c89eb13e6083c38d824313de061c4f489690faa278c061896b050e2da40d183e507aa08f44f18b6913e22ac41f883d5006a1bcc06080610282167c59986d8848b278c18c847713e2030c2df824305ee035c58c41a38b7e2ada08cc9f313c627ac1078287023221bc1f283f1080227c40d182450232278c4f5838d07162da41fe424593de1694460846b0e362da457d83d5006a03040a087b71666288c07241a38232278c1c6838b13e627ac0c389e90cf21e3c122811910de27cc47e82af13e2194c0c389e90f1e0e341c589e3034627ac5b483fc834727bc4b481a2848b1a9c4f78b6907f904664f585bf0c55035e42a89e303d6083c14385bf030e27a447583df08c22adc2c08bc101c22a8c122824901ae291c218811884870fec4f189eb04371d0c10d41e586e60be20c3c18713e5013e064804e830f27ac13c824313c6055c4f882870a2209cc06d81e50416083441a8a4100ea032c432818707d20f8c166427993c627c432582788487079410789f510d608444f1857312d605bc12181e5041e0f044f8424393de214423685ee83cb278c14381e5062e0c1c18e83fb06360f9c2028407048610742ed85cf13e2253c4e5424393c600e414380db02ae1444148827301222f320f2c8650b7e0bc412189e3050e12ac06d81570a22079413983aa895727c41e0c9f5082a1f5447c8b450c32205433e874f13c10bc64f18039177d090e4f1824304f327bc29b8337018603ec02f8297088a058a121c679122e27c20b9c017003a007c043413993c603c40d0813910d627ca09cc13911ca27c209cc13913c6030c07881728343278c09181210ad2162417c4173988a1354178413993c6030c3ea852d0a4a11644f680db0a22055c078842511d60f9c1f2841b0b261d0c5be81730f722a9c5fc84ab027212b4149840b0e06030413c41738faa164c2ad806108b214c428889e30e8627c4297853f16d2055c1438243059200044f98619102a06841e0817310862084307849913d1183e4e182cd05d2183c5a142438faa14fc4f182dd0052090c4aa807710361d4433d86ef0e21036e28889e3050e03c400d801f08b22da4265829505f227c43dc80f9057a165c2c488e501b6291c04588c30ad21e4c1f2874316220b223c9c9e30a2227c400d801f052a1ee422c80db01e2132c07c808b16d20af446188e505e11e2e1598511050e2efc34f8bcd052a1d7e2cb875e8f1316fc31589ea8937010c24d477d96de19dc0a2476397c20a72337c38514e509762b88613008609721fac3f50cde233c4fc46d3894a128c2cb86d28ec31a34118859704221ad239ac15701e2161a337c3f50cdd0d8e53083628e5b14f444246b793ea1adc16c873483af27bc29e805f12b2075a391c86b13e91c8628784428d870cb41e545858d4a27a2267c9ad0d861614488845b099e2f4a364c65b0ae323643094379941215c2126c9e90d92))) (q (q (ReplayFast.packedGroup 6 0x109404a89ed01ce19f433d845911b6235404b8a1b13e202f4043875f09cd035e33c89ec812b11844f6867d0cf6035c2fa809481af032c21280e7005225ac2878581010e273414681c70e921b3a04ac789001e279c46e802913da19ec33e89f313e211ac444853f0a1e2b6c2df8307084a25ac46d80cb07e20e2c1c6888313d225a406b87b10e3a0b7c3e080950d59035e56a80d705ce21dc4f540e782462b0a06dc77b0eb9021e06584250766021a014c0290f8a27aa06bc9ef00b600c401b84f914860efc4f5832d0242083c21940c186020d9c4874033859a2bec4f5402991b627b433d867d011603040f588dd01960bec4cf859701b6035c3c483f10aca15644f989f1104a00a401980e713da236c33d867d01160bec06d80d7001e279c4f586d51215039e4f7852f00b6039c1f289e303d60a1c4f38955051a27b433c867d0cf6032c2a880ef13c60a1c4f3895513da19ec33e82fb129214fc1c6838b00ba23244f782c9068212640b589ea81df27a424c873713de27ac15983370bae0f2c50e849b1485039e19686fc81b70e2c3c440d791b627b433d867d011611ac17d899f0b2e237406b855907aa27cc4f882e715aa19ac29787ad10da1f040b689ea81af31d423585bf13ba27aa060c8db13da19ec33e808b063a0fec18d840509fe22ac06083d3133e165c4ee89ea81830bec1e9408b964a27d2043c03d12521c82007c9ed001d01de3a7866280e3175c1438a27010d003e4f8803f001e165c5ac89ea801f278c01f89f503d60a1c03b800f08c2113c3dc807114462652038c20f13d5003e4f989e30f6e00fc4fa81eb00ee003c0ff88170c96073c1bf864d0b060e02024c265012e1d8201fc9f308b227ac01f83f707d2144406b89f100ee003c0c389e913c601243a389b117b603044728a51114222a403880c30242127c3ed40718bbe01c41c982eb02a618444f7853f0faa0f0436987bc80e300fc1f489eb0092035c3a383f7018227c416682b3047a27ba024c459009227ac01f83f707d2039c4f180c304860a1c3a1814b00e2022c4f889e3018600fc1f4807111ca27ac2dc85bd01ae01dc1e0813901b60f2a045c3e313de0acc29781ad01f901c64f589e302ae0a1c06b89f100ee003c131808b135a1edc038408b82ae27ac13189e3050e116428880d700ee003c2e485c70f72165c038ca23174e22843b0404993d600fc2dc85bd0a22039c03b89e309f603bc045828702ae1d0c4f980db114a0504091812502420f2c024821100e105064f889e311ca00fc07785b90b7a0fa406180770273311426a82c2811727cc01f84f313d613ec4f889b10e8e294430880d717b6278c07785b90b7a0fa40618077001e228409c8511047e0f2c04580f909460dbc0ce819f0ccd04e63ed809f14d503be01f84fb09e6063c4f580e701ae27c44f1874313e622941e089ef035a124418840498246049c1e58073179a161c2cb809f09ba0b145e7403f93d600fc4f983df01de27bc54e80d713e2278c061807711ca0f0402480f1190a0f7c54e845913c6030c143815701e20f8c3f787df01b60eac3dc8589059a08043f982c2809300ec0918992807f090c0c389e901de27bc4b48459153a039c4f180c300ee003c053841711d6109c534812b027229c40918049064e00fc08d829f0a0201845b185cd0b3a05c425e84c105be124c1a4413981de090c4f780e713c6030c20b88eb084e109454e841b00ee29a4084845901ae27c44f983c113de04e43f782cf011504ae0a3814314c9042661f85de81df14441218459153a039c4f889e3018610e44f98b190a5e2854213841b031e192c19b8743035a022c650812a81cf0f9406b89f113c6030c03b800f01e2039c3a389b117b627ac54e8c8513e609243f788a10f722e9a073c45913d603bc6a28c2d0212278c06183e501e227ac0738a9d16d206b46428be48213036c4f1828707ca030c1f180b901ae27c46f4824481df035c4f88077001e26b436c89f31142281a073c9e300ee030c4f880d707ca27ac143820d01222efc4f980ef179a036c1e081e313dd035e4f580d713e2158c2a88565071a0e2c5ce89e303d60a1c2df80770486239407385510aca278c0f582870bb6055c11940e7828214440ab8aa3157a26545df81bb0fc214fc52389551302252206bc9f313d6042423089e3018627c40f581410b020a1c10780d711fe01cc1e5803b01cd04264f185bf13e2030c03b800f048604243a789eb01ae2c644f785750c3104264d686d911422092060c9e30186003c05381230f0a1abc33c8327053e1b3a03bcbab13e100d61088b72801f27ac06089f513e621ac01a81db0d6a25ac359847513c6068c01d8a1300ee003c2dc85bd07d2030c1f181e70bb61f6c08489ef078227c20f3c9e30186036c2888c85059a2b6414a8393059d076e4f181a30076284c01a800f07ee0fa406080c3030e27a42cb81db13ea26c44f841db83b6007400f8121012e021c39381e7074233b20edc597018227d44f889ad05f1068e01a800f0b7216f41f480c113ea27cc4f180c3050e04bc0d185db01b611640ed81231485076e16681db06e608844b58b7283cf19e433141db8fbe055c143812f03de137c52141a3850e0392084c6b30d6a11d44b586f6806b003c2dc83f707fe16f41f480c113e6278c0618287006a039406089f3001e) (ReplayFast.packedGroup 6 0x27c41a889e9004a032c5cf887513e614bc01382e904ca0bd401687bb13b21be2016c9ed0cea20e426d402781e2279c4f983130c6a05ec41c82df0f7628e43f18441086e194c5c386fe804b27cc4f689e300460f2403b8751035500464f18011018500564c886628023013c4f6801113c616fc00a80270822049c21a841b071a11bc207831d004a20d433582e716be290c2ad802d0e01009e00889e313da27a454e820f13de168c23585bf00d6098c13082670b0225e407889db16f60e345be88e9155a25a451c84c102e205b4123824108f620d41648507004e04741e580f90a92129a035c9f113e600444f182bf13d2030410785810ba2055c4f6846b0b4616fc4bc838d16f6021c16482dd012a0bd43358015141227bc03580eb13e228244be898904ae05c448681d514d503ae2d281e1093101ae4f489ed117e22ec4ec806b0ed61be2035c8bb117e01ac0b88256802b0054060c20f13c6168c23585bf13ce2da44bc8b7b071a0fba012cb69063a0f5410d4015802227a44f780250bf6030426b85dd053e03ac00a801113d227c44f785fb01822aec2ee8a09041e029c12380ef093100561e2825904c210d44f78a9d041e00444f189e90b4611ac2df85490b0225e407889db07b22df44e28015059e28e2075c01113c600944f489f113de17ec0608abb009e17740b68a09041e16fc075855101ee029c1238237037a126207bc01113c6013c012816d0b7e03ac1c688350826106c21383d513d227bc2fd80c109ae0a7c3318a9d08d60f14305812b04b22df40138aad0a12141a077c1bd0d1903ae3a18a7e818327b433584da804b168c00889e9041e27b412b826704c22aec54e89f11412278c4f7846b0b7e17ec33584db09ae177414f83cf045a029c012826704c2109c20d8aad16fa131c2604025818210d407b87171326089c0de877305962dec1f582e7059203c44ed8025073d03064f7801113d217ec4f6866b09b627c4504820f009e168c23585bf01821544207883505ce0b2c0de814f046503062df8978809f278c4f7802313e201d44f9401581ce13ac06040118b7e013c008801510ed035e5c482e2809f23242df804f001a21da027c03913c6083c0b785310b4611ac2df8cfb106a0b24283804f04fa2bbc2eb85810455033e565869e818311ac28789cc8047008c4f5406b83be27a2011c0230cf227b2022c9f11176188a011c0450566008c4f6867d012a1f12022c02313da00a4022858111fe19f406583cb00d60cdc04a80eb04a501ae2c088ff079611842df89ed0422175c1668087014603042df8439019e01aa060c0950b46114a04ac66b09b501ae2d18656808b008c4f6800f13e627d433e84db008a27c44f389e900ba1d2c4f74045804627b400789f50cfa07f44f38045066e12644f74045808a2dbc00789ed16ba008c01489f50cfa136c4f9806b084a27c43a58cf51a1609a45c18c2d018a2dac62189e30cee05144708c6114c20ddc3e3896d1bae27bc4f38bdf00ba1d944f48bf319561a946f4865f0a0a27cc6ad87710d0618a437883a9188609a45ef8c2d13ce1a9432f8cf5028a23843b28cab139231b41f986151aca1da45e2826b13560ec43bc8d4480d727b433e802313ea136c01481fd0422236c46a88d713e201ac67c8b730b2e25ac13d817d054a0aac2ec83d7151d01ae035800f13ce032c46e88db004608444f6867d0eda27cc4fa84db13e2235416683cb05d22bec52188c1012a27c43dd87a913aa25fc2c6409593b206c42fc87ad14c501ae00789ed00460acc0fe80d680cf10d42ad4045808a019c4f8404593da19f401189f509b627cc022806b13d2008c4f689f30cfa27d426d841501f501ae4f48297004627b44f9867d13ea136c10885130afe26b44f8406791ba008c4f689f50e9e19f44f981fd105e1e6426d876d11b62354065800f13ce26b43d885750afe21b44f7896b05be227c151803506260cdc3208a190182279c16683cb05d21b5c5214045866e10544f7403389b627d2014c1eb1011008e4f5800f012a27cc014896b0196279c07889ed0cf219f422c80ef01fa03bc4f6867908b203c4019802912d6032c00789e70b7e07ac1078ab70b02162c1f283f119f2262454e8023079608fc159827d13de1b544f44023871a0e2c2c08a430ab6008c1ea8291008a021c03585d70566019a07ec9f5153a03f403e89e901ae0acc536852f08720b342ad80970e7a2d0c205805b053e1b3c14683e3179a29c433285ee80fb09f414b816f00fa177a07ec9f513ce048411f827d072627a424c89ee81df27b422c8679005225ac0658aaf01de16fc0758ab681df003c4f68679066e2abc04a80cb01ae27a4298829702de014c032855b07be290a075c3e507e200b452140d793ea27bc33e849913cd025633d89ec810f082c0ae403393e2032c21280d7012a27ac4f680e70cfa19ec54e845911b602f428780f1010e0a341418125005202544f589ed0cf619f446d80bd010e0a3428780ef01961094073845912d60b1c16080eb005202544f6867b0cfa236c05e82c70f72021c065842501ce25ac46a8597043a16345b98ac5006503ae4948443079603ac2f780fd09d504965e784e711d210d467680fd853e1b3a043c0f101de032c212802913d6039c22c896b07660e24043838f024e04942c482c7155a184416640ef8196)) (q (ReplayFast.packedGroup 6 0x26d2017c9ef14da0cdc1878439110a00bc31a83cb0672028c08d402b8d9e0a7c01586350bbe0cf42ab80a512b101a64f780fd00da01a404382df107227c2043c00913da00e44f4845b00021ddc59186a10a7e1d1c42680fd13c600bc4f5406993da002401c89e90eee2c8c0348025001227b43a3803913d22a2417387770ce2170435e8b230d42258c29f878f10a6213407e89ef13c60c5c5f8820913e627ac2d1808f007227a400489ed0eee2c8c350896312ce14fc3a3878f10a619c442685c10e9a0b6c043408f811e18d400189f108562824476849680d324fc4ab89eb0b4627cc00489ed007227a422d874715120b9c48089e30eee2c8c350896312ce14fc426878f10a619c42e080fd0e9a27bc04a828d13ce27b44f18785104e01a401d822f0365025631a809505b6021a036c0250aa61564473402f93de27b425c816d012a18d43c2802f00da041204ac9ed051a149c55a8879011f0a344f68527156a0f5404782c8810f12e44f88171141218dc24b82a911da1d52040c9ed01021d3c3a889910012157c4f680810e8e084404a89e7132a02d2040c02513c627c404380811362282401c89e901fa00244f1854f089607e44f3408793de2f22040c02513c603dc21280e5023a03fc2098b290102154c2db85bb13d605bc29589eb086a306a040c5051bd2002401289ed13c603dc42081250c7e375c6c380e5023a35142128413081a356c4f880ff0b0227cc341810f17ea2d740668c6d185a0e145398b29024604ac2d8859b162a1ff42ac8d09012a02040588c1101de27ac621826902de23842a581150de22cc45e280470cd237fc4d58b051aca070c5e1891516461f5c3ec8857010e256c23481bd138d04ae1a38343085e27aa092c9e3004a27bc5e44123801220fa08ec9e30185039600489e301ee210404a83170b6a03941fc84030c5627aa072c9e3060a0c2463a8581084a020407289c701220c7a072c45b14de160421289cd14fa0c840a780e501222962087c0250012278c07b88411792153c4f740ff804a278c2128565042a03fa07bc00913c627a407b80251792153c4f740ff8426158466740fd93c6030a07bc09513ce02d462e8994816b278c04b80f713ce010404a81570a4206cc2c0845b178e0e6405a89e313ce0104212899281ef00244f189e70b0203bc4f5820f01c2027c07b8be681f705a424340f78ff61cc2077ca0913e1025604a8a0913e102564f180fb01de02540ad80fd0012278c061863f0b020a342128a4908a212840738a6f099603dc16640fd8012278c061863f084a116c07e828d01ed03f607389cc81f70a1c4f340958012278c01280ef0c7e27c42c0828305160a1c146842512aa187457e86e108ea26444c485dd0ff2290c0cc8a6f024e048c1e5812105f602542658a7d05ca078428c814f04460ee452c84130b4a2b8c3f940f7801227b44f5820f0b461362077c02513c627bc5e440eb9ab61a0c62d40cf856227ca012c02513e1032e4f3803b0c2d02be29f86a0804b02bc01288dd13da19ec004867d05f6116c2c0893f0196132c4cd40cb93da009433d80090cfa0bec46e80cb13c60f2c49f845b0b0225cc4cd89e7188a0f941f4862b13d501de1f18136804b00944f7807513e5009603b80110b02278c07580cf0e8a0af44f5820f0b460cdc012809a81d701dc21c87e10022016c4f580df8012278c061845b0b0223fc2d183370ab6048408785df0a7e266c4a040cf88b601dc00889e313d60cdc01f80250dc5030605b87cb0591009600f858113d6168c01240af802216044f188ff13d502862148017003617da04ac1210246110a03bc07713d9021e166844308762bba03bc64b13e5002600489ea808b279c0c7804480d7338c11c4025841e01c404d802513cd013e4f389ed051a177439484db039a180427a404593c6279c1438648807f0e343a1402d89de2fcc636867f009900964f688b3160100460f589e2801327b44f18011062614bc2d1846b0b7e27cc061843913e20d444f4800903d6008c1078581156e33e40128337008a0f5402d8075004d002600885bf13c6218c5bd80090aca00b428489e306262edc213820301862e7c4f6846b13e20d444f485a3087e27cc01f84f103a62df409e805b01be1bb2022c16d010e099415a40278d86156a004c9e300220c4c2df89f113da00b44f3832b08d625545db84270406218c2b2843903b2030c5cf835113d227cc51a85a3087e00fc013828d0efe01ac00489e70efe27c4195820313d226b4489869d0c8201145d6875315da0934375400980ee27a400489ed117a22e4576863702be0bbc0b8804e80ef01dc4c1897d0cc61a3c34586dc80ef2ea453587b9013e129c11b826111d101ae013828d002216fc4f989e3062627b423589f106a227a401688630aca2edc101803f0872076406180ce809f2df412b4027802216fc4f989e3062627b423589f106a227a401688630aca2edc101803f0a5e279c4aa8b7b0872076451a817f009e27b4008802d062611ac2df89f106a227a4191884d004e181a027c04f169e26f2027cbb7084e030c5cf84390b4610fc19b8109094a129c0a7813d00b6156c07f80ae807f279c4f6878101420ed2016c9ed13c60c4c23585bf007e144428d8862804f27b433a84db0eda262c4c885bf0022279c189820f0b0211ac2d1897913c6) (ReplayFast.packedGroup 6 0x2e0c61680c506d213a44f78d0b1b0e279c5ef8a73182225b4530802713d22fcc32286a5139237a410f85050ee22c343108b150ffa27c46a2872506fa2cc45e280470c5e0e6c31c8dff13562c146ad8d64804f00ac2c089e3041e33e400a80c313de10e402f853d004e0c5c06f402f804a00244f18015018627bc21c83370056083c489894f005e244c01289e3018627bc21c802b041e0a1c4f88a09135a055c2c881d90826334c119402f93ce0e9439581d90b4600bc012800913c6030c21c89ed1226279c1d28413106e27c45048bad06560de413f89f311760374576402f93d2111402f832d013500564f889ef002a27a4017805100ae00ec4f3828f053e01a2028c02f002a27a40b789ef0a7a168c015820f13c6116c2c08cf9056a1bd4034403b801227b44aa85ab109a264429a84da805f27bc00a89e90b4600ac10789e3051a00bc2a6855d0076009401785bb0b6e0a340408cf518da00ac616801517ea002c274838513d2342c4f78d870012278c00b8019109228cc02b887300a227bc00a89e9005e15742a6828d0056278c03689ed0012253c48985350f6e26b4001802f0aba0a3400a89e902de27bc29e8a090056278c2d589f308e2196426d8b091162133c1e88b5f0d0e2e9442b89c7191a024c31e406d93ce055c65e80fa80a3375c282805113de14f410788510f9602dc5e080c112b20a145b0405193ce2f7c2778de913e629cc3418d5b0cfe30440268a61139218a43b78b150de21ff45988bc5008e18bc1cd86391bfe26ac5828d6518be351201dc16f0a7a01cc67c801f056900be146808119ea31b40158c2d002a2fd400584e9070a27a40b789ef0a7a2824685800913da278c01789e717be25542d580cd0cfe29cc608896d14c201444248a33009a27243b7862d00da244c4d6853509b62c244f984cf16be26bc42b850b16b6019404f803a80db00240128d871bae141458a8d4513e6356c62f86830de21d6c6b283c3160a0e7402386691bfe37a44d54051802a00bc4f389e902de27bc29e85a30056083c4f689e308b6160467c88b3056900ee0768a2501c500be4f789e913c621443e58876802b168c015820f04d230b468589ef010233d4004802513da31b46c389e30f1e37a400a86a10a7e27cc341845b0a0a29b44428581005e375c034828d00e6005c6a2803b13ba356c1c6805101f62fcc00584e910e6166c58a87fd17e60e1451981c914e630445308cc90de22cc45e280470cd237fc4d58b051aca317c4e4854b18862382028c0250056160410789ed00121e3c034828d01020054350853f08b627bc44289e300e600ec6ad89dd1a8a005c5198849005e375c2d18a6d0a0a27cc3418de9141230b46858cf518da361c4f38bdf12aa0e94195877f154a16ac29a8aed018a2afc53984db10e6304407e86631512166c53082e7162a33241ea87fd0de201441d18c5f139200b40b7842f03a20b7c234868f0e1901a600489ed0d9e0264394403b9a8a00942dd802f1bae00ac2c0808100120054350853f08b627bc44285a314da14144f986831bd2083c6168d0b19ea31b46c389e3051a01cc00b8849146600ec4c1897d1352268c3d080c506d213a4439806913da198c33880090b8216ec2db802b0b02116c00a89f30d42258c4b3853f1412168c10789ef13c625543bf8b890b562bb417688f714ba130c25c84c702e22e1c486406993ce2f8405b823501f629cc5f98c110cfe29840268cc9139211cc62f8b1506fa1ff45988bc5008e18bc1cd86391bfe26ac5828d5b1ac900ee01585810102002401289ed002a1a8429f845b13de221410789e3051a01cc5198849002e00bc6eb85a314da14144f9896312ce28241348c2d1a1633d46368d8718860dc427488730076279c4aa832b0efe16ac29a8aed09b629ac07e8663133e027c3a98671046e271c486826114e22f4a01dcc43051a35144f6845b0d0637a41078269185a31b44f180b7132a03ec04f8bf314d60e1445c88bd16d62e246088be114c208d414e867f0ace152c11c84730e4a309c58a837d017d00be0158581001227b400a86a10a7e116c4f7888513e6282410789e3135a253c2e987b70a6a1c5426d8b09051a03f454484cf00e61afc4f3800300761c1200ac9ed16460052015c9f30072002401789ed005627c44f4877716461d1c3a6883703162824350884d15da1d62017c009004a27b401c89e913d6168c4f1802b106e27c40c589b11412106c213874701fa1d344f78337087227cc01780250012278c01589f113de020401c89eb13e61a0c67a8c6d17e62dbc32e86c709d22e0c33b83370b46351420d84271bd203f46858d8708ea244c6eb8b5d0a0a29b4034829f16ee310c5e888730c6a03442328c110a7214a4530826d1992152c23989c9162a317c3fe837d16622f14023862f073618e46ff89ab160a356c6b2406993c600ac4f789eb13e60cdc41b89ed09fa279c3a386cf122611d44f88a0913c61d5c0ab87590b022e5c46087b915f61782017c6a10a7e2bb4343858d0f72116c53688850c6a0f2c39e8b770816156c4f3829b145a042459084c306720762015c9eb004a27b44f7874701fa01a421c841308b60c54187806d13c60cdc43c802b004a27b44f780fd00d210e4209839508b601b453689e30f02279c179802f0a7214a419f84f70ab6255c09683cb0496)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9423a853f009601841d087110f0e1dfc03689f10182021c47e89f2810f110401e8a41041a082c4f189ef13e6030c0438b7708120b3431a85df084605540b386b904a227a40e081d713d101b64f587e1001e25cc0178955024a278c03a89ef066e01b44f8406180961f8400786e50a7e25cc017847512aa049406c80af13d6278c03a89ef00c20cdc4f8806d83f627ca030c9e300e62f342cb80970c09012e05887e1001e1b9429f8973005e11d44aa812501b202bc4f589e300ea27bc0678211007e012c036803313e603cc4f189ef1462163c2c489f11476239408c82cd0c6a2f3417585a7013e018415840f380e604644f840cf80ea1f8400786e50a7e25cc23a80d9015e27ac4f180cf0b2e28c452889f10c2203040808441147603ca067c9e30fc2003c4b9802f08ea255409280d901aa02bc4f5807513de24a40808073066e27cc0fd89f081631f840078973005e255409280d9015e27ac4f1807513de084401f804b00da00cc0588601028e28c44f88a3b11ca20740d380cf13de04644f940cf859a2f34175809f019d051e4f1807313e604644f841018fc2003c4b9802f12aa049405789eb13c601d44f7820b041a0e844f880c1088203cc04b85d5056e27cc20081fb16ed03ce4f782ff059a02b4409833680c327bc17f86090bfa03cc21c80c300c2156c0c0835281f3082c11088c31115036e1d480db08cd035600780f8815f27ac00789e300ea27bc057828d0e22043c01f8b41050e279c4aa8941028e24fa057c9f3015e00e402789e8815f01d44f7810108ea02bc16c89eb001e278c5ca89e701aa27c2080c9f313d601d44f7872d13d2013c44280af007614a429c853f0e46132c00789e30fc21b9454389e712ae266c0ab8bcf0b2e163c2b787b9020227c45d38a230182226c220876115f22df20a3c53f12a103563f089ef0182110406a83150be1035622e89ef112e17bc048874306ae1a341ff83fb0b1e05741428354809f1c8c0078809028e1d3431285990fc2108c06a878312e9003e00789e700ea27bc0c789f113e6278c03a89ef122e27ac19b89f3122e2a744f180c30fc2030447d88f308821c8c00789e701e211644aa807513de14bc0c58195051a013c3038081054e0a7c16f8ced03e5013e02789f4832b01d44f782b30fc203044f9872308b2003c4f380d90a5e278c0398bcd0b2e027c04b8a2314d618d416687ad1136226444e89b705d61c2c2ff8032831f27a402e89f08317278c061821107421abc0438ced171218d4177859d15e505665b7867702b101d64f9807513e1061e1328230810f01a404386b482ff1a0c4f9417d84c231ca0bdc8ef031505b601c824e80130e1c004833a815f14bc057414d829a278a0b5cbf50cdd05a613885c2810700e404140e781ce278a0b0c5a314ee27d20afc5a3165905762d3843e82b70d64004833482a719cc232414b89fa27d20a3c63113e9050e38f81c2824f1dc42d640f58e4a070a06cc29913e900460088328805300a44f1402193c62d4c4fa401d93e2008400e81b900ba006458e853102ca11642668485097e25ac06c84590a62059426684bf05be00e40aa82750042007400c848513e206e402e89ef163a084444989eb0756169c67c81f1180a0a5c09385b30a46029422089030836030c41a873b0ab603d419940d981b2165c35a40d992520b3c06c4141985a065209eca73157e1aaa09cc8810b4904de3eb8955128104be5f989e90d020e42096cbf513d200e46168384825727d43a88650824b16ac4fa4119823227d2091c71313e9047621689f4823715144fa410f85c227d2084c4c513e904162da89f482071f4c4fa40ff882a27d204cc09913e903f631f89f481f712c44fa40f9949627d207bc7f713e903be0b089f481db256c4fa40eb865627d2072c1ab13e9038e3a589f481bf00243e240dd8e6227d2065c54913e903065a289f4817f2c8c4fa40bb945e27d205bc6bd13e902d641c89f4816322b44fa409b8c8227d204ac60d13e9024e2d589f4811f12544fa4087937e27d2040c91f13e901c64c289f480db25fc4fa4069934627d2032c86713e901664d489f480a327044fa404b931a27d2023c98713e900fe3a889f4807b21844fa403b922627d2017c92113e900ae3a789f4804f1f5c4b489e3084a11342258ce713ce0a1c02089f1004e255c4f189e702ae1392013c9f513e62164061812f007a07e42cb84b2804b1e845e88b6b0392031401c8c2c802b03ac4f9400993e20024012858113d626044c78475002a1f5c4f180c3005600244f180c313d6083c01285810b4611d400a87d7007205bc14b82a111fe097c013844d12aa150457784c107960b340328935148633dc538402793d605bc10789e30b460a5c12f80251226160401c88ff007e11d400a87d713ce0a1c01384cb0bbe06dc5898a8b019500ae4f4854f12d214544f3804b1906266c143815712be040c22389a700b1009e4f385c50af202ec07c8caf036d009622d8009002a2ebc4f487d713d6009c0048015175e27a44f5820f0fae25cc01240278cb212dc4a340258072279c4f186cb177e132c4f182cd0892032a00ac9eb005627bc4f1820f002a0cdc21c802f0b020094143815717822efc17980710502099c22d88850bbe14e434484a1050a2bda012c02b005e00246eb808119ea0094636801516de) (ReplayFast.packedGroup 6 0x1a40388c2d00da31b42d88a73182201e44f48d5b1b0e2fd46668d0901fa375c586801f08f2061458a846716621bc42d68b5d010501e602489e7089a01a2038c0390a9e27a2036c9eb005a01a403289e30092279c222844d13d101a602489e700ea01245ef802d16de0c2c5528c6d17361eac09889ef16ba01e46088ad113e2279c03289e313d62ddc14f844513d2052c3528bf302b2342c23c821f024e319c31681091b0e01a45868d5b0de101a659887f508ce375c036883c80cb030c4f1402d98da351402489e701c216bc5ef8aa5185a03145b58c110092279c07085af185a2f7c55280c506ca2e640328ad10092279c07085af185a2f7c4f78069023e00b2034cd0b022a01a408d89ea80d32c342398d0b01c201244f385af0202361c6168de917be27c44f48bf30d4a19fc11c80f506fa2cc43fa801502b5019602489e701c216bc6168bdf154a03141b28b9900ca04843e440658092279c07080fd1bae16bc0808d87185a2f7c17489f102420574032896b0092279c07089eb024203f46eb85af0202361c61685051bd22f7c0b7814704222134034896b0092279c4f5826505d227c460485e50dd2187405f807110ae0954053834d13e501a60a780bf107d01964aa8137024a1f5c3ec883f12c225940768033017e01943c6884d0d6a01a430f816d18121d0439c86e705a905b62828de9029d057602489e7089a27a20a7cb0d0cc62fd433f82391ab6190c3ba86c0828f01244f380e113d6278c2d78097003e005c5e686f5051a115404c8728824301244f385af185a2f7c11a80b0805b1614016411f93c627ac2ca8121018610e4051811e8237038402489e70b5e04046c389e3012e14146f48b0d003e005c4f8826513e6356c58e86c11bae00ec59a883d0f2a084404c829f179a0a3439440f993ce27a43528bf30b5e30b45ef867f0471038606f89ea80af27c4025803d167227c44f1804b007a2ffc07089ea809f20245df89ea8093012406f89ea8093278c024812116de356c4f98131161a27c458e80f9007202cc404805700422ce40278bf318da27ac621835d0096375c60880a31b0e030c5ae8b0b016e351414f87c90dbe1b3c67a84250bd503e66f489f113e62c740248b6f1706356c58689e3185a025c1438147018a33d41b2816d107a375c28289eb16d6038463687c71a8a2ffc608804b12da361c36080c30dbe2b3c058844513390126636814f13e227cc58e815102ba04b46168bf513d2278c143816d107a03345398c11157e055c2828dd7012e192c6c38de91ab62c3400f801713d602c45e680e100921f246a28bff0dbe1b0423a8cf51232046c16d80f882db278c04b801f002e08445e689ea82bb278c1438097003e005c0ae8211179a27aa0aec78f13c6198c36780bf02ae27ac5ff848e82a327c458e803910122ce42bb89e90b822742072c47901c9053e06f89ea828f278c0208287084a150a08ccc6d185a02c2089c683196d043e3b7862c81c3055c1438b6501c1041604b81868113006c14b80c307960222080c679001d03ce2aa887d08e501f606f89ea80d701ac06f89ea80d7279c01c89e3050e055c035821113d62efc03e8531031a144422c81b9090606d203ec9e30072210467a8c6d13da01ac4f38d4513e2375c0f68099001e361c4f986831ab630b45f08aa5018a0da42748b6b182225b44f5826918861b7c3b1854a80d701ac4f18039108233d46168be1154a03141b48c6d09d22dac608896d13ce27b44f88dd7046a02c407989f3163a01f2079cd4513e61a0c3258d871ab61b7a035c9e30072210467a8c2d17c22a94062836918da13a45b58c1112da35144f389f11bae07b45b7830b13e6356c0588b1d0d06166c25a86f1075201f42338cd11aca01ac358407d807227cc4f589e3050e055c06c845900fa25ac02481e481cb272400440d98f5e278a06ac2df16fd02ce05980df13d502ce4f880b3163a27ca05bcc6d00720542059c9f3016627c464e887b13de107c4f6803913d225a43eb881f0ada275c65140b393e232744f68809007227a44f78ad3016601444b487d702f6038c3a684a90ada02dc15d889b113e1bea067c4e113d503065ef867e816327ac6218190815f2384014408793da177438885d5029e277a03ac7e1009625ca036c105005600fc32d4061957e04f433687cc80af27b44048039133a05b42d78b6e80970204017804a809f06244f6404b95aa003a014cc6d0a95003e06a8dd713d6003c4f180751a1627bc134804b0bba0a1c63680291886279c5ef8c2d06e22a940628b6b18220ebc56889f31ab6013c57286a509de23842a5847913e2351424586830aaa338c036404f815e27ac03a89ef13c6003c3f0804b0bba00fc1468607053e013c2eb828b077a27a429e816f04b6169c2ce80570096177414689f3021e00fc07289f080af10e4061805f07ba09dc3548a20809f0a1c4f3828d066e2b9407686e512aa27a4300853f0be6015c0b784568097012c4f589e300ea27bc19b89f1122e27ca025c9f1015e27ac0258be1154a03544f387e11bae003c4f180751a1627bc060804f11fa27ca027cb6f018617b418587ab06d227cc341804f185a29cc6a28d5b00c202e416686cb17e63334348835f075e2b442cd806d98da044c11c84790eea03d42bd40618e7e2efa025c7e1015e27ac007807512e6)) (q (ReplayFast.packedGroup 6 0x5a40328112825f27cc5c187ab16ba30b40978a73157e3044089c0e51ab627c43418dd71bd21f2403c8113022a33d46858027009227a20a7c0e50eea01e20a5c37b13d5052608380db007e00ac07b414796ce27aa087c9eb056604e416640e59b0e003e00789ec809b0134072410d93e21dbc0878c5f162a14cc598810c826f278c4f38287084a0c0c09b838e82830a34303413f82ae2b3209ec9e302ae0a1c5df810504222ffa09cc52f08b204b40b384cd042d016e02d85ee8267279c3528c2d18da030411c40238b36061402e8d468023278c14181f5026605f2007c9e3001e008c008401b803e006c16384e6826f278c11289e6825b278c2f785e901220524164412b8d36190c3ba8532824f32543bc83b70221000e01b8002809300dc0244099806e026203cc03700f103e601b80f8809f00dc0274125806e0542091c0370255007601b801c801f00dc0074021806e0082071c03701c500be01b802e810300dc04040cb806e032a090c0370d6d018e01b8062811700dc045411f806e1d8208dc0371079046601b8684822700dc36f4111806e0d6a086c0370395042601b85a8820f00dc0844101806e09aa07fc037037d03f601b80fe81ef00dc07b40fb806e1aca07ac03705f903be01b814a817b00dc05e40ed806e0b4a075c0370f29038601b8b1e81bb00dc06e40df806e2a7a05fc037017d02ee01b80ba816b00dc05a40db806e20f204dc0370135035e01b8602812700dc0494033806e00ca064c03713a1031e01b8c9c80a300dc0284047806e011a01fc037007d02de01b8b1c807700dc01d40ad806e2cd2055c0370d6900ae01b802a814f00dc404409d93e2351425a806c812b30b44f58c4304d202ba047ca5513c5021e11a84af0391020e33b8b6f075a0c342318be080fb0a1c28b8041114a2db404e82cc80eb30b43b7818309a101b608989f280d32fd433f85ed17bd019662180b680c3130c055810706a900de06f89ea803327c44f38a3f09a618cc1e3870e80130444086400393d60bfc29e8039005a27c44f1816f13e62c7400180090c062ffc4b584bb05b20b6c00c845f14be230c01b89f3009204fa01bc2cd0bae055467c80370d7100664f8800913e62c745ff883d12520182004c9f113e62c7441e816f0a7a00b423a888500ca0064030400393e227cc58e883d02de14f4016800308ea2214032801900c1000e4f889f3163a20f46eb80491ab605bc1b0853d007230b44f18841002200b43018bff12d612ec16c82db0172002400189f30072278c06480c70bde225c67c80608007000c17286550ce203bc04340038a7a000c14b4009988609a40968a1117ea342c2828de91b0e2dbc2f6865d18da2f7c608813d0162333423c823918ce0022032c5df059a055408b400393e2180c4b58011024627ac0b784bb13e601246858269007230b43d080c5188620f46eb80250a0a37a46c3822d014e01944f189f1024627ac4f9804917fe0bfc4208039005a0b6416d8003003205542668cf9006e0e5a001c2d905be27cc17f802d13e202b416684410abe000c1c1808e80cb2fd406688e118da318409e8064806f17bc0e28037164d01960588d4508f2064c03c4061805a01244f7853d13d6221431d404993c6210407e803d17be375c4f88683007230b40088d87005a356c03285df0a9e04dc41f866d17ea14fc02c8475019a012c04a8069005a177c024804b13e22c7401e806b01d604dc4aa896512c201f40308d0900da20cc41882cd0e120bac0414061807a00e46168bdf154a031403a8c6d00c101d6035854f17ea00f45ef8b6f199a27c40668039185a01643368d5b0d06375c0088d8700ea20ec5a581410d223514342802908f101d601689e319ea10942ef8049059a2a0c28c851d065e01d426089eb0b4e1674510899280d301f45bc8b6f0f9a3334034883b02820d8a032c9e300ca10940734069812a01a204ccaa5018a00446c38c6d09de29cc608896d01621b7a04ac02d0bbe0124025803d00d601b416682eb02ca12fc68489f1163a03ac09b895512ca25844198a5d010722f445c80d680fb20fc4f880e3163a02fc3ec89d1006603ec32a81390d6901d60b789ea80db342439689ea80d300f4016806b0a9e2fd40668d5b007230b45ef805901a2375c2828de90022361c02b811901c9016655280c516d5015e6368c10809301ac29f8136807b01ac01e853f026d00f601e802d0092177c23a806b00ae05bc4f5405793d61b2c1668483179e06bc0d2854f03b9012e4b58819098101260358137162627aa01ec83f00d50046024807d009600443b389e900d201aa008c9f100fa012c008800f16ba00f401289eb04d230b462183710cf22dbc4f18677028a238463083af009201b404c80571a8a055c048809f06ea01642cb86d112d6235446e8dd7005a27bc6858ad10bda0cdc21c834508fa177c31a893d00ea127422f8897057204543dc895910a2016c04a8895065a31b45f9856b07ea356c1d589f3178615540cd868301ea2f8437883f301b501e64f889f31ab61a0c36040758cee051463680b080db279c034c07d00e9012603e89f1001e02645f5402d93d6037c4f8807913d200b4007804b0132180c4f5896b014605bc132829704a900b6016804913ce01a40388c2d17be2dbc1858c6d016201245ef8aa5005a2dbc18587ab13ce) (ReplayFast.packedGroup 6 0x2fcc616800b070a37a44b78cf51a8a218c002814b0a0a11646eb8683016e356c106820b18da198c2748b6b017e30445ff808712da02c42cd809d162a2cc45e281011356005435880f907fa034c09f40438086001405f86628087278c4f58455056603c422c8a9d0a5e0c4c21c8bff01ae01cc0b9896b00aa010c02286d5069e0db41428b8704ae05c41548a88808b278c4f3804506ae0ff2021c31308da1b34286400993d60acc22c814b153a14bc1898439000a084402180b501c60b7c5f280310fc6002426684808087278c4f5802b007e196c10880f1000a1e3c019825d0d922d7c30982dd09e2279c0a0804302ae013c0d9810f040e08142c34029829627cc002805d0032310c3d08c6d00a230b4062808714e62afc60880b101ca27ac4f187c900320acc6f4850303a631b4078850508b22a746eb831313e61a0c6ad80050052109420d83e119ea35143a1809d0b362cc41d48bc5020226ac00a86b101f20c640ab8287035a0ff409c8be514721c0c1e58a7109922df42448293000e041428f4029801e27ac4f184ed0a06006422c814b13e602dc21c80c3000a294c014887f14da165c4b580ab02be037c01f893b01020972014c0e513d62fcc00c82b31bd231b42828dd713e61a0c6ad8005005200140a5878f13c60f2c06180e71486053409b82cd00860104146895505d217cc05d89d90f7602d2014ccf512da203401489e701f203042be862700ea2c540368b31178a04044d580150d62351202ec0b7014e15dc2e080371945014602e806a8053278c06183cb14860a1c03b401993e6278c0028313016e036c01f802b02961e3c00c850308b203844b5821116e614bc21c80c30196196c014803105be0b6405a83cb0c9e184a018c00909d60182014c9e3016e036c01f802b0cb6038404d889f016a097200cc00f13c602dc07080c3176e25bc478809b12460374450889f1136253c32d81350332065c04f812902822692002c00508b20062010c9eb13c6279c1f78157041a34f200cc0e513c6003c4f5800516de2e0c5ae877d0f560da433b82691bd227c46a280830032375c28289f31ab61a0c6218bd102a631841d78021185a025429d87c900ca166c3ba8b1500da2cc45e281011356005401480e513d6278c4f880050032375c6f4826916ba1df45b78b8317a219dc0418c4302a6318401080951a8a30b429d80650eea01b459889f30d06356c3d58369075e1f242cd8b150a0a2f1408089ab002a0acc0a580c30a0631b45e186b1028633d409b803100ba1a945f9836b17be04e41438706805325bc67a86b118da2f0a010c9eb13c600144f989f10566041c21c80c3066e029c01082cd19da2bec14f88c10eb21b3a00ccc4313d6278c5ae800513e2020c134867716de054c01489f1015a041c00c8bdf00a225ac01d80f480a327ac4f1800513e2041c4f9833701b603fc0ab82111776177c1c94019803227c4056810712d600ec07a401993d6003c4f180e504d22dbc5c18b5d0efa1eac5088677000a27c4041815318c20da41d787c900e2041c0a58d450a5e37a41898439066e27cc6ad86830b3600ec06d80e101fe04241088051185a14ec032877500da2cc41dd80c700be33d4065896f0142342c2dc88b518da02345f9801907e60054093405f93c627ac072800513e2052c08389f3007604240708051018e09a45b78b8316ba1df43d58a110cee020c0a98c611a8a03fc616853b00ca1dd40368d5b06d20ebc3e486830b362cc41dd852f1bd2033c07289e313d627cc3418d5b015a030c33b833716de31b45e186b1002a325408883b70ef20e9c5f9805f052e11140908162819f279c02e8bf303d21ac400a8c9502220edc3bc8c6d074d031e4f880ad180e30244a189970e661cbc1e887b70c3e1632046c9e313d60a1c54e80c311a62db437b401993d6278c4f8800513ce01745f9814b0d4a041c6a2826916ba19dc5b784e10d62050c67a836b185a006401b811c80e327c4083808d12d601c2046c035023501c64f88107015a00ec07a40658c8631b45e1402193d6041c04680ec800b35144f189eb005a0cdc4f8814909c6041c5b78b8316ba1df43d58369000a327c6168c4317a209a44708c61075e008401c400593c627ac016833713e20524271810716de2e0c5ae877d0f560da4002826f14da25ac07689f3185a29cc62188e118c20ebc2d081128073044c4f9402193d6278c5ae877d13e2041c64f8c2d188623841348c6d0a9500164f189eb005a0cdc166872d17e604bc4f189eb007200b44f88149066e0b3439689e90f222fcc00280d109c6375c0838b5d018e05ec0a889e301ca1df45b78b8317a231b460889f10042310c0bf867700ca1f240678be100e2342c23c80ee819f31b44f880c702fe37a40a780e513e2356c1fa8119019e190a0a7ca6b0c8e2a840678643029d05464f3863312aa266443d89f2825f27ac4f18b5d16de19dc621808f02a61df45c18bd1185a0254134853b18c204bc6368bc2825f278c4f58b6f17062d743be87ab06d22f441d787c9005a0cdc4f8814909c6375c6f48643029d00e601c8d4481df356c08c403993d6278c636802d066e27c40a484e316de2d743be867713e603bc4f189eb13e600b419b89f10292138c5b78b8316ba1df43d58039185a29cc55f8c110162044a077c9e9025e008407789e717c2))) (q (q (ReplayFast.packedGroup 6 0xa5c05b80fd001614c40b7800508b203c4075892b15ae00cc055896b009614ac03d82550992011c35d400f84c6099c13285d7079624d409d8046801b00244f689f1000227cc07e89e7016e1f64019811a801700044f889f3016e279c08d800113e227b4004802b12d2018a003c0090002032c4f4400593d6000c4f8800113e6132c22c80b7000a09f44b5803b01e900160048001019627a2001c001015a27c2000c9f313da0024000800513ce000c024854f13d1000e004800301ca003c014800517be2a940628369000214146f48d4518da375c67a866d09d201643e68c11159e01e2002c9ed0052000c00480e5001e00042828de91a8a31b46eb803d17e607241c28a730b6230440028cf50cda298408689c9005231b40584005801227b4000803d004e27a2000c029001e27c40728003003227ac4f18d4518da375c00f800717e60e140058a730b62304408a80f3162a0044143815716d200541ed8425003601040098003001200a4005800713d2351400f8c6d17e600541ed801b0172070c00680010fae1b5411c802f000a023a006c9e3001e000c072802913e227ac6a2801f000e002c6368bf3070a29cc6088dd70b6204540798b1500222da4461801507b6006c00688a50592203c16e82f90b2e005c007800301ca00a44f889ed13c627ac0058007016e351400f8c6d17e60e145398c111bae16c408a80f3162a00445b4801507b6006c461800d0592229440785df08b2055c14380f1007e01f408b81a111a5005e064816113d62da445282c9101e0b7417c82cd0192165c01a80fa802710f400b89eb13c62da4288801305820cc40378294802f230c1f78021012225342eb400d803227ac4f18425050e0034048812d0bcd00560078003005203944f88d45003e001c6368bf3070a29cc6088dd70b6204540798b150a662cc44f880e51bae37a42828bc5020200544d5400593da1e3c00285708023003c00489f101ca000c6eb8de90a0a004463381c302562cc45e28101002a26aa008c01913d22fcc099400b9bd203944f880290a0a001c5f9800b070a007c6a28c6d0d06375c00b8003005a278c04b813118da0f6c0e18bc3002227c400489ed000600644f589e912d20ba463680b71206186c3c780f9055a24ec09e401196de030c6218010802f00544d58b6b001e000c4f880e51ab630442e58115030a01b458a804c800f00b4014800f01ca27c400189eb13da278c6ad800702de141400e8de900d6007c6a28c6d0d06375c621802506e230442e58115004601b458a8b31178a04044d5801507b6109400d80c3052e0f2c0188017012e0f7407489e4806300a4016800313c6039400789ed13e2030c00f8d451bae37a4636806b004a304408a806d1662141462183710b96356c3418023162a2f1408089ab002a0f6c2878425003a039c02240118052010a003c9e3005227b4001800913e2003c0728c6d1a8a007c6f48b6f170603141b48d5b0a0a00743418dd7006227c44f5801913c62a7414b80c308b201ac07880b7084a006c1e5800713c627ac00d83cb0a1e2a7414b80c30a6205bc22c80f112d6012c295822d0992028c0088044800f00e416f80d51472167402385d7059a025c57d8ced01d2042c141800703ee047c0d88542806333d41ed866d09d200543e689ab0b362c54018809d009b2cc45e28100808f278c4f580c300230044029806713fd00e64f589e313e20a5c06180b701120b3457d8ced11822b0200fc02918da007c0e480b0803f278c4f589f1001227b401c8b6f016e0a5c0b7801d008e005c00f8afb0146230411683dd12d608442d286950d16135a023c9ed0052278c00e806b18da011c5ef84ef0161011e28880d9008900e60148c6d007202c44f5899d01b21444365804502622d740a2404593d614c422c829509060b32021cb5d0e320a2201cc02917be0c2c63680b0806300a45c180c514e631b4608402d84d227aa014cc2d0033000c059400f80063422004c9ef000727b40014005807e0b42001c9f113e6002401c89eb0012003c03589f30006255467a8005024a09a46168c4306e200a42258bf502d603343e380571a8a0062014c9eb000a27cc004812504d230b46218371001e000c67a806b005a02dc6858029006205dc0918c9b11ea00943e387cd13d6039400489f3001e000c0358955012633d42828dd7000a04946168de91ab631b45448c1117ea01a4066804c806327ac4f18029001e00242a3800513e604941348c2d18860dc40018cf502de0a5c0358dd70d06356c01880d7074a157c4b582e7045a02941648a0317be2a940628b6b0f8e02646a24039816e036c015803f01ed00c64aa8093000a02fc01780850d2e135a014c9eb001227cc007800300d62554049853d02de00b405b8439000a00fc01580330abe196c042860108ea011c34c8693103a1cb436d807f05be13340d4400393d60a5c0248003042202a200cc9eb0a0a09a44f980af0225003e4f5800513e600240928c2d17e6002c1c2850504d2310c5b581c911c231841d7800f039231b4058400f80723512004c9f3000a052c02e89e3001e27cc00c80c3062600a45cf8051000a052c3c784590a5e02dc004804313d602dc21c800502f205d400080b501c6022c16f896b0696016c01840438086003c4f580e513c627cc00c80c3062600a45cf800900a2) (ReplayFast.packedGroup 2 0x5bc22c80b7001a0a3400587d9006602f405586550ce225ac02581bd08fe12340a3400b93c627c44f58003000227cc05b800b000e14c40b7800501e20a5c54e801113c627ac0074011807603aa006c9e313d6002c003853102de0014078800d153a003c00489f1000227b400189e313d627cc0068a9d000e)) (q (ReplayFast.packedGroup 1 0xe4f580190002278c4f889f3016e00140038003050e055c28882730d960b3401d813c800727ac00489f1000627b4000801913e603f44f380070a62) (ReplayFast.packedGroup 0 0x6000400480370205))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000020000040040010000000000000a0085000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000020000040040010000000000000a0085000000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000020000040040010000000000000a0085000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 84, 86, 91, 101, 103, 156, 170, 182, 205, 230, 235, 250] 0x4000840000020000040040010000000000000a0085000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
