import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021842f821) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c64869)) (.fork (leaf 0x13a26c4681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa3144a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15626c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc59833) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x10d197) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431845) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4b88f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844e899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc157b2f4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431843) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c69857)) (.fork (leaf 0xf61ac2d83b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be33c658c7)) (.fork (leaf 0x1da1b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2344580d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6604c)) (.fork (leaf 0x1da2c4568ab) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c718a7)) (.fork (leaf 0x13e2744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x123896))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646a859)) (.fork (leaf 0x19226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f478881)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xb4561234)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1141a1) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba35469855)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4d82302)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5602c)) (.fork (leaf 0x1762bc5588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba56d236)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d436865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a899)) (.fork (leaf 0x13224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x107147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15229c52889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2744a815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb255d2b8)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a432829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227448821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x10d1d3)) (.fork (leaf 0xf21dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc357f23c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3945686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043c841) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2644a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c48821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2d452835) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7506a)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbf57723a)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb6565234)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61b43582b) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11218f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021e43b869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10f19b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x202304588a1)) (.fork (leaf 0x1021842e821) (leaf 0x120890))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1962ac45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x4e01c)) (.fork (leaf 0x1762b45582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb956b236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca33462845)) (.fork (leaf 0xea1a432825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1941a825)) (.fork (leaf 0x1622b448831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb155b2b4)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21a433849) (leaf 0x12689c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e634c61853)) (.fork (leaf 0x1ea1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11e88c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61ac32863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6a054)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11d80a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x114a27)) (.fork (leaf 0x17e27c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be3746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x10c16f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e470881)) (.fork (leaf 0x1722c454889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x108177) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x17626c4581b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11f88e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0xce19431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3446784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235464859)) (.fork (leaf 0x19224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459893) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3582f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb355f2bc)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc3d802fe)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3345686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457891) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1d239c728e3)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d452895) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45282d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc05792f0)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b817) (leaf 0x139842))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11b806)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea35462895)) (.fork (leaf 0x1021e434859) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744d88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc758730c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045c8a1)) (.fork (leaf 0x1021842e851) (leaf 0x120810))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c428831) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x87)) (.fork (leaf 0x1762b45588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c718c7)) (.fork (leaf 0x110197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x10e1ed)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235c6a859)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744c895) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a433865) (leaf 0x12681c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1942a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10615d) (leaf 0x11e80c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b857)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x105145) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2b452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a233c668cb)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d452835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x1622b45582d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbdd742e6)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23544c859)) (.fork (leaf 0x1922a444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20230440841)) (.fork (leaf 0x1762d459893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c62855)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5582f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f80e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a631c61883)) (.fork (leaf 0xd619c32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d234464889)) (.fork (leaf 0xee19c31827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5702e)) (.fork (leaf 0x1762bc5582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbbd702de)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x10e1c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646a859)) (.fork (leaf 0x15224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2dc53897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1111d3)) (.fork (leaf 0xee1cc33857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc54831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x79072)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbfd782ee)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c629c51883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11318f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744d895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc758723e)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a631461883)) (.fork (leaf 0x1021842c851) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2844e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c71867)) (.fork (leaf 0x1722644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0xd219422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0x18628c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xe21a432849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2e45b897) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1ea1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x72064)) (.fork (leaf 0x1da2b45582d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d88a)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xda19426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c629451883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x11018f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43b875) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c72869)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc658523e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc2d83b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x202384688a1)) (.fork (leaf 0x16625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1de39c678c7)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce19c31827) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x10f1ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646a899)) (.fork (leaf 0x15226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11a804)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc4581300)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219431845) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc48831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844e899) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2d452835) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10d1c7)) (.fork (leaf 0xee1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x85)) (.fork (leaf 0x15e2b45582b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb7d68236)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62cc51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x1021e434839) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc7d8830e)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7360e68aca86b72b343bb4359916222cc5734357886e2ce421c434f95a6228c5c988a0869725ac1a3c33107810d1615c823c8683238c2ed8596867b2b3419dca7b0ed90cde470818686130c2456942c592aa178430942bf858a0afc0c242b385a20aca19acacd14fa1db2196ca65148d0c96351818686272b2c350870286230e341c4818886030c0457281f103a21c12180c1d503ee1c1217cca2d145e0bde0e38aca85eb00245498a2914ea2aa2174cadb14ae29c415d42e38f220ada169c8a5171e22a2163ca6514d20d7a15dcadb149a2e6c52442b9933e26840c342b7916a22bc0c842b594f22b6a159c2c903090ac635089a10d010abe08c811b03110ab64538ad285570cfc19d8184854f0c3c18a8188854b3dbc7bf42118422372214fc2111b8d0a5e1088dc4852b08446e14293842237020e0c1c119b90a460e08cda851b070466c42858382335a13fc1c119a907860f08cce84f70784666427983c2332a13ac1e1199109ce0f08cc683cf079c658427183ce32ba137c1e7195909b60f38caa84d7079c654425f8016328212ec2091891095e1048c46849f0824622424d8412310a124c1eb184d07f60fe8c16848f07f460a41ff83fe3022106c1ff180d07965fc820d03ca2faa122c20d17cd090e561883c84832b0c2ba423f95820a9a11eca791072278211dc347030908c656984a305460c0a115c6550cae2b9a110c81f13e6213a088c111158d08666ed8ddd042720ec1528ad2842336f40008dbe8417070c565401d958e043400e811284032b44179802305f507ee60f8c21011507e62de8acc83cf32940cd8ca683c3330c66281dd8d4e2b320e0ccd1033e334a0dfc5e3159d03fe6488c8f18c62c6a06fcc7901fe31ea005c00b191631e463d81030016080c1048c8b01be30e46248c5b001608240f58c8b01be32346388c7318c6315c6238211186d040e6268b17189d037e63d8c79185e2c44618400b8426037c1048c4b040630f41008c2d03fa307408181c103ba07840f381bf00163df47bd8bac8017002c5dd41bf837e2f220f3c1f917a507860f38be083bb07845f841c183823002081c1fb181d037e104820303d607f40ff8c5f18c231346278c49187230ec6178c311852305c604810303ca07745f48beb17ca2f6406f8bd682072fe45f98bf50206082a109c209040607ac63a8c7718c6083c62d8c49187608466138c1f16163082107cc63189a2c54627420d841a2f540c98bd6841b07745ec420b8c522b1a104cc3f033a3102101c1eb040230aa0f5c203041207ac0f281dd17f62ff45fa8be917d62f945ec80db17ad08260ff8c0a840707f460c4201840207fc0fd8c0c840307f460d41ff9806000c60241fd9822066460941fb838207ac5ff41c183c207045f741e183ce07845ef41e783f2079c5e841f983f207ec7bd8f79175507ee0058bb883f306fc5e341eb838207945f641c183c207045ee41e183ce07845e741e783ce07ac7bc8f77175107ae0058bb683cf06fc5e241e5838207745ed41c183c207045e641e183c207947bb8f75174d07960058bb483c306fc5e141dd83822f2c0ee81e11ee63dc45d141e180162ec20eec1bf177d07060e081dd1eea3dcc5d241dd80162eca0e0cbc1037f2b045de400b957a2eba004c00916a6002a0dac00916a2002a0d9c009169e002a0d1c009169a002a0d0c009168e002a003c0091666002a002c00515ee001a0cfc00515ea001a0cec00515e6001a001c00515e2001a000c00115de000a0cdc00115da000a0ccc00115d6000a0c9c00115d2000a0c8cac3157e2b8a0c4cac1157a2b820c3cabf15862b7a0c2cabd15822b720bdc00b157600220bac00b156e00220b9c00b156a00220b8c00b155e00220b7c00b155a00220b6caa7001505ae544800a82d328dc0054167931e002a0b2c849000d058e421800682b7204c0014155901e000a0a7c80d0005051e4058002828b201c00141439002002a0a0c7fb001504fe35b8006827b1ad4003413b8d5e001a09cc6ad000d04de33c8002826b19d400141338b9e001a098c5cd000d04a62e48006824f171c00341238b8a001a090c593000504062c6800281f3161400340f78b02001a07ac57f000d03ce2be800681e3151400140ef8a7e000a072c53d0005038629c800281bf14dc00140db8a6a000a06cc0070a660012068c0070a620012066c0070a5e0012065c0070a5a0012064c0070a560012063c0070a520012062c0030a4e0002060c0030a4a000205ec0030a46000205dc0030a42000205cc0030a3e0002057c0030a3a0002055c0090a36002a053c4f90011029627b80088147130400440a1897e002204fc4b90011027620380088137100c00440998576001204bc2b90009025615a8004811b0acc0024089855a001203dc2ab000901e6135800880eb05d4002407182e60012037c171000901b60b7800480d705b4002406982d60012033c169000901960b3800480c70594002406182c6001202fc0a300090126050800480870274002403b81320012018c097000900be04a8004805701d4000402780e20012012c06f0009008e0358004804301a4002401f80ca001200ec0610009006e002801d000d0066002801b000d005e0028019000d00560028017000d004e0028015000d00460028013000d003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b222bfc1a9159101ce0018072834b0694564457d83562b220d6c1ad159112162428ad88aeb066c340457193762b5a2b7c9bd15ad157e43c8ad08abb21ec56841b5836a2a922acc87f15a10c2e1858ad28aaf0c0c569455594922b6a2a8ca4d15b5153e0048aa88a97291456d45498f6e2b3a2a3c9b515ad15165258ada8a87291c56d410f821e2b1a086c10d158d150631e8ac68a7f06642cb453d8c822b1a296c637158d09be31f8ac6849f1ee456741ff8c762b1a081c7af159d01060208ac8816709bc0598c9901fe323c6488c9b0c9a31ec63f8c6903fe31340df8c4e816714b41278c7b18f2040c1278c790a5a02cc0ff8c6b18a2093427c81fb048e083428a824517c62bf45f2410398c631a408181fe816731340598c4e88bb3a0422e8e828a772b3c3d88b7b0f69069e0d38ac88a732b6c53d83428a6f030c05f81848a6b0cc418883688a67104c0c2411382262b1a298cad91682121228ac51517ed093e1278c82873f0e7c7a2452f873e3d0a296c24f190907ee0fd8c2289f313e4619423b8306062c11d452b8e0a2b2a294c87d15a1149e71883171c6501de0cc833f00ed14966b287831acd148e74089231d05148615583cd0781147e38f81f5032200140c4451d9b4609246d0451b9c6222dc71945198eda2b3228bc7e90f5d12ae2f687ae891712ac5178ad286ef01642b78ac6866b0c44183c33107920d9a0e5c1cb1595098e52e8a5715cd097e56b828909c610ca12bcacd0b760cd2124cacf0492098c3f68aca84931fc4563420f8b7618da104cacb0d4a122a101c30715a507ae0c9854682b3056456441e7959a1a743be877083c30ddc5664117958e0444587811683830e2c1c38ae481bf38c41938e328017145c28c81c103c207f466081e704ae092400581eb040608246508c8f1946313410780df189e324461085fa81bf309c61d80df189e31346488c8f185e30c407e861f158d037e6248c37188e317463880df190d09261248c5704be03fc636425784be03fc12b8c711912002c6514519831a33aa28bccfd19dd09c60c68ce883fb09c428b824f191207f412b8c728a2f327c1278c8318f231ec64e8c91163a323a127c1fd18de31b410781ff83ca314a0fec1e5049231620f2c24f0a2e14640fe81ff0a2a079228cc1fb1849145e27c8c348a2b145c28a8ac717e615bc5fa451795a6145c28a8ac717ea15b45f9451795962fd402e8bf28a2b2fcc02c8bf48a2336bc0038db08a1f37a40028dea8a1b37dc2868df7059e37e2286cad10a1a37dc16d8df88a1b2b4c42b8df88a17142c5638eb707fa3ad2285ceb5078a3ada283c50b0a0e2b5c78c8a171e2d142e5688ac91e2e126c78c45079e2e124478c439f873e3d042658f3e873f2b5c1cf45039ebe06d47b0425d9ece00247b442578492317412e84f9040630e2124c2570a0607ec124450389f230da0c6ccdf159233840c68ad88a032b3435287e30ee913fe56581d300960bda27ecd650472359a27dcadb066e291227ccc2f012630c227bcc8f192219a4331819089e7223444389ea838f2b3435287e3067901de03f807683872b2c0e18063038d13ae0c884e1833a062226ecadb14c2293216ac29d05aa09da26dc77f0efa0ada26cc5a30ec511ae77d846b1df9135e46a859f0b2d1356269879306b1134e3ca8799056d134619783290311133e0fa81a486872b6c5228b97149908ee1a1823a899b2b5c265ca6315b5131e563863b02460bee3238190812f2b4417d820115ae10ec2198097098d132652f8993149d131e03681888987095456444c1959205fc02dcac902a2073c0d6405980b6016456544bf95ae123c208843288bf117c2308188897b2b4c183830b16060f1456344bb918223240c84123958e18ec0918636897326dc56b44b78cca199c57344b393ea27c44f789f30322197c3308ae6895b3bec4fb8efc8923124456c449382a60d5a245c7031595121e4b8897b15cd016e02d857115a511fe335866d15cd11e65658ad307aa12a41d58303038602240318188866f238c19b447190b2061a234c3b11d2d10d62518434805b00b45644467959e1f943da445d924e24940c8445b89c60d7a22cc78d15cd112e4fc89fd15cd11261b58a44860b0c1456944479a3634c221bc97d128d10d6151830c86772b3434e833a880f1a8c203442596b6190208ac115158d107656687f30b6a0dca1b6ca7306d9106e2388ae4881f2b2c0e68b2705ed101e53d82b9080b27945c789e8880729e415c89e488033cac0d18f2c87ff2a5455443fb9d020e3c74143f99df63bf45008a0303210fb608b8ac683f329cc53b83588127024c0fc8ac687d3395473443e39d82068476143d39e960f4a1f0c77715990aa625982a887bf2b3c2f08a990f690f5656984a906090e561ca8f5487a70e547a943cf93e227bc57343c593120fe4569428f851e0f121e3ca9514ea1fbc55443c5904a2b5a1dec82f02ca0ee64f18ba113cd0dce1b98acc876b17442cb43b395a612a4183437195060dc21d6c36316720d921d5cacb09520bda1d4cefb08c63bf21cfcf3f09ca3d021cbcad110f62e4c43c43959e9e06cc7a843798d4a27821bbc7f306e50dbe1b78ac686eb0ae4522437394f60dc6352876c86d7237c1b5436f8c6e2d9c31c435b959a0d6c3b6816b06db29dc573434b92aa0d2a1b5c8dd030d) (ReplayFast.packedGroup 6 0x2b1c32285b10a81133627384cc8d5b02d405b818483d7061c34481ea89df13bc2a546ab8d3a16aa354cac90afe2c840d746a7850e0e241b34641856e1e24320469b8d96040a34bc5af0c8a190a349cacb145a0822348c54d03d51a3626185928d131b2436381868d0f067c18841658ade059425c4683932a265c0c346819036166a1f0c3e116ea169233fc1d903be0c4233ec9f313ea064233dc17f159119e656481d3007a06a2265c4cb0a8514ce208853284fb19643298083075909de13e82768cef00cc05b817d0b0119d60a981ac8ce70eb432c81ac8cbb2b4401b84e48cb70a0413b4659839e074c18846578302040a12cc2590b251956564849902ae06960d28b29034d194e0e781d303111946043835e89cb2b44144849905e5132e26584e515ad065612a8466806b00d40ca85808c9f266c4ce81868c830d643c282b68c7f266c419859a82b70f744ab8ad0828f056c0a389e08c7b3a3c1fd45f3959e1b242f981028c7708dc10f431791820c5c5684639891a0b0c24245c99dba3bc22e3cedd1dd90a567688ead052917167438e988b87397473b45c19cba39c22dbce371c99086610c8e208af7382c71045119c16389a286c5110a1914766b58d808a2b35ac6c3427384e63552287cd3f1aa9141e69f8d5a831b0634698400f801e3432281ccf31a1913ae0078d06865f33cc68342938526172472f429384ea171c7274275848e147471c42478432143c71142198432091c13a82931ba5086610c8e0c848f0cbc12385c51b310cbe15f85c31b050afe13f85c11ad909fe13985151aad09ce13985071a8109ce0c685031a650636014827f1a3900a600782731a11003e135818d19e90036007800d0326014c15f802886530cbc45c88bf065213aa28fc71b03da147a2bbcacf0d921fa42f487ae876b237c2ce81990b6e0ed2203c0bd0172101a27cca350af5135e54388ea88032a842bb427b953e20aa134ca9f1445099e134826683cb079413d420d83ca31fc10684f9192d09ae0f2826b09ae32021cfc401073d173620085cc8a17142c2e646379df23c22319cef71e1118ae77c8f068c533bdc78346279dae3ba2311ced71dcd1886752829e8c3f39fc74a46079cfa3a52301ce7f1d2517fe73e8e928bf7395473545f99c5a390a2fbce2f1c8517d67168e448bdf38bc72245eb851a385a108cd8d0421178e6c782108bb735846bb45d79ac635e22e8cd391a95002e0058d288523002c693427b98fe09aa0f2c27b03ca315213dcc5118d509767ab825c84e33d5c7ad40b381663442122c0b31a1d002e059800b1a2507f61228cf681671744138829104f602cc0fe8cbe8ba3091467d45cf848a33e212ecf5904b90e567a68394873f3cf41cf45cd9e760e7a297cf390a5d172e79b852e88033c54200450b9e261002267cf0f099d132678684c8853f3acc14f42979d620a5a1f1ceaf07c6142c75d43e387c63b1a2e4ce4b0b8f38d428ece1f0a1f0864704428d9bb20a32142cdd7050909e66ea82788a1b374413a4219852614342878dcf0432377a287c50f1bd914362868dfa8423367c108426d9b3a09b2126cd9b049914466cb82468527171414985111b2a14746d245118a2236ca2e2cd7f0b8735a42e0cd530a2b34f4283cd2f0a07346413fcd0504e70634678426b992a08320c6c4f9031a09fc1398cb7192609aa0c6c18d19c513e663e84d798a2319a0fdcbe503f50a965f181fa84bb0a9412e85031ec9097612e8f6c854b0a9426b85031ec5135e12e8f6a8803100479485071e3d10062008f32899f133c79385071e39133e2008f308993132479285071e3513262008f2e853f0a7c2858ebe853f0f8c7654297852e142c75e429787c63b2214ac2950a163ae214ac3e31d890a3614682950432379a14ac50f1be90a362868e02850b0a1414682191bc90a362878df2850b1434700427984f20a1410c8de2850b143c6f842798a1a37fa13ac27504f208646f042798a1e37ba13ac50d1bf9084610882750a3a36b213ac5111b7509b614f826d0a3a36aa136c5111b71093614b824d0a3a36a2126c5111b6d091e14a82470a3a369a123c5111b690916122828d016632ec13c4245831a339a106c20d050a09d41368cb8841b063467241fb849a13e40fd8247041a091428a4415882a266456b44c59e42122c79143fd933a1a2c2ba43c5878a0ff456342d580020b5225bcacf153212aa259c19909ad1286564803d099d124e56b8461092511962648ada87ff27bc4f884b70965002600483fe878f06641da434183320d02158c009078d0996124826484430014110419b83360ac218dcc91191e19320d1c4a10346119418d84c48b7f0e0459e838283570e14587837e83532b240d48b1f035516f63fc80091466261c554435786ae2b5a2d6c7b9159d02a60ce80a88b571dd456645a98ee22b322d2c773159916863858aca8b37000440a4599834628e22cbc9b915ad06ce0d98a8c8b2b228456945938f6a2b3a2c8c7b1159d0bd64bd82f484ef000413b458b8006162a2c7c1a1132116364418ad08b13220456842d385a62b4a2c3c8ab15a516164548ad28b072294569443388662b5a204c1a108110bce1798ad08b03064c01441c983922b2a178c2f115a10af600282bc887710ec56b443188622b5a21cc43915ad05de0cf8176838b071456541af835e))) (q (ReplayFast.packedGroup 6 0xb520e2c1c5159507960f28acc8ff30a2c55f88288a07143428147f786620fac15183828e230cc438847f594ca15123f8ca7d0a891fb620b841903091fae2a985888fc3087c3efc15715911f6e75082968fb32b1c0898b010229132626486228faf381c7074033815a05f4019456d8052063422386d51a01017602e856d15951f5674587d38eba3a741f14731940a3bf2092c1250c9a2b1a38ccc91191e049439a8ac686572b5c76c8edf1dea18dc28583950e320f4c2e58731099d0c867198e3106420cac3e8cad30a362b422e2ce31168638ca14ac5c505291f3656c84950f9911c642d84708f9b121439686cb15951f2e56787dd0f82164a3e4cac9035e2bfc0d647c7959e040c5b4854885b716e435742cf85b60b3c569885715a11f0e5668d4f0a4a35646b747bf8072074c0d8437186e22b323ddc8d711b6061a3dccacf1532061c2f881028f6f35d46a78d588f6b264c33e89e884072b4c1018b3b0609119653c84648f671b84361819088373bec77e846b08351e5e239818914021e5a3d8c75b1dc51ebe56481830f391eb6254820a836b1f1c50981b48f572cd41b14639895218e22a3c10d1626043a147c1590a8d0a2e145828f15a11ea61b38b0906c11e9e3f285188f43015c1ea41f384260a8c4f58b7313c9009e56581f315a62b2c02784a9060a009c1d545a78f8a169c309479d959212543ce47858f0a2b3a3cfca7b14a11e7601f81a68f37024c0e3479587ee1e523cbc00303211e561bd87918126071a3c6cad115ae0a2404b447989522b4a0e5cacb03922c040e541f380ae11e20f7c32315c902860f781f30381027604e80a115c91e26516823c82b7056c4a6835e8f0b1f8c2f94783932629e452844c39592130c0a580208f030f7c262824905ed1dee0a9846108791dde04283628eeb0444018810c8ee7386c5698e3b1c7a146c703857a8ee329ec2a5476f9a2a345c0f681f503110bee32282fa858f2984163837785122b5a137c1a700d215fa08fcac703fe2d8c137411d823a047c572427786660a8413b405d80ba0ddc569472195ae123412f405f80be010c10f437595b629ec1ba435d8e420d7239ec0870e7a138c390cb4506bd19de0cf81908c432d041a345cf92ba25a457344c5959e178454c853a83fb13146818acb159233bc36a81fd1a16347a264c7210c410a5633b872105290a9615284c887c71c841f1450d898a173a15fc5a10a1909e62d0827883f713140fd82bf1b0d0a162d082848bd716842f5476d898a07f2007c1fb098a003a059c4c501650a4e0fd85a1098a0a4c7384247898a16840fd8246843307ec26285a1043109ce26281fb04e509fe26281fb04fd09d60fd84c50b4209d472644eb83f61314275476783f6131415f8d80831b13140fd818c805313140fd802884d713140fd826a81ff13140fd80fe8ba3002c2e8450b854a142a1cfc2a5073d173615285cc899f0a9426746278cee189a311c6770c450a5e3908296853f1c84753829e8ebb19dc769475b8cee3b523acc5d90bba061a3a7c969036900860d3802103591d3614483c906620d7a28bc517159d1d260c8867d105e279a2cdc8350b351d1e46988d5030d1d16252816104151ba653d8a5f0dd11d0e1c8808d031107160e28b2b03991956564803f04a219523a0c33106220eb2194ce31065238ca39fcad30ad628b42ca43999aca08dc6b3439187220e64572473d810e138c1ae473b95b629f42a54739959a29ec35285aa8e6f0f341d647359922193464746df9cb20fec36f47338cfa264c2024731895a3c0a389cefb0e263bf2397c977128d1cb656c849502fe1212395c5271c4a1ca67028e0e868f0f341a347279c7638f42938e050af51c961528ef50dc618dc2e684cf0e2f0e542e583d30e3107963f281e48523214442a8186848b0fac198837a8017131414882451a021c8c38b800a848b091400547238daa33b233bcad91d9a105476744c59966056465a42a5898a2b620fdcac90cee07ec2ad82a48cef2b44152804503f5168633b85a115a11c867558ea907b91c667ae825c8e2f07f405945e78bce16d429f471582ae069a389ca0b1412064233ac1cf0ce91b5e36b86a703110dfe04985bb06fd0a6e14d83890355058e0b189e88e230a8c1f583848e1b014c019c0330b01192e5af86148c9319243258ae68e172b1c32285af0a791c2604585a707591c1e56381910ac2131a382cac70c8a16bc2a043c78b6a0f1a381c83913d9124650b849115ad0f764b583dd15a11bde56385bb06dd04e609c852a82c7058c4f046ed80e20622375cad1056e064440f858c8dcf1b9c56646e993261552373ca7b0d711b9618e81888dc73c0c78283a91dd63bba370cd650f16359a36fce61041b39d474541e58b6a146207fc1e501fe083236ec0830ca51b6e71d86d99c1e389236bc083071a0eb236acd1503ae345a1cece81073a3a0a369cedf1ddd03de56582090d4a03da368cd150e3e345a362cd3b1a851b0e6b2878f1acd1b060ab84388d7f169409c85188b3720642cd46bd95a6160c5c682ac877304e409f83b88d77345438d8d168b43372c1478dcc81ef03dc2d046b9959a1df435546b78aea061a35ace791d1d19de6e5828b1b99015602a8676874b0e940c446b38efe0642358cd431ab11abe2ce853e827704fc09d85aa8b6314f45b281fe89cf) (q (ReplayFast.packedGroup 6 0x14bc1e949079c223892482ce3b114a398218ece31063a38ca393c7271149240e3e2853a920322ac00287b28e37345468b876f033a1c6a451cd45114523fe00284f691fb00dc0d348a39a9e1f0c6ac88a291f739d43ea48f99b0a093247bcc63158e31e439a827291eb3c0c26785cc825f04bc57240239592074c01181a88db71b6c45248f3817e024408648f188e611d40c448ef8aa614a2269cefb13ee3bf2056ce631cea0fec7454051811e1f6201ac051015a00d2171c4d305c523b634e8a0313c5086610c82470b6e23ae2938e0491d315ec2db48e5906a218a09ec13d15ad151e2a38ac68a832b1c4c185bb0a81236e45f88da8aeb1a7c2ba48a996ea22a246dc8a90e0d1b6e70e8ad315a2381c29386da8a7f16e429f48c7930e25d41e740d781ae231a46bccef0ad91c9e70e8ad31c22389439348c9930a153a454c0cb01a222a2383c7050e0d231e06a81a69183067432948bf8192033445443c78b3e0f1a45ec1ad0e371c6c38f81909177034406682fb0a7a2d6c38248ab9aca21f46b348a98cfa27ac202882f0d3a0642453c69d080904f60ab8806827304f409c40478c32156c0d3402d805a011a308c0f50c2122064fd89ff15cd177e2ef854d0c25218e56982ad16b6161a426c8b90321171e7758eef0b8d172e2e583d2900f133452f84328e4b34b4431456d9a5a21342b6432b91020caa313c8810e4916de40385b683f7213469681fa8bf7201c2fd43e9900e0fa2007c84d001d0a4e403884d1a5a189c1494219909a34b410c4273909a34b4139427f909a34b413f44eb909a13aa3b3c84d1a5a1d9a0c6c84d1a5a0632014c84d005103fe42680fe888f34b422345d19a5a1742005cd2d001634e46a6439591020e521e9c88107a522964038e508efb34b469b47179a5a34d22c0c8071ca5074612581d103591096212854089ab20e44f542e389aa0b8c1ac4047808e1602359c77d0d65003601b80c300191b760df859289cf00dc36e4275958e174c4c184e70e0d091e6968807109a091c2db888304e9173644085cd0e2d228e6b88d3b0a1d22861178ae48a2b1454126488d95b629842a1488b8932069a215c545173e202a214c42908560d7a444cadb11a21fd2441ce1b0b8a3872440cacd1e8e2a147a447b79abe1eda3d0c7a115a519fe124859283b719fc0ed81c089972b6c26684cb1742151243fc61716ae186a43ec2370466062218bce31062e38ca43dc12b021d21265688961109121e61f78ac690df1ec4779451d8a3a0afa022c045159121ae41782ac90c72134564876f0e3215b2430cb410781217e0a9857c90bb0fc442cc0b10781215e1a488d907920f02427c84d158e31e439a802884d709ac426cc4d189e06fa425c6751c511b0656b848f0d8109ae13580ff0e6a31ea2afc4970abd21262a6858887eb2b4c14c83f50615211e30c8617008a09540d34845808200fc2c4434181260d02421c38d011e16fa420cacf0f8a14ea41ec2130559134671884d11c6520ee1268d6f1b0919de71886771c650df61bd8b4506f920de36f87d285370c4414d8381011e06220a6c14d086501261af804906cd20ce1c7890e849b189c12642bf8c4e0afa136c62704d9178e31385e28423189c10842478c4e091a10cc627043109d6313827490630edc1dd837a905b294c324482b8baa25544a346dd818601442c043fd86ce0d8c14186dc82cb1a7c1fe413f8bd2059409f819090532b642058827891e1212196cadb11a20cb2412cadb153223642a548238a4639b2362cd730f6e149436240a5814e029421c4415882a2b6240cce31117e38ca24bc49709222b4240bc9e1173a278a40ac4431dd51de63f986a50ef1171e77f8f01095a3b6c2e347979df63bf45018796902738c471980df0dc920460028190901f020407d443b80da10ea1d9cad3054e0eca3cfca990f3d12ee71884bb1c6512be56984af00ae155a406c6a30ae9202e1a4854a8ccb13342a8465f8cbe19941fc46279b2609546c840b38c4e02cc4048d0a816702cc69148099a2a345c6818b311a01201e72483491c8d1e5e77d87971df91a462ee8690900b133452f836290072b240208251035d200624584a313d118fe56787e30d96040a0c5c18b0c7d17a656b8597171615ba2f2c5e50bd2061a3ffcad300ae0fc42ab47fd83aa0744572453f8b3e14fa00ecac707de00723fdcad107920a24100475d99de140c5648d1f1a421b54680832e8eb72a042a741ed959205440f681ac8e1b2b2c2b5870c80bb1f942e9854080b3017402c8ac68e1b2b2c3f982088def2b1c4c186f68453089c586822883c7234438641db83b6078c18847459aca08cc6b3436586ca2c341b3470d94be150a2ebc5d71a9e3572311c94d11a2251a094c6150252184a2d0ce311c66149c4638ad0853f0a7c2d04279853e188a126c24d04f1189e0598d248b431d6c31343e38eb63b92146c3e31d0e3a7a142c2850b420a3470c46e9850a385233ac2851c250f8e1f1875c852f3a8c14b425584aa2b22181c40515a627a44f28a3104260c0a31cc63915b1194627186508cb719d4564463f815a1c322cdc8510b35105e0c78744881b1ba456d42d191ba18fa164cadb14be264c523403585a200d2150c40d0542196a019c051006509de164841704ed19de45c84d1117e19da3cbc4750f2d0b5620883330502) (ReplayFast.packedGroup 6 0x206040863a92e7024c28a48c9811e043a18ec30f06391e7e468879e863f0fa42ff422f94fe23220f7cd651ace13f4455822f063e07ba18ec2990615037e48a8973063a037c510c8ab0a39287610988390ffd0cb656d8a990659286e56d822b94ca282a091c1ff024608aa50cca7906851fc656d87f0942f14dc1e047f595b61fd250ac17f1051284635683c088cb2b6c466846480db01b410f4a0f87523bfa413c17f104d06ce0d98ae68dfb019c03881ca8417077437e820a93e31c8c49147319e16133a296c7311df508ae4f789f10455145602c80570a59083e3f2820e862b145477d4203809e0c5410141df80ae0fc43ff88b7061907660ec81df0311166e4cf859a941715145d0854290c7218c56948b98f8a17842c8481995b6264c29c45f59c362b4c2fc85f51c6238cc40c8e29117219d43d989e79ade09b2408c78b102221f2096c51315b104ae6488c8f025604b24b5c0ff18f615ca096c71912d604b223dc9eb16ea279a23bcad915b62b34289853913262b5c23d84771592055c21984e290c73bf427089c3116a218a3d3cacd15061e9a4c5c675131528261168176940b154c32386148b4f17742d349fd825606224fdc09307c30f8456649f98fba16aa4f1c5bb0b49277e2a9861493bb2b6c54c88888917122c56c49db9c7e160247bcc63158e31e447b873513af1474292892684af04dc12b4273924e09cc4eb49d98a36381a4ebc5250a3927560e787c8855b0ab4569479d959209443ce40f795962b3435280f70277146409d85aa93a72b4c70d851b11d10dce5668a7b15961a941b9873901ee04ee093813a93a31b0c4e7c3990a3d2736409819d0975272e56889610a9a0e5a4e3cad31c3a149c49a490f87de188209eca5f027909c6487833104e11c561288714937f0cc41e689bd87de02c443041638eb2210209dc9e902c604ec0c849bb958e31ec392443d891e055c271843c93731ecc00188aa84e30e3c2df425d84e209724dbca99086d1c7e38f852a855b0adc156469195a622d435e80f30b1104b60968c908ad315a43484139827216aa21bc5ed086d26d67458296936302b414b499b8dc213da4ccc9cf0a5526463748e2892ff00e40d4495192a212ea156c563055908261048aca8d6f1a2435b475b952e25fc3ad48bb8cfa1a0c4f4479f94be1e7a392cd4f159a34ec6808cef18c609ac1978725159511fe648847f191d1c96392850f117525ce70e8ad31c22255c7128e050a4e245225cc1870d061a2c25c42098d12061c2b487e3041122fe5638a7b11521f9445f870689ab29e426a494f8d4a25ca454c8a9129d263e56787c509891f0e3e188f88b4f25842a685a69177147437083991176324464784f702560014455498d81fe0cba4c5ce29131338fc3be4985958e15ac3f986f692f738144ab479f93261e7a4b9ca831072205a4b7ce7b1d1d25b668a81f11a2d255e2888915114a146c70e857a87a73bfc1e949279a76353c15f453f8bb214fa450cd651ace13f445048bb99de2b2428e82bf0d86147e28f8d148bf73bec4fb8efc87fb0f6c1fe45e391762b1a142c5e30509084610882848bd7178c2f54395842217aa138c39504e116062c085fa924b1604733477d8b023992059c0b30ef909b66c5826c8e2f348438b48f3950a2b32461c925159d22064938ace8cff23cc56344ab89562b3a0e8c1d1159110ae2158ada80bb017456341e383c62b6a2b9c957159d105e0df867e8667105c56542a186660a82237c059158615ca121c213048511b601c811b03a6012c03942af88da11bc1574371959a16e43f183708f4f1a8c273476791023bf2273cacd0b761e9a166c8c30b1d05f6166817c84eb2b1c3f28274857f1d9c15f417d82fa139a4b5c46f08da06221e7c7cf0f820f3a112c2251df514564fd8efc849b35bc28a41fb83f609324b4cacd0d4616a24b3c0e5030d2596223850692c7143c38d844692bf133c1e9420d841a0a5a4aec1ad15f215f24adc2550d5107f60fe87168ebb1d7438b48a59c7a22924abc5d30fca249a4a9c2af0fb120763f187c6870b383c49a437f9596340c36a824686f70cc41e483c082170fbc085837a86df06ac1c2837f078a0dba297cc910256323a1e9c39f054a0e54297827107a60972097c81d115e1622096cc8f025a04ba3b2c6b30ed21d940b140f981f203d42954951833e204a270cefb1dfa0fe423a847309c1086627b821890b30fbc42c494f81b2032c068874891eb3bcc31386371dbe3b6c25688f489571f94255494d87c63bca4a2c41b04b61dd248fc0450c25090602c82408e4b318c677891f088e0014392484d9c6238cc40c884c8e7f20d439f49398ac2047a489cacb1a061b5413f477399de2b245658d030daa244a2e2c8a50b8a1dca49ace25122923c60df810287370fbc47843939d023a0c1c9839b15c924ce19881c10b7d222e564803f111524c619881c1070924be1198176925b07a4572492b9b1209b229ac0850a6924a677d89f71df9249e3e28592924b1f943e349239a3e1c5a48fcc6319de2b24223856d0d7613da28fc51f1a2d245671d88a4845708ac33e4913865e111a486ce611ce90af618782bc91e302441bd422591e23bf2111c223163e0892485c4471a8908fe109823e8aff194c0e641af829606ba177c4470a1d0bb617782ed0afd22ee2d788ba9213)))) (q (q (ReplayFast.packedGroup 6 0xc3653d84dc857b1334043835e854f0a9c186412382462b1a147c31105060af20acc159051e2e7c2b8470793e627d438348bf932622fa55ac561156901ae035806f03592a365468ada95871f145614ae390361dda570c9571cc12b7e56687e50b761afa56ec415146516c62d88ac683f71b540fd488b9592055c44546a9959212643548ac895ab0c443d546a98cb61964188803d0d512b162668a0a9587168c43f487b958e012c43d44e58d4e194a1edcad107b600fc2724a859e6a2a1254fcacb03a62a7a183c289060d29fe19886a6908f0ae454646ab959a1e2c3554047908e011c56849eb907229fc51489ea9513061c14885688107020c544496b971614a21bbc4cd14c20ddc1ae459785160a2456b867d1326165a3b9c96b0ee524862058530923b2b2424a81cf035123f656484950a66055c47e4845958e260c10741a5959221142c68497034922362d581270a31117656d89931119009e0138ad2855f16cc490891c823b0abc08e439d88ba000c1ce4ac187de0dea415c97d10a620aa372cac115b50b8656d88d30dc900b6170802c9583193c53088f0957f13343f84abd8096045a55dc52915732e2c2c44ab7893e129c57243e787ce0f0c4304ab5916a0b4a25fc5bf1dd50a0656b8281097d2ace2668550895f2b4c1fb82a3095d2ac6555832895430cc45454a8d94f2152a542ce610c3d29c63e983fb1d15293e0ee85189497197c3b34313959615ac51683128133023404c843094930e0c56680930fca0cf2158ca290561188e4be862289272b5c24784929487167443f42b1930e0ac23bbcad10eee163243cc1bf0ba621e44304045808a2b4250fc5d310f22a32473cac902a6073c0734231954208c22b6c56d159109be564803704dd15963618acc83d7061c2b281ea903b02cc3b68cee8d9b2b2c56481810d990ce619c88e689e32b3454284f089372b24568849b143d171e05c8a4a897312e456b418d831a171a3c3c81d159d037e06f8ad2855b0324156416382c62b3a348c69115a105c60b88786932b293c56c47e18f8a1f82340c9950d011fae3f58ad0863b0c745694a15894a2852413c82715b1083e1078ac6917322e456745698d9215a2101c20315a512c624584b091e32b6c2a88b990a8520465248ada8f1f0b3c538419b8d8e066a2f3c8e30bcd1cb65218ac88c5f1cb456c42d9849218ba02ac2d900a9166e3c7881085bb234c2cd418b85ba062a467c12d11e114fe467853e873b0e74740465d95a20f2432e4aaf810a1eaa224c0bb018a2b6c53c8448955b0054008876e9557006c00b876e95530a0c1c483648d5f238c35740478c2e09540234aa787120d9403d83828ddb10e437681ac954b2b4c1ac848705a5007e185801f0aad13ee56d8a7b09f5097e56b81570932097a0d2c1a515911a1634285e892f725ec568482d94b220b246bc8d71591282e5058ada95270a2422d46958d2a1a1435b495f95ae138c4af4967959e058a4afcad70502257a231c463152521b616b885c8b1722d42c5445f826e259a1e5c3cb07861ff2094c873056e21b409443a58816062422f828708790e76741839d07492a8e53085508ddb00843764aa185ae2b4a3ffcad305ae1ffa54fc04f05ed1ffe25487fe953b2b1c1f880570ee91dde5ab8558874f137c1d38776952705641ab4a1787e2285a547c7c50c2a185c2a985a30cf92a360df85e107812a2e0428a89871a0d8a42ec3cd10b92a065408ada950f2b6c54c88d915031fc45cf873a94eb193c56d4a738ee22b322aacadb14f615523adc7e514521d6a538c2131126155a118cad307d608c230fce7b0c3e1324314850b04ba172c2678f031de61ec43ed8a6f87f63a3a536c4cd0aa10c2656983c5097a2c141844a69958e179408f4a0f959e174c420499b8d962b3a484c27313361472451cadb14f60aea40bc99315ad172651688168b8f228c47c42a59212171c2e48a0f0549299e41c8ad2838b018403481c4946323441438a3094c72b2c0c4865300ca072a528c07f0f5525fe4bf818882bf2b2c329818902be072a521c17f14851cb625482c30e59247e56b848f029b053456b42f395a20d7c179808b123d025e02480968d3705fc34d8aca949f12a4413478394c223643c14a4d892212123decacf0f7a1f742c942f58fce0bd2525c6a10d6d257e56b8157097d171e7758ee11dde171c782895e8c47214c31147ab8f560d82362cd43159a357c362494f945a253a523c0590ad608c2522cac9091e055c329817f01cd290e247865a914709ac2868d0b1246228a40ec6891039290631b82251e06173626785cc947b144c1a147eb916a1faa4aec407030d0146563811900a10afe6a882be8ecf1d9c77d40e792ba2b22071c0e301ce069a1f9c3f307ce1ff23c3c7870c81274e70289d28b9b04b42e64681906a1a023b7c76f159118be049862f021928ee3e284e3010a1f8612a87e08ee32b6c3b84a3980c201a40e54a37959209540ab81a6946b29ec5664a3395b629e44124a3186920e243d447158e2a2b2242fcac90622196442f4447891e2b620d9c263036507ee135850d1a16248c1978447114634ec6a781fa8dcb2b6c52f86e4945f092c0d84a2388e220aa50cc8a1063207ba372c64f0a8518ee56d82b9143110ee19386e4874710ec219436987460da2182c3050112155a105c2490415) (q (ReplayFast.packedGroup 6 0x1cac3be4b1f9a762c0a17ec28905f928ce4d58ed892db105451947918f2204523d4c3670f520d8404583dd0f8a184a473cac9091e239a0fbcd151a2e25b40fb876e94871f14521407383a6013c0394b1d95f234ec362402795a60b5c0134b1b9c1e271a3dfc25102ae123c0bf87be963302f405c86830b8d16364d789b30b192c5e145858c94cb2a645324953958e0fbc4a94077812201da397c9550e5d0ca61948934962b1f9c4404b13911a1cca588c27312d10de653d837880eb29ec2e4406380c601842be406d80ea01b24cdc50f05de1c6428f42d190360b420cbc19713362b2a503cac9091e008218dcac718f20c6c4074679959205fc24a8678909b3bec5038efc90272b2c3c340ad9cda02b23e8cadb06d62a0225dc4bb109a2b442938ad289a3204c26887d0895f2b4c16b84ae961f2b4416583da8e772b6c46e873a961b276c51b85809617174c33d8acb0fd21a6c56443a18ffa0f2c1d08362957b09ac67747999a021e62535c9890efa28de4418e24901f33bc281420b8b4a082c2d441658d8e0592404cac702362af238bcac9091e28da2adc4151326203a022c55b008904060808a6a84d709ac491871710120cba584c99315b52c1e56383f1160b2b1c5698acb153a009a581c965154623e2580cac718f21cd427548f592461c8c07f432b87c623d41954a8d86d62a3257fc3eb05820dea57dc2ef0e46143a36bc3310dad2b9e56581db03952ae64c98ada9547353c1774a6b959a1f8c28c4a65959e17b423347c186621d043538043031103fe07f89230e2e20244c6479995fa342c38b8cef13191e4e2e887c0890f15b445885d715f22bfa099c793026204cc3cc8ae7090e163a007cafd001d1df6720877c924b390449245819c821602374ce3f124917be37485ee942b1ba471546758cea17ba4e3c6751c5509b66b8826c91f335c447c481d903a351a4cec81d1a91002e40e800a816702cc6a348b1816635222b6c0b30015141e2b685068a1f15b428745038ada3512135c26b0a051436135850c81ff03fc281487991622b42423c84715b517962f0887883d717940f545c7818a171a2bdc57b159d1d464d08750932f271c56c4677932e19da3d6c7ad1595192e3258aca8fd71fac568492192422b62147c28f15b51b6e5518ada857b297c15e437794ca0dda0daca6b03690b8606082e081bf037c36d42ad818e0ab2212c425158d05be333816e878f23541e3415f82be2b2a00ac29900291a564ce8694805b030c0164773942a2b622b4c8550ad11cbe429872e8aab264c2aa4211903a07f455c8d7b042224ac566877315f50b6e46f82da8f83175c3e04aff925608423e0c7c104212bf607f850c95f735246a287b695f32b346a7852515d52bde0598ab9801635242eb49d386d61cea186cadb082a14cc1868ad68b6f209c564431395961b1c189457b8d8e145a189cacb0fd20c4a15fc5b704e615ea13fc27f057d25a64e98ad0901b04b43e34789891612941a247518d421e2237ecacd12d21d44406461181e6184204cc28701320d822abc55715a51b862458a2d138e2b2a2acc497072d0afe4eb82be8a5327243e942a595ae3b6c76f86e3099e0e7c152825c88f70adc55c86e088c31bf423a8461091611ea0adcad10ab214a4145815a95eb2bcc3764209959628b41044af3812a10ca557c12d14352a5e1988aa88c83190456549f995b6233453e881093c717b454c862293bb0fac31049c99cda1b7a2a4c54916da093a4e3c48f02fe14c22e2c9c70b8a2452340c85311c21a02490c4a5124126663658530925f2b2c3fe817f0395172635285c8914b245445288830af523ae56d88df15011fae4b087ea91af10841b0445b80fe116a342cacd02e227e41ac467793ea1a12325c0570755057e0bf801b002e004c252815e865b2b6c1968ba113b90b7e26688a305722b6a150c2df054118664e48998859b192c30c417b9922323c38c86630ced05d60df810282e7005c00883c90e8105be0ba817302de05ec2e782cc8f171e2c56648b195ae1264144814d0792197415580968fdf2b6c46687f48723387456985ef0bf223ac33a422f94521fbc54b822e83ef07dc1c8480f932a2b5a2f3c5e715b51d7608d803901f5179e2f3875d01fe31e41358c6301620fbc56c86208c1729f44f141198232203a2f3c1fd15361d741358c630c162b342f387870aee23841ba408995a61ffc16b83f100ae02241ea47c18d8a24aa3d6c17f0f59089e52f888b15ad01ae564815100d6089a386c311155e0622375c8d70a1d190e3e087cf15cd17de0e78151125d17be2f785f7110638a22abc0570952155a320ca2d0e190cbe135832e88b316ec4c18642825f04bc568414f829e16520b8c8b3116205c422c8640884f2b444aa8853084d1b863758ad0884f2b4437086c30dd5108e211842701cd2bc62f0884091df2b6424a84848dd70adc47786ea92d71fac45a855312d51cfe39f8ad295df342c491441f9df612b420f8ad68d2b02e405e80c50d290a3e4c98a32802b006c00a828e86df2b340d5836f158d2bb63658829159126de28981028e87214c4db41f183e21d0a575cd5d1ae52ba629789008e932b4c70d851b126905660ac8ad68d1f1a3c3a4442b869210aa0aec15d03992b963e78a910e9d07ee6818acb159233bc0fd42fb85f62b0a2b8ca250c91) (ReplayFast.packedGroup 6 0x10e27b82728017002c3f28acc8057285453540279e6a39647308e7b14de187c3ed8edb053e0cac3728528804b2b6c3a38a1a801704b40058ad715b6037453d8acc801704b402c8701004a2b640928ad1004e03bc564817f059e1dcc09a8e051a06002c63d8afd1a1623d44ce85d704922b1c1f7867f1e163a5c3e2802b018602c46bd85910a66318c1ca8997132a0ebc5698adb1e6a214428d806307f633bc4c68133159a353c57c8d590a4a24ac02182db08be1e22015c0590e02009456c812515a2009c0778ac902fe0b3c3b98135158e0fbc12487c5022e043416c834b160a2b3456d889514f6079c3108067005616440c88241000a100403d86cf0eca26843664135859e2b1c1f78249037e17643d287a305b22c145668adb052229ec15c86fd0aa1009e09680268263073c0ae40db8f82232203dc093011e15fc2d4402795b6036c79a8adb00b21c040128125026a340c0058c7b15fa342c47a899d0bae381456486d519de263448587b70bd62b640bf8ad104922b1c1f7867f1e163a5c3e2848f1242009c0618d7b0b2214cc49580e5132e12a4569851b00c60fec5668d4f0a4a356402182db00f604c206dcad701ba29ec566407b826e1e22031cadb01ea03cc56640279592123c56d817f15a2009456383ef0e0209243e28059022e1dd416c8acd004e29ec198862110c20f74015807b039a0be40ee85a90eca1acc26d8005077a162406d80450572018c4fe8a42826b2b2463d8d0315b205fc1248ac707de06fc2ee85d90f461dd416c8d7b159a009c3ee87e7026a002c57e8d0b11ea26742eb8e0515921b54677898d12161edc2f5892b0f8617bc7078a15161a2b640bf848f12422d0479a8eeb1a9e2b342ec85dd037e2b441f78f0b15b23a5c1a58adb06ea0ae40798a7b0aa2396406e8a5714ba1bf41fd862114d63b6c1ac875906d6318c30181451cda13242c48e790bfa3a3c64887db04e60cac4bd8528826b2b5c56d864f14f61372099c90b0a062ab45558c8f09c61f02098cadb151a0b6c15c4125825a2b6c0928ac904922b6402c8adb158e05f41f7867f0a662b3453d80dd04bd049656b80dd14f62b32087c537158103d646a8a1a81e70ae429c4025804a2b22069ce0715a231ec07f8a6b1312383c0bd85030f8501f63dd872e804b0cb4198802480f709245638775022e0b643298005146a079c0c880678cc62b0a021ce6d1cb2381433a83e90bfe3bac70d884b131239e474787db053e0cac3e989c9122a38947078d7b107500961d88024805703d44ef4025825a2b6402c8701004a036c02280f300562b4402180670cb2133456d89550bc2282c19b88e111c626842a8816d00f6138c021407b95ae06d434583650bd20a2c1ff8a8f097221cc433821704360692033c4cd15b6019c568895504921f1417b840f039a122c0ee8a0b066e268456c8551026a05b4569807b036a1a2c069808b00fa10a4216857c80f7138c56b404380562b4401280db0bc21f14021810f0cb2194c1b183670d4e01ec56b8adb14c20854479808b14f206ac5638625010e21fa087cad90e02092402c8067039a077420782f709162b6c012802b15a22554079804501b61f1409a8ad3021e06d4530899308ba085419b816d0d16034c045807d06ba10a4217857c821f0094033804515ae123c0d440dd95b6264c36d40d383521d8c24b848f05c604fc2b789ef026501f656b85a30b3a19f4341868f0bd1010e1c683630116092402c8083005e010c43f8625158e0fbc0874067830222e2015cadb0056196401280f301b6019c5308a0b066e1a2c1b282831182165a033c02b0cb22b5c144836480572b640bf8495004a01140d440258f8a03740128ad101a622e4072802b0cb20d8c1d684cd15ae08543b48acc80572b6445c80e5004a2b444aa8adb01ba0504380824900b204d45698853005629840da821502da05ac033402b804a01641248701026a2b4c45c818105ee122c20780e515b6037456b802b0b3a1d5415c88a3159900ae568885312aa17843e282c50c3a04c4015858905161942033c359157500ae15b8885077100961298025043a0492012c8b901ca2b6c06e802514c208543b48acc804b01643808249117206040e682f70f8a094c06985e1043a2b6456b82890932092402c87a900ce2b5c14484990116092402c803d04020bc423e8025123e0acc015807c80cf0c440e28067086101f608b807d0c4a186a129cadb06ee22e40728a0b11c60ae44518acc842b2b6c36d85450363238c32741258cb203740a085e10e021f141b1836707fa022c14186130c36194c4a580f50c4a04c4092866f0ce222e427c80e5048104d60bf83aa81bb2b6456d87c503622b4406980dd0cb20d8c56684e315ae264c53d8a6c81bb2b6c3e281b115a2034c4aa88b901ca0604380824900b20eac17b8ad310a604d40c0848f075a0e2c1c38157035a074406e413595ae298422e8337026a19dc26c847a81bb094c55b40d392aa1784124805901160b1430e80d301ba189408b41b195b222e40d88adb132629844518acc836312540c08ad705120d9432c825f02ae2a4c22d82150a6600dc0d8447b88f62b422bfc1dd0afd1d0e4aa83370e850b4642882d0901f2364397477d8a1e14747038ad111d22ac412346678f32203a18dc79918c60c6a32fc65f07f2199c3b3472b9312))) (q (ReplayFast.packedGroup 6 0x9067078748836731ec4c685e10365036e06d87d28423147412041b39082340a0bdc48d1241002e566812d00162b5c16d40d388aa115c1cd81848017002c1718ac8801704b43e2800b0ba6119c566400b80162b5c16d8acc80172b340058ad901a60b2c5648ac707de0dec05f80c30a660b6c12f40d381a62b320b3c2910801036e1c286de81a7034c56b812d05b5034e3e280d30ba604b423340d381a6002c56c80db0bb217747858d7b18c633bc56486d51e6a2b6c53d8e970a260b6c1ba8edb02ce144c3f186a50f0e203437d814682cf340c1fd8e6d1cb23814286856d04d622c42eb839515f224ac33a83e90bfe13246a78c7b1dd60cbc48587c31c1e04cc73c8e8f0fb60ff419587190fa609cc1b340db95b603d47858c7b158e35ec7028c630a1a15b4677826b1162175c1ca8ac90daa3cd406983fb1cb229ec5688eeb00163a5c3e28ad91cda144c0d585090a0a14ec16d82491a063b6c197890b0f6e24ac33a83e90bfe132406d8ad31c36146c42589891cf23a3c3ed87b106563bcc3e986370dbe173448a8f031c4a3bec2358e0f0256063206dcd0315b22d042898f0b18f62b1c564817f0daa33bc79a8eeb0952156c02b8ab30aa2036c52e8a570f860eb20a2c6a50e6503d654a8b1481a72b4456d85a7025a03d2005cacd01a6022c0058ad115b62a6416d8ad7065a0cc41e48a9280172b6c19683fb1cda396422e8e1b1532263c1088ad30a3617e41f485ff0bc21f142338ac712aa034c56c8ac905b62b5c2478c7b1db61ef41ef87e71af6318c2868d031a160acc45886d519de0cbc48587b71256002c45c867b1e6a353c3e183b91cf23a3c13c816701c20b340bd81451e160fec7368e590a1a342c15988b115921b54677832f12161edc49583b91cf23a3c70d8e051c1e389448a86df052e1ec43138edf051a170449089691dd609cc77987190a5e29020b3c5e10f8a2b6c54c8ad310a616743de83df0fce0dd415c82e9116624ec169414595a62a641988853011629ec1e4874d0e12132c332838f12760d3c2c189c302ce136c4598875028a06ca0bdcadb15320b6c56b8ad3144a0ba420a86e081a72b6c19683fb1cda396454c898f042235ec631850d1a06342c15988b115921b54677832f12161edc49582c51c0e19d41f485ff08ba386c4258ad115b20b6c56b848f0bc21f142338c7b1db61ef41ef87e7117219ec79a8ad30f86034c7078e791c4a3a3c0bd82790dbe0a5c3d882df0bc203843098f0b129625643b3862b0b9a3c0c4908eeb1de50b7e16f80bd09f6105412f42df95b60cb454c82db15ae2b4414485e10f8a0dd416f834907920b2c49b82f2858b17843e2845d12aa177c162887f008a178456c8adb0cf61f141ef800b0fce2a643de8ac905b62b5c247846f08ce2b1c569885307de0cc453d824908fa1abc1a088e30ed621ec505885f14ba295c1c18685107911f62f08adb0f8a0f7c00587e715321ef4569885306ea0ae417488b312760b4a237cad30916289417484150a610ba6569885315b60ba44518a5d154910062008ad288bb11744c78ada88bb2b3456c8ac915b61f141ef8249065a2a642f082db08ce29ec56b8ac700ae05fc25482d70ab60ec455980da839b174c06681cc885f39b431e840f1cf110b673685ff07f5103e3748a3712490afe6488669191d04de5018475140213dc4e682be8087353c5668727122a010c13980cd026d04c60bc813087fb31ec5638d4f159a39b43ed832b0f621f4c77986df0c6e25ec2e6827307fa3c0a091c8c70245100615b886b03210ff6297822480ef02fc03b43bd87a221620bdcd4f159a386c5698339122a05ec13943b99c362b4c4c882f8875f2b1c0588952868f0fac1a343ad87f639646a78acd1cda0f341e48c631c0a04cc7078e791d1e1f6c19587b10fa63bcc36f863712f617341398f03062a11fa1bbc66905990d9e4bd86de867b0f140ff43399c2238942e2431786620fbc14d42fb9ace1e2c6b240198036006426840c9818e032425d40d981a2036425d40118022004c26842f99312276409942f78aaa2b6a178c64f13f10b8e56c84a50816265a16dcadb14f6037216cccef065d0ace4f8826a840338144bd85111249079e10082d903cd09064b485c0815b02b43e941378e322542062c0c5026e17742ec812d15b603cc56640f581ea03ca09bc00b0f8a06aa062c00b15b604dc15985dd0bb20ae45668a7b05b62b64096880d159a2b6c2ee85d9057229ec2f083310bca174c2a88771158e0fbc0df862107ba1f1412085790802135c36780c4848309043b0861085b71bfc516856302750ace00587c50355094e01b8532826f2b6c00582530ba617842ee85d905722b34096880d0ee21be423785790802135c36780c58d9a031409b833912360cf2129c00b0f8a06aa10ec45f0a31086e02c81dd0dfe072210bcd0b11e908564d389ad0eed08065668a830d71073606882fa838b25143cb41b5891612a42c341ab825a164a0b5c6b302d5069622f840283032a643c1416d95b6211c1a2813706d505ae26c819082bb245449241458f8a2a4452e874e8283178454c880e80872b4c48a8727062e010a09fcad305ae2c1a09ac9910e5504ce707802a824b242c4b2410d98f618d463c40ef83821cda06dc3310d4e2b1c1f784ff0386036c0c4407b833e1342031c71909a1) (q (ReplayFast.packedGroup 6 0x3f66808c6319de0cbc564849504aa3c2c1fd8e590a1a34ec0598abd0f261b1449584ff07d239b42ff833107922aa413b8e9700fa386c5698d43158e31ec1f78ac11086030c05f85370ede1fb40a584c3160623bc6a789bb0f92069c45581890772127419c81e9033e07044998e6106ca03f42b682eb191e1df22bcc12d00fa2b2c2b28acc8adb1ad43ed829f0b820a5473a87d50ad915be39a82468acb2a0446e85648adb3b8425c84ad07c5159647587868aab155456645638d76143c4cd80d109ed15565658acf00fa2b4c5688f0b0ad23964631850d1a7602cc55e86c51af624ac019879309fe0fa40968e971a8634043f1880d159233bc0cb86c7065e1f4473683fb0bfe1ad43ed829f0aaa2b2c567812d0fc620343638d7b1d2e01f45658acf15a62b442b487d107f639b4785856315a62b2c0e3841d041218c4148873e8ac739645658d3b18c62af46a18d0119de0cbc56485070482398473a87d50a1a02cc362892b00661ad43c984ff07d217fc3ed829f00fa26ec4b485c1052a3b8425c84ad07c51556563856b0ba6065423385070e161f2c3e782411cc239d43ea85490bf60f8c25c8edf145a264c3528a7b02463b6429589ed02ae123c41788bc8a9329dc2de44db91ee273c28e44d385de12fe2b2851c8927264c5168ac70fe629ec46d448389720f8e1f184da88b712b4243444b955a134c18884bf03690d1627b850e867f20d415c8253945a0de203ecad900fa2b2c56b8ac904be2b3c096848305120f240cc88fd04aa14ec19885e483330cfc22d40f7959628b420a848d159a29ec3f186a506f203dc09d8835032e1a241b8819904a606a203ec07d15b50846336844a80fb2b6472c8ad315a2146c70d8e0518c6143469d80b308ae2af436285eb0bf20fa456b8edb1a8634045658acd1a9e2b3c6bd85690fc624ac785884b159201f477586a514f62234677832f0a0e09047078e61062e39b4216842f07f639d413c89b510de18cc096840104ba0ff42678f030dc60fe43cb8edf0da20e6414682ef04210c5e56686a5145a0d1203ecad702ae123c72c8c630a1a34ec0598abd0d8a35ec4958033159a2b2c7858acf0fc62b44569851b1c36381422b85eb0bf20fa42718edb1a86340420583a909261b04677832f0a0e0904730812d0f8e065c2a48acf0d8e065c20585691d2e2664262874300fa10fc12a8ac7140e0c5a2a4c519102a14c2275cb03107613ac294c52f11550dc656585630e3d0d161b883448a1734ec28e8ae904fd141e6a78d59159a20ec4e88b028a072b6c53e88cd0a8913ee09981b59cda0fec0da44d995b629f41b5854a829b053415544d7850e1cf221bc603122a132421b4051958e0fbc02844378c523984200896f086d11b619c8240836b17fc0da443784ba1f6c26c422f9c0a39b456982411c1e08bc586842f08fa13ea1edc40109ad0f4e4378f03099e180c3ea84c91dbe0f8c77783d28683142c13542cf8a3a25ea117c6e9045e103a131c9db161a08be28d87d681df03bc005850711962b6c54c8a1a836b132428140ef8a0e002c4b68ac906822b5c0778ad902fe123c254853081df2b24283834115ae002c569897710722b640bf848f059e0f6c1178adb1532236421b8531161e141424f84a7036a25244598a0b04c6021c003833101dd0f6e1a08ad70a0e2b2456982cf15b205fc473848f001620e44bb8ac715b62a6446c84cb079a14c458781b5116e11b436b42cf859e214c1ed451987f6144e301896f09f709e427d44db8802136a26bc4d704b9142e3918aee801f03fc391800e80fb178403e44d990de1362283cacd025a15cc56c89bf158d140e35a84fa89033b7c24044ff9c362b4c2fc89d90ce90cae5688e05065513ee31487db080213e643784db84ba136678184d7899e0ff2146ce8b05190f8e1f1862a89730f8c77a44878f6218aa240c7b11de911f673c860688df15b42ed445d8ba2176a22bc56d0bad100679a850a87fb3cd42e5412382462b1a0d9c1b3159d026604c8ad681e703cc56d43df93a62b6a1d7ca8d15b505860b08aca81eb03d456743ad956a2b4a0bdc17b15b10e6e4b58ad0817b02f42e3438594ca2b3a1bdc549159d0dde1b3850685c302ec1704135826a0ee21b3c26b0a050b7e3f285d305bd079e5668a8303cd0d061a08ad8801f003c49142fd87d2180a0bcc49905f905860bc8161039509065688e0504810d060058adb0a26298458488f0865b2b6c53e87ee8657383c3a48e6085e704b406e42e9825a23c20e2c1c5158d0b7e2b0864708b10b1652586610cbd0ace2a98376852f1784563897d117d088641788af044106ce3448516806738145688ad31c36146c4c5400b959a002c56b812d05b5002e56482e3159a04b42b9812d159a0b6c56b800b0caa002c5638ad905662b340198ad115b62b3453d812d15b222247028d7b15921b5463d8cef01fe06cc48587c31c1e0fec7368e5915fa22c457c892b026639e474784870cea0fa42ff82db1db609e414b8ad7091e05fc29842b387de02c4310403395b629ec0968ad900160b6c56b8ac902fe239c563841509022acc3b8803314620c3404883ae852f04b45668ad905b63b6c56b8f351dd6002c73684a90e923c2c36f82970f623bcc31b85cd1e062b1c1f780b100a22b3477d8efd044a1e5c239847510121dfc1d7824913f5) (ReplayFast.packedGroup 6 0x3fc6a18d59158e318c024883b11f20014455852f0a1d00be0178ada813734ec4b28046809303fc6a18c631ab220ec47c82fb068900be5668ac700562b240178ad715a604b453d8ad90c5e10542098411156614e4405804915b22b4c161805f95ae19740cc4049851205fc56984a9058612640ab805707ee0f5418282e70092285c3298482805f00ac564802f02fe2b62017c0c31c0a2b5c0158ad315922b3c09686d5158e015c63d8eeb1c3a3b6c631850d1a76112c0598ad91e1600bc2f085dd0bb23a5c1ba82b901e635ec1f8808905ae1ffc1a483950a1214141ea83c10426026c01d8d03027e085c12d8d430d8a353c20d8d59125613ac33a884b074e33bc26d402f95922b5c56c848f018600ac569812d02ae2b1c02b83f700be09242c9868d07ca14d401784e28a6b00ac5638ad90112194a02fcad315ae04b40ab8ac700ae1dd456c848f158e04fc044853b0ca60f9201dc2370df60de2017c05f022a00ec017821e81872b245638ad300562b5c56c84a9017e030c299899689070f943c044758cf618e20cccad705120f2412f81990a650dce5658acd0fc60dca225c0b308ad0e8e5688ad709c60a243fd878d074614d2108cc91191e13dc3358210805700ac56d43e584aa06b21edc01109050e7672c8edb15ae146477e8a0308ea0e7430184c901ed08de3f1880c81ef3b6c56b896f0b861f6c3ea886f1dbe01ee31986e307b500ae567812d15ae00c45658acd0fc62b643e38ac9032e0b5c2258c630a1a34ec0598abd0d8a35ec4958793159e2b2c56687e308a617bc09687c70d8e1b247858edb15ae3bac3528a7b038e140444685630056174c20e8467036603cc1ba83e51cb2238470e83e91d2e04d40da82370f2d00ae567812d159a2b2c56c87e30f8e1b243638a7b0a022b5c564848f02ae065c01587470a7203cc5628a0b082a176440386c10b261a3404a8a070dda21f451d402b98c6143469d80b3157a1b146bd892b0f262b3c5658acd0fc6114c2f789bb1c2228545868c7b025a2b643e386c90d8e071c2b18e6d0d4a29ec4468eeb15923c2c6a78edb15ae39641fd802b0bfe1ad413c84691cea398403d897b01ee097a234c3fb09c626d44378633080209741fe84cf1e061b8c3cb8edf154211a43ea456386d616e41ba444b894620a2082cacb1a7614340598abd0d8a353c6a18d59159a2b246808cef065e041470e884b08ae0a141c883e908a6134c70786b51c4a1f6c22582628aab08b40e045139c1e1ad471287db122a243413144db9a9e2b34631832f1cb2387463d8ac71a762c0c06589910e561c9c542406392ae245403184db124d086663d8219158d018e7028e0f1c4a018a285c3c9033108de11b8a3a897f2b3c54c87e30ee217cc08186c7066d018e031897a8433032c06c4063922a018c13f40d99a76318c47484bf01b2067c3a2821880f73874712807a89b7067c06c84f6897f34ec47480190022134445584be89a726243958019002222ac41d44c398c62b1c63c856e84c7180c3ea84c904c501ee69d8c63122a037c06c86eb09ee1c6403d44bf8e32091a250cc63160112766488c8f0e32198c4a8444b9cea112c730448391d211b669d84e107f22ab426944539a762af46a18d0115962b24677832f0a0d112e06f82c9122910266778ac91a9e2b3439281e8874f276c58685270e51032e69d8c63065e0bbc065403180622b6a164c01901b2258a07cc01901b21c6a023caa304d900c6564803115962b3c56687e3025a0b241d38ad315a22b3c0188ad915962b3456b848f02ae15a43f1880d0d8e1d1c365812d12c20dd451686a50a722b142ec859f082a1b0421981ab0d1a011c39c8095140e03e42cd86ed147509c62ec84b3012609c21f2cacb067e0f92178ca5f05e10f961898208874f00c456683a7025a20621d3cac900622b3453d8ad9147a105412f4339825a144a138ca5f0ad225844108a890e8e167c138433594be04b440682e1066a150a164c2e105921f1c19ac8d50d110ca62368e6083d312fc0f443018d4a0b961ff8404857f193c1a142639dbe120a0fbc2bf15d1032e48480cb0a1507a668084db159500c656d803115b101f6631856305dd00c6566807d159e00c454c8acb0fc617cc3e386c7066e069a082c9e7073204120d3c9930ee105ce229837c820b279c13686c30a3e0bba018c12d00622b3403e8acb15a63a5c72c8e1b1a76318c55e8d430a1a02cc3628d01129e2b24677832f1af6141c3c9892b1e1626441dc84ff04c612b44c98eeb0d4a29ec20280fd836a28cc2a84031959a0fec72c8c630a1a34ec0598abd1af61e4c362892b09fe0fa42bc8e6d0bfe0cc42aa83c9159e17942848b410a0a04b474b807d1c362b4c6a18d0115961f8c31f8f0b101a14ec5648cef04aa125419780fd0ad61cd40188ac9092a095413b833107de2b0406180bf020a14dc3f685bf0296130c477838707160c443e4849d125900c663c85070bf60ee435a87db053e069c3ea8e751cc207a4680832f06620f245548e590a1a34ec0598abd0f261b1449584ff07d23a5c70d8d431596141c1dc833904fe345468b8aab0ede07dc37786f1010a05cc1d383651db20c0417283e5081200c422541e98672381c13f8e0f15561aec19441a795922b2c1f184b91dbe28b44c986a514f63b642958a6d02ae0a240f684a10669))))) (q (q (q (ReplayFast.packedGroup 6 0xdca097cacd0fc61a94516813a82531a2438740c987ee03244a8867d011e0e340f9838281a3074c02781c8819b2b1c39a8c7918c6350c007831a814733bc1b38d3b0a0e07ea003c41b000e1d9a02fcc6318f2128457d4037938e29aa015cacd025a017c015800315b214e420a803680bf2b64001802b0596017c564403785962b5c24683c9074500ae066802b00062b2401b812d159a2b5c56c817f159e174c16587e50a72119c3e384150e2e1f341758476806f2b5c015800315922b64165849902ae06642718289079200dc21881790146142406840f78512142a068c17f15ae12640ab819909c6141401b83070cb228bc0e040cd95b200ac0018ac7159205f40cc812d019a105429c8acc819b2b24001825e818f237c2a540c387920aac1e0400395ae000c01582e3159102963058acc8133012c0e9848280ff174c03f40958c8e24e203fc7e50bc501ee471882a804715842c54003959a0cc456c8f0b00562b3c0018eeb1c0a318c2868d3b089602cc6bd8235072a350c362892b0cea008c6a78d5915ae2b6c0968ac902ae174c33d87e50356123c1f28255140e07443968d7b0a0a142476d8e59013208941e583e9082a104c12983b109fa01fc74b80948047000c2e98adb0fca06ac12a812d005619ec56b8ac902ae281c631850d1a76112c7028d7b072a02cc11a86c5125619d436a8cef1a863bac56880231db6278c16e83c7018e14e403d8e97036603cc70d84151a06215442586e1065e218c581822e812b20ec27d400395b6000c56c407b919a29e441c8ad7088e055c568853901e61fc427187cb082a215452d8a550dc21b0421988ed0516212415b835913020aba001cad10046000c16e8961025a2b1c0158c7b1dd6146c7028edb15ae318c2868d3b08962b346a78a7b032617ac0638e1b019a17e47368ac919de055c36a844702fe030c0e8884b13b60d0c20a89a11e16265c24f84a708ee0a2c2828d7b072601242ff8e0f048210bc13c807b019a008c568802b15ae2b1c567812d00062b340638ac914f60d0c20a8997094e111c23b82dd13421d641f788d509662b1404986c1012a2b5c0ab895f069a0d541c18381047e029415484f509e101ee3c380f30522340c2a687eb019604bc4b487b31cc626c473a886f06ae01ec09581f71dbd033656b802b159e04b40018acd018e29ec5688961004620e4271853f1592055c223817f01e60d0c28188550bba153420a813d025e1b84360828b012a1a44476884913960644094819d04aa1bb2063ca7b05ae2b242ad8342800703dc70d812d004600ac72c8c7b15a2146c7028edb18c6143469d844b1a9e064c2f585f907d233bc0618033000639b41fd847d0d6a09e46bd80490482398473a8f0b1dd63b6c1fd89b510de18cc72c8ad718c6100403d846904ba3b7c06680c701a20ff414684f7099e17040148f0308da25a2001ce5901ee33bc0618033159e353c0968ad10046050474b8d7b1e16396402482411cc2008c568851b1c363814631850d1a76112c01581930bd617e41f48c7b1dd63b6c28c8efb1dfa0fec5018a010c0613dc26480290a1e000a07bcac900562b5c0bf844702ae2b346a78cef03a2396401581931af624ac70280490266318c2868d3b089617ac33a83e90a1204b45648ad705ae156c53d8ac7101612a402b850502fe111c0ab84e31dd63b6c785882701ee094c0da8e970762120c55084e484a711ac20d841f03820f0c1b240f7958e2b244af8ad700560b5c2548827082614dc7858e59032624ac70280490266383c631850d1a76112c2f5867507d204b42ad8a7b159e202c1f885050daa31ec7758ad100463b6c0a088391d2e0f0412983c31a06106c0658ae10a31000e56b8efd1df611cc70d8eeb1c0a01241208e6101ee25a40018a20850f032c4b4419398f62b1c631850d1a7602cc3628aeb0526003c17d88fe804700ac56b802305c62b22017c1350a25008e015802315a62b6c56482c10ab604b40178539159900be0158023005e2b3c2e9812d1592097c56b8ad903262b32140cacf032a1f9432b87c8846b318c1358cee832705fc20a84e315b629ec0ca854b0d5223f41a48a50830b340c13f400380060f6a011c02315b5036e022855c8047008c0968ad300562b6456482d70ab614e4566409995ae055c2718433050e174c0ca8467035a1bb404283a1046a28ea011ce5918c6143469d844b1c0a00ac6bd8395016633bc13586c512560e441f48e1d1096350c5648ad91e1600bc56785d3025a2b44775817f15a60b5c56b848f07d6008c0ab81d10a12141472c8e1d1db62b346a7819514f6356439681ad09a6075411283b107863a5c450841b01b620ec28c8adf06c101fe53c8ad709c6055c140848f0ba62b3427387e5032a119c3b885bb0d46202c503836b0b4a064c0c2807f0fc2026443e43619c1e39844e68934844b0cc42718a8b14fe062206dcedb07f639b42ff84c915ae055c72c8e1d15a62b346a781951ab2281c26986b5036a1f6c270822510de03241cc807b1076036c76f402395a6013c01183d4868b25e446c8a2281b331e470e8ad311ee036206fce1d11f21b6406f42e789c602141c6833106c10a4e2868d3b01661b145758529001d07de14983fb0519030e69d8c7b01fe350c6a78d59159a318c28680b30d8a2b1c4f3826d03ee143a024cd3b18f6) (q (ReplayFast.packedGroup 6 0x1b24363812d03c20a8c1988ad103be264c0e387950ee20484226818705222934571414398c61434677826b1162115c7028acf1af60e5401b805d163a24ac33a8d4f05ae0fbc1fd8acd1cda2b245688acb1a06002c36a850900ae0cbc69d890b163e0bbc21a85051c1e28541d385ff034614744ab807d025a206203ecac9159638147078a15095e0fec7368e971cb20be435a87db053e20dc1054037958e2b3c56680370ba61f943e281aa806f2b1c5678acd006e01f456d83c70ba604b4136407d99de318c63c8ac70e6a34ec1bb8e050a1a09ac458845706ce1edc2f58acd109e0fec02e8e6d15923a5c72c82871cb200dc6778c6318f22b1c39a8d3b06ee3814286826b1162115c1b387b70bd62b3442783fb00ba39b45648e971af624ac0518f0b0cea04cc1f486b50bfe1f6c14f8d4f00fa0b045678ac70ba62b343f283eb006e0b5c5238cef18c6213c69d8ac918f2017472c850d04d622c439a83670f6e35ec49580a31c0a115c2f5867507d2353c03e81331c1e2b6c568820f04c6264c53d86a5083a1ce41588a2d062614ac1048143106a048c4f642c181be20dc730820b08120a4c1604287806217d436a82e307d2026c76c85ff0066132435a87db041620dc1208b1f1af509b617081b284c70cc456383eb05460fec73686b50bfe3a5c3ed829f15b635ec5648ad104161a9441b8a4912f60e241c7851d044226e201bcacd006e08a60968818841f29645098ae4806f0fec02e8e6d1c0a318c2868cef04d622c469d86c518f22b1c39a83771592244c1368e5903f6383c01b86b508ae17ac33a83e90bfe3a5c3ed829f15961b546818ad11af6249c4ab883704173c2c1718ed9025a06620d2c4ad1e160a92011c5530e3a008a0cccedf097212b41f1405d825a2b3416d8adb159e04b45668a81119a3964631850d19de09ac45884571c0a35ec1ca8ac906ca2b2c36a8d03065e242c3db892b0cea0fa448b891912363c2c46e88eb1d2e2b4458f813304c63bac4c988f114b2294c02e8d4f034a34ec5648acf159a0d9456586d519de318c681832f025a2d042848505150224644888e8315b6233472c850d04d622c422b8e051af60e5448587b7125619d41f48b1f04c629f447588dd1236245c02e8d4f05de0fbc2568eeb026625947858e9703322b445678ac9025a2b341b28a81123224447418adb119a3964631850d19de09ac45884571c0a35ec1ca8acb0daa340c197890b0f6e24ac33a83e9163e383c50a826314fa264c47588dd1236245c02e8d4f11e2294c52c84ad1dd63c2c74b851b069a31ec065851104163b644d989ab135e0d5426a41999c3a037c3d08e6101560acc19c88e904323b6419085d3032a055c0cc8228834b2b4c120834d1cc231ec14382b280bb2b1c02e85d30fca1914323820f101a19f407281a484c735ec631850d19de09ac4588ac9159e2b341b28acb0daa340c197890b0f6e24ac7028adb025a2a044668e59163e04cc22b83950cea0fa44888e8302fe246c7858a7d1d2e12941c084af1a9e0b7c5648b41159e2b341b28adb025a2a0446688eb0702353c56584af07de35ec631850d19de09ac45886d51a060cbc48587b71256381472c8b1f0266383c69d8457072a19d41f489111d06246448d8f0b11ba14142848e9715a2015c21a82e31db202ac4ab8e6104721f6c25689930442098c47885c314b2294c1a68c7b0676068c12342df8482398411c87db03aa25a42e184ad06e5075669d8ac915961b546778c631a060cbc177851d019635946b38c7b0fca0b7c527859b03a6072a0d1ca1903de075424481a28677264c53e84f70d3a27d419d87030fce289423f40ab9a762b2456586d519de318c681832f1a9e0bbc53e851d0196359450c8c7b015606621c0c917158e174c3f2820f101a039412b437385c63b6413142b3847e0aca178cadb0a7e0bc21b2cadb025a15921b0c4011db213e21aac4f3112e1dda1a6ca7d025a174c3f2898305621e9c27387cb136e0d64148845f115a15c422c431b81a22402183cadb119a04b43fa42eb925635ea166cadb14f2264c52f88cd10210b06096856c856708e411787db053e12b414a42af851a0a52155cb9f0a890a4e6808acb1c0a2b4470e82928553297c41087470b3e20cc38842a58fb60a7c14ac94d025a0f8a149c0d911d22aac35d89cc84af095c1b54261858a0b342a9826081f338145688c631312127407c4261859a01141fc84e10b46074c4ad861681f3143413588b106ce1edc4958133131203e40c6425f8c523984200820d09f1025604a8ac68417262421b41cd959a07343bf85b3158e015c105425395a60eb42c2867d0ace2572106ce6d07f608320f0c1970f8d06466318abd0cce242c6488c8f0e32198c28f413780162b2a088c63103c1010e76d83fb0bfe132435a87db10de18cc7028e0f1a9e2b3456b8e5915a2318c70e8e250086398441b8e75054a0f4c14a8efb1dfa04dc2e04067800a2b1c08881e700ce0acc0c8423f8b8629c211cc3fb12dd08be1fd860280c738147078e2515a234ec631806283ef1a940f28a88838327d4453419d959a01fc3f285d315a21a942b485c9145a079420288351176236c54488b51122085458c417982f22b2a068c0d1159506665658acd0fca139c05281dd047205e20c9c3cf10fd05e625480570f5a0984497413b8d12) (ReplayFast.packedGroup 6 0x2b5a03bcacf0046000c3e28ac70ba62b343f281aa808704b40118ad1159e000c56680770086169c01282368087318c286802300062b3c566807715ae2b6c564812300162af445884571a0239b43f182d71d2e381472c81111af61f1c4208f0b18f60e5467786c70d921764197896703221edc495867507d20594775833f14f61a9415c83751c3a15440a3884b14ba295c5138a2b0de203e423f8d17031a010a012c6c7004905962518aec82471f8c56d87c70d8e1b244b3899f09b101de09183f1159a0b5c56d8acf0046000c56b8e971c0a2b44631850d1596340c03b800b0952015c04a83411cb229f463d88b108ae35ec1ca8ac902fe04b436a85090a0a019c0df85d90bba3c2c17188271dd6105450e88f110160f7c6778a5d07ce1a8c197840313c2242c3db892b0cea0fa46a781cd03ce1f0c0e284bb1c1e04cc117802712f624540a1c2731c4a08445148e1c80cf2b2c56d812d02fe0b5c1f8800b14fa025402b84a9110209241d58827082a104c208880b0a6e218454e83dd00ce194a091cacd159e008c00187c5158e174c3f281aa8223174c3f28880812b174c3e287e5035501de56d8acb0016233453c812d0fe9017656385d300fe21342968713012a28144ba89870c8500de09682e10f0d008e56d8acd004629ec179402395b62b3401b8a7b132612b47758acf00ba318c2868cef04d622c422b8e0515a234ec36285eb00462b4c70d851b0bf235ec495884b13b601dc3f186a5080a0cd4014407780ba39b41fd8ad100462b4c28d8e1b1c0a318c2868cef04d622c422b8d3b0d8a17ac2fc8ac9006235ec495884b13b617fc36a803715b62b3453d89931a863a5c681832f1606383c120842f00ee28f441b4077895a3bac78582a480533c2c74b8e59006604b407e40239c0a318c2868cef04d622c422b8d3b0d8a17ac6a1802300ee0fbc56d8acd006e29ec4c984ad1dd62b3c02e8ac91d2e0b5c6bd892b0cea048c3f186a51e1605945668acf02461f8c56d899300520cd472c4029806e048c56686a500460fbc56d8a7b13260b5c02b830313ea27cc27b84a915921b545678e0518c61434677826b1162115c69d86c50bd635ec49586751a8601741f4811102662c7c0148c7b0ba604b42a889a50d4a2b6c53d899300ae0c0c56885170aa21bec4d4837904261e3c0a141659a020cbc0a28e0f142a0e9c096833503c2396409981b501fa3b641818801091e014c2998484828b34ec283414383be1dda091cadb159a29ec4c98a3d00ba39b41fd8e0518c61434677826b1162115c69d86c50bd635ec49586751a86340c1978ac915961b5458f8e0f142a0e9c2ff896505ae14140118adb159a00dc53d8993095a3bac1988e971cb229ac35a8f0b054a04b441b81b501fa25ec76c8d4f132a0b54177841301be147429b840509fa0f9c0ee817880472b6c5668165159e2b3456387e50ba62b6c01b8a7b13262b44107814315a601fc158816b0d4a15ac0a28301080a008c091416b80ba39b41fd8ad102862b4c28d8e05159a318c2868cef04d622c422b8c79158e1cd41b387b70bd634ec1bb85f51c36213c56480310daa026c42589db0bfe00dc0fd8e0f048210bc11484ad1dd639b474b88371e160a920b2ca7b05e5050e7028c630a1a33bc13588b108ae31e4563873506ce1edc2f58acf159a1f944278adb006e29ec4c984ad1dd60cc41fd805d1cda2b2474b8ad107d635ec49580a30cea383c50a83a70bfe05943528f0b028605ac3f28adb132638140888133066a39620b5cd01124e08044ab86b5054a0cd441b416595b62b3453d8993147a00dc2568eeb07f601747368c630a1a33bc13588b118f22b1c39a83670f6e35ec4958ac9109e028c7028e0f142a2b2c36a8d03124e080435a84570bd619d41d385ff1d2e2b444ab88371e160a920a1c993155a2aac1888a49053207cc4f9871a82233c2c3528adb14f6264c2568eeb1d2e04b411b80fd0df627a201bcad1159e00dc1f7805d0662050c0888acd15b6002c565816515a615a43f18a610f8a1e6c3738a2d05ee071c39c85bf02421d4c1c781870522088441a82ad02d5050e568811115a6146c70d803707de2b6c5678acd00ba318c2868cef04d622c422b8ac91c0a34ec0188d430d8a17ac2fc8d7b028624ac3f1856910963c2c17189db025a08dc76c86c703ee0cd417082710c9d07de74b8e6d07f617fc2648d7b15a60fbc1988adb15a2396401986b50fb6066441b82410f3616fc1c4838f044226e441d8d4f1ab1050e5668143025a20620a1c11119de2b24681805d1af639b41fd8c630a1a09ac4588d3b0d8a350c01886d5065e026c72c80330d6a2b44569851b1c36381422b85eb0bf2212c4ed85ff1d2e1f6c14f8b1f048220dc105411180ba2b3c5668ad102861f8c09682370d8e1b2414382db05ae2b3c0a184a3159a00dc11b8aed1db204b47858d7b054601741fd8e6d1d2e38146318e5905523a5c16b8acf0286128c5668adb006e1f8c11b8aed1db2017473683fb18c61434677826b1162115c7028d7b072a2c7449586751cb20fa42ff84c90d8e04b478583ef15a2083c13684531c1e04cc35a87db033220dc4bd89bb148e152453d8739145a107408881f702e20a4441a88ac85531ffc4948104850f04b456d896114be0cd43a3864f0a8a23cc154426d85ae128c56d87e3046e))) (q (ReplayFast.packedGroup 6 0x383c50a8b0d025a142454088eb119a3964099822f0ee63b642648993107223c4529834d18f6032c4ab8e6104721f6c105823f086a246c48881a304420cec1bf40db95b629f45688ac70ba61f944c188450a82223c44c889f15be002413a881f0eee28344c9882d05d1001e11c822f1d2e1f6c14f8f0b1cb208fc0038ac901a3082c775409d95b60aac2a5400380062b62011c4ad0549001e72c82b280072b3c00385e115b62a6404e80030046210205ec1a715b502760118007159e2b6c56685e1132612fa021ce631cda04cc35a80bc8047318c2868acb1a060d044588457159e001c2f08adb15322b444aa8e0500862b4c70d851b10a60504736800b1a7600ac6a186c5041e264c34085eb0bf22b3453d879f0ee20bd415d8e5911c624ec52983fb07d22b242ff86d51e16008c6bd87cb12560d64677803305a6163419786b51db22c7c13c82411cc239d41068199051a17044b48d4f019631ec08684ab0c5a0872011cacb159e001c56d8ad100862b4c0a0800b0056264c5668a990ee2238c56486d51cda386c28d8e0518c6143468183411162115c69d86c50bd617e43cf8e5907d20fec2ff893b1a862b1c63c84a10e6a026c67781fb0066090435a8e611cea083414f806b04160a342e0802312d101ae5638ad300fe29ec340899310a60a5c0e08b8f056e094a021cacb159e001c2f08adb15a212a416b80430f8a002c33d814115ba02e41df81110355010e5658c630a1a340c1a088b108ae2b3c00385e115b62a6456889551c0a34ec0158d430d8a083c25689930bd62b345438a7b0f3e1dc433d8e6d1016396449f83fb15921b54282806b1af61f2c4958cef0cea0cbc1f48b1f085a383c09986b5024600ac5678007159a2a1c7368adb0f3e0fec72c8e0518c614345658d03068222c469d86c5132629ec15d8a990ee22b240358d7b1256350c36a8cef065e2c7c09986b508ae17ac33a83e9085a2594282893f101619ec25684a90bc22b444aa84671e16353c17780431596015c1f582d709520a8c2848435013a2a7c06884550215010e77580db1dd6353c56787e5150e318c2868acb1a060d0445886c51af624ac7028adb0f3e396422b85eb0cea0fa421685e115321f2c4c98a7b05762b2436a8a53095a2b4410789550eb60e6c1ac858d1db22c4c02181dd0635036e06f8e61041a0a7c314840104ba0ff42678f0310de3b6438b89af1366036a091cc7b01ea3bac6a780cb12ae398473a820d053e18a407c8e1d043217041468f0b05290446124813e81f32b6c4c98a7b0576294c54c84ad15a20bd41ac8f0b0b1a0d8207acacb00ae0fac16b84a90546142421a809d153e0344191825b08aa24c204ec15f10862b2c254829b031211542748319125d01ae5658acf000e00ac56d8993159a29ec15d8a990ee22b2436a8a870f3e0fec266893b1cb239b433d8e0518c6143468183411162115c69d86c50bd612b46a185e115a22b1c63c84a10e6a1f940ca809b0e0a33bc0fd86751c1e04cc1f4822f0d6a353c0358acf159a2b1c3f28adb0056264c53d80070576294c54c877112762384568820f0bc21d6c383809d00562b3c0038acd150e39b456d879f07f639647028c630a1a2b2c6818341116234ec3628d4313262a643b88ac90daa128404d8c79158e1cd40fd81330d6a115c2f5867507d208bc5688e0f095233bc16b867b1a9e008c4ab8e61041a0a7c73a893f12aa0e6c1058d7b051a170426184271202293422780d0813b0a5c203889f144a1924534406b9c3a389407a850507d60b5c25482a304620c2c00f851501261fdc122838b0cb20c4422a844509da05440358177045a027207aceeb1e1603d448a8e611cea083414f8295051a170406c8d7a81eb254425d80850d56088a05ec9b10b82170c14f82ae81732b6c0058a99076a0d1405c86e50b6e2b5a03bcd7b18c62c7c16c40439c0a383c1fd8d7b1cda2b6c56785e115322b44631862319de39641978f0b02660bbc35a851d04f2255c12f4023958e1cd463c8d0318c6249c6bd4007825a2b345688acf0046000c0218007159202f47368c630a1a01dc55e88b108ae340456985690a36386c56d8edb15ae3a5c70283fb1e162c742f585f91af6283c420892b18f61764677884b0f0e03cc19789db067e39640c883a90f8600ba05ec0f915b629e4569883915ae123c5168569081621042ec82b9075e1a8407a80bc81f32b6c56985690ea20ebc4cf816281eb118c4f64077959e2b440218ad3000e15a456d80230006002c564807702fe2b5c247892080ef1d441d7899f02c5001e0968ad100862b4c28d8e1b18c614345658d03068222c422b8e0515922b3c07a8d7b072a17e42ee85d9037e1b540118003001601dc56d8ad71d2e2b3453e832d1e1639641f482b9108e23c41ef880b19de297452b86a307ce0cbc48587b7125600cc11787c304822d04284850505c63bac11e802714520b14003868507de245c488834b0b1d03d6096802300062b3c565800b15b62b3456880f914f20c1c72c8eeb159205fc36a8c630a1a340c1a088b108ae010c569851b1c363b6c74b8e051e1633bc197890b0f6e17ac17585f900660fa46bd80f50f7a04445688ad3159e000c00580c515b620e456b8efb1dfa0c544ff85cf04c229743f888f1122e27041a741118a3239843e1824081f32b2c564802305c6) (q (ReplayFast.packedGroup 6 0x275c677402d80ea226c249401f95b22b3c003802b15a200b4569801f005e12bc5658acd0fc608dc36386c9050d00be00f8adb00562b1c0178acd078e00da017c0071af6318c2868d3b016600b45638ac9019a1edc4958c790e6a33bc42780a31c0a112c1ca86751c3a212c7078b0d085a0ddc74b802b1596340c48986d501be10bc3ed829f159a353c06c80ad0415007e016800715a60b5c6bd8acf1d2e39b40158e0518c639641fd801f095e2b2c4948acd1e1604b411b810502ca3b6200fc00707f60cc472c802d15a60fac25182d70546007c11880591c3a2b6c631850d1a76112c7028d7b072a2b3c74b8e6d016600ac5638c790e6a174c01787e91e162b2467780cd109e0ddc3db85071256383c099867510962c34712847d0d6a1f6c14f8acd0e161a946a7899b1492008c1c488371cc222ac28e820b052604b42b6402f9d2e001c1fd8e6d1c0a00b470e8d7b18c6143469d80b3158e2b2c11a86c51256212c5698e591a86353c6ac84d30d6a1f6c0158d030e6a017c06f883708960e5433a83e90bfe0a7c1058ac8805b00ac096802d10322b32016c02b095a001c05583ef16822b3c0968adb15a2146c631850d1a76112c7028d7b072a3a5c73680b31cb20cc41fd807d1c3600c42fc84a5159a0fa4016879b046e16fc7858cef15da0e3c1c4826b1db208846a186c5137224ac017883b1a9e3562016ce5915a2146c631850d1a76112c7028d7b072a01f470d85f907d202ac003803107f600ac256812d1d2e39b40598d030682350c362892b15921b5406d815f02fe12941f7833110860a841d2804b03a600b40b080d30391036e76c8f0b005e2c7c16c407d800e0cc40158ab901562d04567812d15b62b4415184a3159a02f453d807d145a1a943ca81c70a021f8c11b844d0242049c0f086c7149a1e1c148881b106a1ddc4f689f5056d01f605580071a9e0fec7368e5918c6143469d844b1c0a35ec1ca80b319de09ac362892b0cea0fa42ff8d4315920fbc5a085050a1200ac5658d030daa015c1978435163e0bbc0d18e0f059e01f2055c12d005602ac40c8acc8157001c6bd8c630a1a34ec0598ac9019a1edc4958c79158e1cd4677884f0146381422583950cea383c50a8b0d085a00ac74b8e6d1cb20fec09986b50fb60a7c055800707f639b46bd8c630a1a34ec0598ac9019a1edc4958e0518f22b1c39a8cef109e028c72c81330d6a112c1ca86751c1e2854586842d1d2e1f6c14f8acf025a2c2c5a0802b09463c2c4148ed9033220dc4bd8acd1a9e143c20486d504c60612055c031048220dc105406382e22392003c02b000e2b3c14740239a76245416480de800f00ac56d8acd000e04b42b2400795b22b3c011803115921b545688ad30a36386c631850d1a76112c7028d7b072a17e40598d0306821b14495884b13b6350c56d802b05a22b3474b80071dd612b44c982cd1e163964019812d11d623c45298cef065e2c7c1208e610a323b644d789b31356101c26a89eb0eb21f441488a250f9615342e7855c800f001c011803115921b545688ad30a36386c631850d1a76112c7028d7b072a17e40598d0306821b14495884b13b6350c56d802b159a3a5c0968a81119a3c2c6778e59065e00cc58f822f0482398411c87db053e0b8c76c8199047e25a4031802315b62b340158acf025a2a044668e971cb234ec0188c630a1a340c1a08d431af62b2436a8ad115a605fc00384a519de0cbc58f82411cc23c2c05986c5125600cc11c851b1c36112c70283950bf2212c4ed822f0fb60a7c1718ed9033208fc4b48a7d0b76353c0ea406398f6353c0654007959e008c0188ac90daa2b44569851b1c36318c2868d3b089638146bd83950bf202cc68183410d8a24ac42589db1a8600ac5668ac718f2128439a85d3163e211470782410ace103c1788e591cc2001c4b4827f19dd008e56d8acd0056008c096856480472b6c5668a7d18c6143469d844b1c0a35ec1ca8e97159e02cc0158ad11596340c1a08d430d8a24ac33a80db1c3a212c0858eeb095a0b347858e5907d2018c1f88ac90daa2b6416b80890f4205fc282812d0a12353c0f78d591076134c67780ab045e1c9c73082390a32008c76c823f091e086447485d315be065432d89cc80c7318c2868d3b089638146bd839501662b2c68183410d8a24ac33a8acf0056042c1668e5907d22b3478584ad1dd6036c70e8d431d2e2b1c63c84a10e6a174c56c82d715921b540bf8b1f026608bc096819519de018c13f8e61047214640118ed9047e2654247865b11d2108417384d082172b6456580db095e318c2868d3b089638146bd839501662b2c68183410d8a24ac33a8adb159a00ac0968a81119a39641f48f0b15921b5406d8e1d1a863a5c63c84a1163e33bc0998063045e0b8c7308ed9047213243ed8199047e353c06c40db98c6143469d844b1c0a35ec1ca80b31596340c1a086c5125619d46a18adb159a29f45688acf0056083c74b82d102163bac2568993059a2b6441c8f0b1cb20fa456486d501b6353c677832f163e383c099812d11d623c4529834d18f6032c4ab8e610a323b644d989ab135e101c27982910eed042e56c802b159e2b345658ac901b6353c02b83f10daa2b6c56882d118c6143469d844b1c0a35ec1ca80b31a060d04362892b0cea350c1078e9705ae1414677832f163e) (ReplayFast.packedGroup 6 0x2c565898e8013000c09682db1599000e0018ada800f003c0f44003959e000c004802b0f3e2b32001cad900062b3c56687e3003e2b4c56885690056002454c820f0bc2214c01889550f961f1c36386fb0de60cdc4a3897115a202741b681f9141a16643bb89a31352150a001cacf003e00c40048a9915a200ac10785e1000e0fec72c8ad310a6146c70d89551cda318c2868d3b089602cc7028d030682350c36285eb0bf20fa42ff8ac90daa000c77584ad159a33bc197809b00661ad46bd87cb163e0904730820d053e18a407c4003800e0fec7368e59003e340c0188029159a34ec631850d0682350c5678ac90daa2b4c5688d4f00ee09047308e750cf635ec00189690b820a347028e1b01661b14495884b1c1e10bc28d844b0bd617e41f485ff041a0a7c0114003803e00c436a8009153217840158ad115a6214c4aa839b1a76000c6318cef065e032c1778c7b0a3a06546b284271202081424880208053001c1fd8e6d1cb22b4400f8ad30a36386c7028c630a1a34ec22580b30062340c1a086c50bd617e41f485ff1a8600245678a9900562b1c63c84a10e6a25f403d8ac90daa026c01986b5159a33bc0fd82411cc2083473a829f1af609fc4b485c1051a01ac011c01f006200ac105401f8056002400f8acf0bc2264c56684be803f00ac004801f11a21034566401f95b2318c2868d3b01662b2c68183410d8a35ec4958d4319de0cbc56486d5163e38147078e59026625945678009000619ec254800707f639b422585eb0cea0fa42ff8a9915a200ac10785e1003e015c1fb82d70a0a3c2c5668d4f0f960bbc0118a990bc22b2c33d8acd0f960fec73686b5095217fc6bd8ad1041e2554429839b0052141419880f480533bac256899314f60bd415d8a5306b2163476c82790c5203e41068e6112f614746b284271202081424880988047037c70e84af07aa0c1477584ad132629ec53685090762010c0f78aa10432147432987e511d2072c71985a112a2077446285af06b5007e56c812d1596002433d800707f639b4631850d1a7602cc68183410d8a2b3c6bd892b1c0a39646a184a115921b5458f81330d6a383c22585eb0cea0fa42ff8ad10056083c56385d5076214242828f0b159a06543e58d4f19de23dc4ab8e61041a39d414f801f000e0fec7368c630a1a34ec0598acb1a060d04362892b1c0a39646a184a10daa2c7c09986b5089617ac33a83e90bfe2b447078d4f11ee255c730820d053e39d4563873518f200244aa802b10a60e6c02e802305ae0fac56586d507f63964681820b051a170412381a31202013c21a40239dd618a407c401f81b2170414681991db2055c503872d044900260048ada801f318c5638c790e6a143a004c02b13262b640048acd14f628f2004c00707f60cc472c8acf00122b4c00f800f0056264c70e84ad1dd63a5c7368c630a1a34ec22580b31c0a2b446bd839500462b3453d86a50fc63c2c01487ff042600ea014cd01157a350c362892b0cea0fa42ff8ac919de0cbc0a28e0f0266389435a82a5106e245444680c88047318c2868d3b089638140048d7b072a39640078e1d01662b1c63c8735159233bc066884f0f6e141c4958e0f026619d44258b0d000e0fec73686b508fa002470e8e251a76318c67783771e162b246bd800f0056007c2568eeb1d2e381415288371a9e008a007cadb15b200ac0078acd025a2062007c00707f639b470280091c3a318c2868d3b01662b2c68183410d8a2b4c6bd892b109639646a18acd1a9e356426986b51e16007c53d844b0bd619d41f485ff05ae00ac4c983eb095a3bac74b8ad1054a20dc06f800f0ffe1e840448213025a142428280fd03de279441d869d1c1e389448a89cd15560bbc1978cee801f340c5658ac70e6a017a004c02b00122b34096881880132b6c631850d1a76112c7028007159e00ac00f8ad1001e35ec1ca83ef0662396428d84ad1dd602cc4c980091c3617e41f4802d0f3628b45668a7b00ea1a944548213080a0e0c1c48d4f13722bac4958028805b001c1fd8e6d00123964015801f15a235ec631850d1a7602cc0188d0306821b1449580330d6a350c28d8e1b089638141ca85f907d217fc2568eeb1d2e3c2c152883704822b2436a8b1f065e33ba004c01f0056264c5688acf041e001c00783ef06622b3453d802d0ad21e6c51680750d4a1f8c10988351126221c44d840500120e0c1ff8215071e066c35b812f0eb204040b78192805b3c2c00383fb1cda3964631850d1a76112c702802b003e2b646bd839501662b2c68183410d8a24ac33a83e90bfe000c5668d4f1a8612a44c98a7b05ae003c19884ad1dd63a5c564850502fe1b54677832f163e0bbc70781330d6a0a9441b812d0a1225ec53680fd036a14742028ed91aca07744ca820715ce235a007cadb159e2b1c00f802b13262b3453d819d1a06128400383fb1cda3964568851b005a386c7028c630a1a34ec22580b3158e1cd463c8031001e1b142f585f907d217fc6a1802b003e3bac74b8d7b125600cc35a81a5106e090458f86d5159100b656d8acf0056007c56385d3005e00b4566402f800e0fec7368e5918c6143469d844b1c0a00ac00f8d7b072a02cc5638acb046a1b14495867507d217fc6a18d030e6a31e47758e97159a353c02f8d5911f2383c09986b5034a20dc4bd8ac90daa)))) (q (q (ReplayFast.packedGroup 6 0x29ec35287e3103202f42a88a6d0f8e396436586c70d920c7c5648cef066e0cbc74b8aff07922a5c550800d017e1dbc00c8135001e1f6c14f862900f609741fe807f10de3b644d58533100223ba003c2c309460082002cac715b62b3400f8a9b00622b640048ad3000e12a400182c304062b2424a8acd158e007c2ea8adb15360654260831114f6156c0bf800b159e1f9405e8a6d0aa210ac47087ab14b21c345548085000a0c3c14c801513ee0fd41ec83d707660c2402c869703fe00742638647088a029c34e87b50ffa279417687c90486055c41f826904f61fe40ac8169093500c60158572803f2b6c5668a7b00062b640048ad305862b24003855b158e2bfc1988acf025a06fc3f2853900e9002e09681e2800f2b345658ac70e6a31e4631850d157a22c4677805d109e2b640018ac9092a2bdc0048ad30586149c70e8adb1a9e2b3c6bd800b0ba604b40e3892b1a7600ac01d80bd0c7e20642bd857701260a141c880071322019c72c8337120e3a5c00f8eeb09460a8c242844d0489007e1fd8e6d02ba003c3ed829f120a02b2005c12d141d00260188ad900062b3c56d800b15322b3400f802b017a238c4708ac9092a204c33d86790f0e264c53d855114b2133440c880b05ea17841e48505126e2a840128a97001213040e7891d04aa092c02286150c260b9404581dd100a072c1c3838b156d00c65678adb00162a6400f802b159a206405e88e311c2204c4c98a7b1016178456387e500e9002e04d8d4f159a2b3c018800b00562b6c1988a7b1326318c2868d3b0166000c56c82cb1d2e35ec7368ac919de05fc36a826b0d8a1e4c4958049159e00c40058ad9159a00ac56d8a7b132628f2024ce5907f60f240968a6d143e2a5c0478aa100ea31ec024865304921f8c2f7864b1a060c7c1dc8043001e014c3ed829f1cea1f5401e409b958e04b4047cacd159e1f942e98031001600ac56d833114f6264c40c807595b2000c56484950cf20f24536868d0982009201ec0d1011d00c6565809b15b2000c56d8acf159a2b2c3f182cb06620f2450f8ac9092a1a9453d899301820fbc3cd80b9025a00c431f868d004601d42028213113a18641c1803d0191030656d899315b2000c5678acd15961f8c16580c106620f2450f8ac9092a1a9453d8a2d158e19042b586cb0a5604b4063409b805604b404d40c983da0c42063c03d15920f24198819514da07b401240c195b629ec56c80c1134228f2060cacf15b603042068aaf0055030646a88d3041102ee1448533087902e6567800b159604b404d40ad9cea1f54096808f929a18cc03d808f04b9026e56d8ad900062b3c4c78a0f0f8a2b1c29d82cb037e2b02047c3fd00fe023c04d86d2807b2b2401e81f5035102ae3ed80a390de01fa04dc4ad1db5026655e899c8033049455188f88023006400888aa80cf39b41fd80670a4e01aa03bc6b50472148c04c4027804e000a033ce1b15a6019c03589d90db1017e02f882300ed014e70d83288097012c4ec805281333964482404793ce274402340958176030419f40918f322bf410b408f9e0a1cc2044cf03073d01fe781873080fb384450a407b9e16100203bc58108f901ae4ed85fe80cf16042ff405f8b02180a02ec3670f6d014e4528e62809724547314043819623da01dc0a3159100de0638ada806701fc563402f82622b2a016c12d156500a6495879309fd009e43b88710c25009654b870c8047008c0158acd0fc60fdc151800304ee128c16187c70d921b1c3658ac9092a1f344c98419021e178419b868d09de0df4048808f0fda014c13782a680471f140018903098a06fc57f40218fda23ba00ec4c70d0e0dba004cac91596057c33c818880072b445668adb00122b4c00e8acf000600842b487e30f8a04b411b81ab0d8e17641b5837480432b640108ad100122b4c00e8acf15b614142848c630a1a2b2c681834111622c746bd892b159a000c096832d1cb200cc28d8e1b1c0a14946a7846f0bd617e41f4857318f62b1c0a08e9714fa3c2c5648cef0daa0b8c1978eeb12160bcc3e18edb0482398428c8efb08d60e740958b108043007456d8acd000629f41798ad6803b2b245678adb0006002c565812d15a2002456985690f8a14ec2ec802100062b3c0058acb15b61f14096853b15b20cc42f28a0f158e1e6c1f781bf1682210c2df838906a60d44011848f08161dec0c4801d04922034576845102e5008e0018ad705b62b32010cacd159628b415c833f02750026004802100062b6c466812d143500860018acf00162b2c56880090b4e2b340968025046d002656c8008803f2b3c4c78136801f39b41fd86b480132b6c001801f159e1f14004812d0a7617642ee82b908921e1c5664009959214142848adb025a39646bd8e0518c614345658d03068222c422b8395163a24ac33a83e9159e002456b8003159a0254563805707e231ec00f8a7d1a9e12a40078e9705ae2b440bf86d500ce07340df85d90bba3c2c4cb82e3082a3bac40583df11e228740f383e70d46297425d8cef038a27844f2832f12161f0c7078133045e009c48a814312ad007e0018acf00162b2c3e28adb159a1f8c09681ab0bb21e1c4cf8a7b0e721d5c2a8400f85ae2b6c0018ad1001e2b3c2f08a990f8a050456e898f1172164c5658197049212a405c83bf027d003e56d8003159e) (q (ReplayFast.packedGroup 6 0xe1449b809b00a20f3404383bb011a2a6453d8096811b2a2c03a83630516023432c808f092e0e5c306408f84a205fc260897e80a301445638a7b153223442a28061013609440bf822715a2278c56982d70131014653d8a9911a2027456b8061082a151404d825102fe01441138ad1132e278c23c4051813602c44688a9900c2105453d8545099a027456b808f00a22912053c0a715b502260448a1c814f029c0568acd150d02b656b896d02822b4c16b8994814f026c128817f15a2029c5668a86814f2b5c445409b959e009c0028a871599023e56b848f02ae2bcc360406b95a22b4c28d8e1b1c0a39b4425806b07f501060f58041005502262548a66810b201404682bc80ff2b6c04b842b06c501c656d801b08562012037c01b15990046099898900220932034cacd15060c942734065800a2b1c2b386f680c32b6c53d854a8037006c56d40298d8a00a200dca7b0aa1005e56d8a7b11a22a6404e400d80362b2c3f18a7b001a0014013880d0d8e1b241b5812d0139003656c8061003629ec00b8ac900ca2b1c1288151010e2b2c0968097043e08cc006406584a2021c436812d0692202c04e8097082a01b43604061802e2b6403081bf13b9018600b806115b20b5c20a8a7b159201bc00d8acb0fc62b240308ad9082a019451f869b132601a2032c01b159601942da812d0aee0dd2032c01b159629ec032406f958e062c1f8886d016214841a4812d03060274034cac915ae123c0a980e700e20d5a032c7e3025a06ac2a2874b0ef10186096801b15962b2453d84dd15ae054c2a884cd002e01843658ad9091e039c4ee8071016e02d4186843880c31f8c0ba89dd15b1016e3c28a7b00d22b645648ad702a610542478357133e268403887b9032e039a00bc05b1532006c56587e3002e1b2c08187850be20ae200bc05b082a2b6454c801b1596005c53d878500c201a40138065003e2b22034c64f11c60272032c2511591018626684e30a8a06c456b405b94f6018400d8acb00b6021c54c8a7b14da2b241288151043e08cc2804061800a209202dca9914f6152c3c2855111c2238c19b875f0d1215d202bc06500c2087a00dc00b00362b62005c00b0011006e01a8057010e00d454c805b14f6025c00d4057800a009c147401b89522b1c56480138036005c009825102a205fc10f82330a02298a01acad9025a016c563801b002e29ec16b806905ae016c563806f00b62b1c1f882d7095204b402b8a7b006a19ec01380bd11d6237442b87871472070c5648417039e12541f2406f800a0cc41de4069800621741a4809d15ae291201ac2d707e202c401a885d10ae030c405809d02921054390405b825a016c2e98003159205440e7828080b7016c16b8ad880b7002c04380850fca2a642f6806f14f6025c6a7806d1df601a40cf80991592054432b821f00b61f24401806504662b44702808f0e7216ac1f084910d4616bc2da880b097611c46bd815b056e38745398e6d07f61d1469d8cef0eda02cc57581fd0d62279c41d8b1b0db2057435a845d0bd619d40358d0315922aac00d80170026234472c8ad9120a12a43968e75041a298c76c829f090e31e44c682ef0a3a23a42e0828d090201fc044803107f902662ad8ac8812f138c40b8a6c810b04b456c82d7079a002c04387e514f6277419881bf0a1214140378ac9098205442ad84890a7229b40428362811f002c043855b14da01b42fb80a480df09542c9406980d201ba045c01b002e076450440858aaa087a03ac3cd06b901be037821e80cf2b2421481570ce5017623784570a4a34ec059404981620462017c6cb0f3900ae564848f0e29009e004802a801703bc56740098012000c013800b15b20b2c0df8ac0804f002456385d3159d0026567800515b600244668aae80132b6c0028a790f8a2b640018009025a0bcc29d859115ae2b2c0cb817a80132b6c0028a790f8a01245698ad900062b34004812d05e6164429d8ad71596123414480c5159205f4013800300162b5c56c82cb0826104408740278dc200bc0138abf029900260248ad3000a00244c28aca805f012456d800515a620e446f816d01e2245c2ca402795b22b5c0248ad30dc2000c1e48adb000a29e43e282cb0a8a132c16388790116009c01786bd10d2184a017c0050006009c43286bc801704b40058acf00922b4c0028ad900062b6c0a082cb07620eec017404995b62b3c02e800514f2000c56c82c3025a037456b82d500922b2c0338acf15b6000c09680491596001453c80dd15ae2b6456e847480cf043c0c784130c7101263e28003009214ec0df8afe80bb2b1c56787c50ba604b42338acc80932bc45674045826a220c4c4403b80fe21bc3ed800e806304b412e402f95a22a640c088d915ae0a24246896d0996025a003c00715b1008e256807e8043263400c401f95ae123c0ab8af50d81007673683fb11f500563b381a10835003656687f30e71002e56d88d10455002600280c5108900165648005017200ac56d8003159e04b45668a7b08562b640048ad3001612a4161820307ee0c7440c899314da1c342ab829d00ae12540bf81cf02a20f943c08aff021e1b7420b87e3005d002e1fd800500062b640048ad30586149c70e8adb1cda318c5658d01157a0264567812d00463bac6bd80b91a7600ac3628793095a264c49585f9159a) (ReplayFast.packedGroup 6 0x123c0208acf159a1f8c5698ad9006e2b240cb869300b2000c0048ac701620fbc11d809f01d226f2020c53108860d5a00ccacf18f62b3456c87e30032065c406401980062b3c56687e3015e1a944468ad3145a3bac70d8ac9018634ec677876d016603fc58e8d4f0d6201044c680471af600644c88029006e2b5c0ab825115b2123c76d80091d2e222c0738ad11c0a0dc428d85690db20fe4053815d00f500de0018ac915ae055c5698acd15b2123c56780c702fe025406b80e301ce01e40eb81b9037a024c01b83ec8083000c5698d0115922b345678ad902fe340c56b80c7091e055c04a80e700f2075c0dc81bd012600dc56383ef0a8d00de5168acd0d4a1f8c2b58075025100b6001800905ae2b24057812d00ca202c436402785ae2b240578065068500960b38ad28047138c5368a7515ad004e55d8ad080232b4c25182a30979002656c8013159100160018e6d07f60c7c264884b1a9e0e341cc808705de021400886d9001e1f6c011801d120a273435f80930d5602a2001c005004e2b3c0018a871599000e5668e97001234ec05c8c63006e2af43628ad91af624ac3c9805b158e2b2c56780411cb2001400182cb011231ec0138051159200840be817f0bde010c03e8045004a03040af800d00a608e405180f708c202aa012cad9006e2b2c02080030cf2009c0288005056a00b4096880b07920092021c03715962b2436a8cef1af6340c02d8c7b1a9e010a01bcacf025a009c0028acd0fc6203402882b5006e1cec34440ab95b202ec001405f82ba017a02dc05b1599001e00380a2806b00d456d4091841e2b6a032c55b15b5016e567806515a60104006800307922b640138051000a0ad4096802d00b6202c01b8787159619e40124065959e02ac04887e5019201943f28005004e014415a812d101a02b42a540c995b2000c13b82cb004e014400282b5025a2b040848107021e203402d80370d120cca055c00501560cc406580030792009c02882b515b2253c5658aa9159e1f94096802d03562c2c54580c88197174c56740c984aa19e406481888123009c0028a87159d017e02f80c0803334ec3588085003235946b38aad0da2166a03bce1b15a62b44702851b0db201da047cac90ca6023a018cac902fe0014043803f123a19e456a40238902116c01180308043340c0488ac919de2b2c68186d5004100be01787de814b2b343f280a4809f1ab4508804f06790326564815113a9031e56482e315ad031601387bf15ad012e569896900960072051ced90fb609e47758ad71db212b4051407782ba01da061c00b159604b406181bf1081030e0058acb025a030c5638a0e8187002456c890f00262b22060ce5907f60bf2042c83b1af501be00283cd0662021403740bf959209440a587ae8157009c096846480f701ac00784c900f5028e31480a280f718a403d40a3814600c201dc76d01661b144958e051c36212c0148c79108a2634035801909921b64314815d007600c203dc0ab006300c403d40438012010a047c08f15910216043808515b5025e04b8ada80ef01dc007405b80b6112202ec05d159900c61fe8030817b2b2c0058d3b103902e60048d3b18c61434059400d801a2b6a05bc2bf15b502be53d8ada815b095c56d40a5814a2b6a04ac09515b5029e18b8ada813f1e4456d409b878e2b6a04cc69515b502361588ada81170b7456d40838e722b6a03cc1c715b501d620e8ada80db237456d405b933e2b6a02bc8df15b501464c98ada809b268456d4041800a0b34013401f95962b3434c8138802f009c5648251003d004e5678adb1532015c00980bd1599004e04d804115a22b6c0098acb002e2b1c3f48ad702ae00bc25b404195b62a640268ad70136004c5658017158e17b402889a1133e016c057885b008218fc566405b95b6107415c405195b62a6402b80611599013602b8adb153202f456640398b6a06ca00bcadb0072013456b80171599013654c805700262b2c56687e314f6152c3c2804d0d3617c415c404d80262b2c54c8acd00ae29ec2a587850a8a133401c8017082a1b042828509091e0eec04d8051009a16e431d404d95322b3453d854b082a2b2c3c28531013e047424582510a8a04f43f183b70162024c0268441087e20c2026c6a501e616d4089811500b2016c02682ff0a560e0c21181ed03e1016e04f84b1096a099c1328079084500e61988057159a2a6453d809d15ae1514266854b00262b2c3f1809b079a0fbc35380830072062402d4039891e004c56587e31532026c0588051012600e408d806d03c21c5a036c4150fc62a6429d838506f624f44a185f1022a26643448059009a122c0a7405795b60144090894100262b2c4708689136e1f8c566405180262b2c0e38ada8027004c56d404f81f61932009cacd0136014453d8a990776004c04d8051079a29ec54c83bb01322b5c04e804f013601441e68a990776125454b80ac809f24fc49d89370136029c1dd8051079a026456b87e50bda021c53d8a99011a2b4c16b84a907d600340278ad3060a25cc553404f815a125c02b804f062201fa02bc3d5012e2a2c03a843b162d004e56380970016094404383cd01621d74282836307160e1c188815100da015c0458ab7002502b604c8ad7010e29ec4c98a6d00e22a2c32c808e813309440bf8157091e135c13e81ac811b))) (q (ReplayFast.packedGroup 5 0x2b4442a8015159a2b3c057809d005e1f9405688c2805f00a4563402b853e00f200bc0170053000c00480b115b2243a00bc003159a2b3c6bd8015002e353c0618d3b03fa33bc3b680b3163a24ac015812d1c3638144258ad315a2146c0148ac915961b5468180091d2e2b1c63c80330fca174c2338021131a183430786090db20bbc23d854100be057417d800f0a3a1f6c025829f007900ae5668015002e2b2c00f812d0037000c56c8ac902fe125401f81a9001202bc04e802b00062b3c057809d06922b645698ac70fca174c23386090a8201441a1801b099a00c2015c003069200fc1e88251016201241e086530a0a0fcc141808709be0da200bc003003e2b241288ad3159e2b3400a8ad9001202bc3f1801707a200fc05f801900562b1c2e9856b025a02743c383490002021c027402b815e000c00483d1025a21641a4809c8033002456c80250055005e56c8009002e00ac012401780062b4c5688acf002a024456c8009002e0f3419889bd158e2b343f18ad3003100ae00180b1121d00960018acf0bb22b343f18ad3158e16d421286090355007e5a08ad88033023451680630105005e0018acf159a1f8c5688015015e2a24344869f0132223400b847b0c1a18042d6401780061814307824e802b000c00c8ac915962b345678ad902fe2b5c01580ed01d6123c0ab80e301ae02bc09680150fca000c564817f15ae0314473874100060924564817f15ae123c0ab80e7068610544cb81bb022d00560018d7b003202f40fe8b1d12562b24565800b04a22b345678ad902fe2b5c4458e05003e386c4258ad115a6146c6a78cef0eda01741428675005603b4247815701c6035c69d86b1018e3bac76d80091d2e02bc00b8003159a2b3c56480191596002c1288ad902fe2b5c4458ad1003e2b4c28d848f02ae039c07180d703a2002428280c71dd634ec36a81fd1a063b6c6778e971af602bc1e280250686022c20a804d132e1b843ac8509036e06ec2a785930f961f3c00a811701360fbc079856700750096001801915962b2456c817f15ae00ac07680eb018a239c3a04017802e21846b385a50b56202c41d8093138a1b643ec8efd02ba029403d401f80062b5c566801915962b64564817f005603b407580c511ce02bc16b812d00ca0d0c3a04019959a2b6456780190fc60fac041801f032e203200fcad9002f000c56b8ac9091e0024057825102ae00ac06b80ed10c20d2409680610a8a2b1420a87570102005a00cc00315ae2b245668ad9091e2b3c3f180af15a6055c01b80190ad61a9451683130c8201d4446801f032e00bc0738ad106e2009200ccad715b200642058ac902ae) (q (ReplayFast.packedGroup 4 0x3e1a380cf01aa04b40d5860d0c1e1824007812103ca14f410d81db00fd003e001800915b204b401a8087079a2b240578a75004601bc038803106be2a84188828b011e01cc193855e800f04b404e400580062b3c56c802d158e174c3f28005000e18240d54007958e174c3f285b101ca2032002c0031af633bc3b6800b1a7602cc5678ad9005a31e407f8793072238740048019006a021c1e68e59158e174c3f28ac904a201540bf86d505ae3a5c0578e6d068e0fec03380b5019e233c0d5831f1db21b2407880e501c2183c3048d030042047c4c68135001e001c0518ad11c0a004c00880050875006e0018acf159a005400b8019079a2b640168ac70ba61f94057812d03560274306860f0c120d241f58541084a024c55380970006021c1e6803106be2a841458559011d006656c812d004d005e0968017003e005456680af013a055400e801b159600643c3401d806600bc70d8d4f19de1db402e8d7b1c0a0e545698ad10a3617e400b8855002a2b3456780af013a05540618d3b0166174c23388c30bce2c74495884b00d600940018acf0ba6119c30487e51cda030c69d8ad31592002474b8d7b015e00a463c84250b6a00e405b80211cb201dc19587db003a00aa012cacb0d120094001800901622b644874033958e00a2017c01715a6) (ReplayFast.packedGroup 3 0x968003159e2b3400a8ad90012005c16b800706920014565885d158e174c284800d0fc62b2405784670a2e15dc12c860907d60d1c06a80010242079437a853c8003000c567800915b22b2428280870fc607841e680af14ea1e1c03880010622284405081ae800f2b3400a80af025a0272002cacd002a02bc003800300362b3c0048acd002a2b640058ac9002e00642828087079a35ec677876d1a7602cc0168c7901fe2c744958d4f0d622b1c2e987e5095205fc16b80af06921424002800f159a005400b8d4f001634ec6778acf15b200b463c80ff0d6235ec3b680b3163a24ac00d8349000a2b1c02b806d00d1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000000000041000200000000804000008a000000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000000000041000200000000804000008a000000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000000000041000200000000804000008a000000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 85, 87, 91, 114, 123, 157, 172, 178, 231, 234] 0x4800000000000041000200000000804000008a000000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
