import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842c851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c428831) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe35bf37c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a2444688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf05d9256)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f89d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x122814)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61cc31833) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac738e3)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b452825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf85e925a)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235469895)) (.fork (leaf 0xe61ac31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe65c5388)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbcd722e2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023fc778df)) (.fork (leaf 0x1722644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf616c1d81b)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11a804)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xecdd2254)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3946686d)) (.fork (leaf 0x10d18f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf025c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x128820)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x104139) (leaf 0xf61cc1d833)) (.fork (leaf 0x15629c51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb9d6c236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf25dd256)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd1d9c244)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeadce252)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4e01c)) (.fork (leaf 0x17a2744681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c871) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xcdd94242)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1622b45588d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe75c738c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xe21b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb224a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023f460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee5d53a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108a0f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe25bd24e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a473867)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc658523e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x102131) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe45c124e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15629451883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd85a9248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb8d6a236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0x131832))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe9dcc252)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x10f1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1da3ac668ad)) (.fork (leaf 0x11518d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7)) (.fork (leaf 0x17a2744a88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf95eb25a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x121892)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622b4558a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe6dc638a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b124a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434859) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722844c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1b435863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd4da2246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4d62234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xeddd4254)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11218f) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f80e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6604c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfc5f13e0)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b2354698c5)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe5dc4250)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe15c27847)) (.fork (leaf 0x1c62cc51883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12589a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b22644b889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a824)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5602c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xced96242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac728e3)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdd5b324a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c470881)) (.fork (leaf 0x1422744a88d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63897)) (.fork (leaf 0x1d61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12b826)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c436851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023c4778d1)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe2dbe37a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3a473867)) (.fork (leaf 0x104a07) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758723e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f88f) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12f8ae)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x1021842c821) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021f43d83d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe3dc037e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1622b41882d)) (.fork (leaf 0x14e29451883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8569236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf0dda256)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc738e3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e440879)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf8dea25a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x121812)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xe6dc6250)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43a859) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3646b857)) (.fork (leaf 0x107169) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd45a1246)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4561234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xed5d3254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3945686d)) (.fork (leaf 0x11018f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5d03a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfbdf03de)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762b45582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1288a0)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x20230440841)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba56d236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12c828)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd259d338)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb255d2b8)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeb5cf252)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1a433863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xda1341680d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728e3)) (.fork (leaf 0x1da2c4568ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc8250)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb2362)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12d8aa)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x114a27)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe2dbe24e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x102a03) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc6d8623e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f897) (leaf 0x14b866))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x760d419823) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1d439863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe45c1380)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xea1cc1a833)) (.fork (leaf 0x16629451883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd8daa248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639471863)) (.fork (leaf 0xee1cc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb956b236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x10ea1b)) (.fork (leaf 0x13225c4a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf1ddc256)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd159b244)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1141df)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb155b2b4)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xea5cd252)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1161a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b736c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x87)) (.fork (leaf 0x17a2744a81d) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12e82c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35469895)) (.fork (leaf 0x103163) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x720d419825) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xcd593242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c7250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d80a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22844c889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xee5d5254)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x10716f) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11318f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfcdf225c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3783f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe65c5250)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xa213c2684b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbc5712e0)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433829) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123816)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x115195) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12a8a4)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da394668ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xcf597242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf7de825a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b8a6)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c434831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x10817b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f88f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfe5f525e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27c226ac46b069512c62588e6e89a712c473644d19242247c50144b7896e291c256426993e609a45228264806300c44fa44cf8e1e1c22266c65b03a1132e4f7846b087912c673482351cd512ae30989ea89371ba437381c8893317b44f4449393d21d442f644918d12253a0f1c1e313dd123e4f987670917082c133448184d227ca132c26513e511fe40481c888fb1b8c4fb447b846a136a137c9f3053209ba23cc26f13e511de25889f688eb0bac17281c2883f0bd420f4461933a261222fc9e904f601fc07d445393e609ec105826a889f080c32a86850c9d11261378a4904d110f60ee89ee88771d643b08a02886f235446b81c8886b17c44f44431908e10c21bec87b10e6280a1bdc37b06fa070a219c1a9105210c642481d0884b17d44f4441f85de070a20cc1210246072a20bc799124623a220ac4ad08070de41bb81c2835320940d4882887f30fb41fc84018fd221aa1ffc35506b6072a1fece8b1d350b7616e8cc687f70b7466243f585ba330a1f4c2dd19810f8616e8cbe849b09345eb43df849a2f521ecc24d17a50f5e1268bd087a309345e742b385662f221dcc2b3178d0ede1598bc4876b0acc5e1439585662f0215cc2b917550e3e15c8ba8871b0ae45d3438985722e921c2c2b917450dd60058b9a856f0adc5a44373856e2d1a1b5c2b716890d9e15b8b42854f0a9c59442af855e2c621a1c2af162d0ac61588b0a85470ac4584426195f609841518aec866f0984574432593ce15ba191c9e70ad50c864f1855c863b278c2ad431987e2044a18bc9e9008a03da184c37303850c1e1678346860318b43178a0285c307542cf87f70b25045e08b89ea85bf33741688cde85bb32ec0008cbc85b707644f742d980ba27ba16bc8d911b6072216ac9ed0d7a29a435d42d3964216ac59142c78b8a27c215ccb9f04062e82159cbbd177e0ab633889f085532eb451c8bae854b2f645ed829f833227ba126cbcb042e2f32124cb8b17122d7c5198b6080172d3400582b5056e2e141248b3916922d6400582b7054e2e141248b8716da2dbc5af8b6116aa2d1c15c8b3684932ddc5ba8b2f14522cc2005c2c705a60adc5a582b5167a0acc59682af163e0ab4126829f054a0aa4124800b1d323a5c557400b80162af2124c24915950aa61548ad4854b0a94571429f853e2bca126c24d16050ab61568b1085a72d345ae42c7856e0ad41538b7116e62d7c5b08b4d16b22d2459d82b996522c845128b2284c3098456b81d315b109861308ada856f2cfc1028b40856b0a9c1598b2a854f0ad415b82a70546098457e8aff15ee2bac5768ae715b6059456c42b785622c3215ac2af16350ace15982b1055a2c3a159c2af16390ac65828003160d0abe58981d516290ab612682a71601093614f824d15e10a7e152829f15c10a9615482a515a50aa615482ad1d2e3a5455642ad80162aea154c24915910a9e12682a315dd093614f824d15bd0a7e152829f15a10a9615282a71d2a3a4c55542a780162ae2152c249158d0a8e126826115b9093614f824d159d0a7e14f82a31d263a4455442a380162ada14fc249158909861268acd04c20a7c7478e8d15490a7e0058ab284c30924560424d849a09847488e8f154d09860058ab4849b2b0c124c9e5157d002e4f08ab080130024533800a848f0024532800a846b0024531800a84530024530800a8437002452d800a800f0024525800a800b00145098006842f00145088006840b0014507800680070014506800680030004505800284070004504800283ab0004503800283a70004502800283a3279c4f189fe839727944f089fc8393278c4f389fa838727844f289f88367272c00541af915a002a0d6c8ab001506ae3da800683531ecc00341a78f5a001a0d2c67f000d067633e8006831f175c00341878baa001a0bcc5cb000d05de2e4800682eb161c00341738b06001a0b8c581000d05be2be800682db15ec003416b8af2001a0b4c5390005059e29a800282cb14cc0014163800e14c4002415b800e14bc0024159800e14b4002414d800e14ac002414b800e14a40024149800e149c00241478006149400041458006148c00041438006148400041398006147c00041358006147400041338006146c000412f8a1e0022095c50d001104462858008821b1424004410b89b20022084c4d7001103be26a800881cf134c00440e588f6002206fc403001103761fe800881b70b8400240d985ba001206bc2db0009035616c800481a70b5c00240af85aa0012056c2d3000902ae15b800081530ad400040a785620002052c2af0001028e156800081430a9c004409f82f2001204ec1770009026e0ba8004813305c4002408d82de0012045c14d000102260a58000810f05240004083828e000203bc143000101d6057800480e702ac002407181520012036c0a7000901ae052800480d3028c002406781420012032c09f0009018e04e800480c301dc000404f80ea0002025c071000101260368004808701ac002403380d20012017c067000900b603280048053018c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xedc1eb82df19cd0f5e2a98cf4876f33ec68143b5876a0edc16f8ce4876f154c67943b599f634021c4c389076a0b7c67143b58aa633c21c4ccfb19fd0b7616e83890ade32aa1c4c55719710d9e1fd83670ade32a21b3c557196d0d0e1fa83430ade329a1a1c55719690cde1f483370ade329219bc55719650b4e16983d905622ed41db42d3854a2f82151c2a307ae0ed41c48bb285470a945ef427f86ce09fc169834305460cdc2ac45558aaa01144f441a39b5a21fc6d541a1834227d40d1809f0a3110564fb84c7082915b66c08d830a6e15b229ec9f3031a14fa03cc1d500fe01e229dc0010a7914ae0e9853a89c7080c27145178a5627da28ac91f1242145c28a414f840606440b0814e8b2707542c944258746289c1ce426b93d217bc5378424837727cc27c8a3f04d506e64f681b9146e06ea058c205016112d625a89f6895b12b44fb45ed8e0e27c22f2c70513e1177e38089f08bbb001c3bf45db8d7e27b22ecc0010f11175e11a89c48a0f00143dd4247848e141a07dc0fb13d117562f689e88ba71cf44f945d18e7227ca2e7c2050bb50aee00082ba8b9b080c0a74405843610122e5c2170d0117260ea807881eb03d44f440ff81fe27a207bc0f713d103e607c89e881fb03f44f44329865227d22e3c1d30055077e0ef89ee864f0c9c4fa42e3800a0b8a0bdc21702f5120e114848283b7076c4f741bf837e27b22e2c1b913d901be001806e836b06d44f641bd837a27b22dfc2030c9d0aae00382aa86630cc44fa432f865e27d2195c32b13e916ee35e89ec8b731adc4f645b5848e273a2d9c98713ed16be4c589f6801300244ea45ad930627da2d0c98d13ed166e4c489f68b3326144fb4115822a27aa089c11313d512be25789f684db09b44f94449889227ca2cbc61713d516560ea85928b23186c4f5458f8c2627aa2c6c61913d5144630a89ea885b1cec4f9442b8e6e27ca1c6c0090a210dae215842d1401011602289f485630e341b58b93172a2e2c5c482490b1a0dac5c9824917122e2c5ca862516ee2dec5b28b4d056116364f4812916ea2dec5b28b4d05610dae1b5858d0b1e0dac5a682b116ce2d3c1b3827f05a60d0c1518559066e2b9450c8ae68b1f0dac5b08b65169a0ac22c6cb5f16ca2d34158458b991e14a464641b7836e27b217fc2f905fe070a1b7c9f713661b8c1b745898196031c0e144ed801213b42884119823227aa2c3c34706960b0c02181ca8ab3156457c454b8a96397a2c2c54b1cb90dae1b58b8085a70b4c592427f84fe2cca2c1ce3912f238ea2c0cd3106ba34ca2bfcc610e2a318a2becd811096360a2bdcc610e36318a1fbc29d07ee184408a4579913a27aa2bac9f506520354195456f99420a7464f456d909e280a196c32d13e915ae4f480f7145603d22b2c9f50662285c1964561819a13d413841e183c227ba2afc9e901fe285c07d455d88d6060c225455b8d0a1a340e442a1938e158214ec29d0ab60a844f7455b8eea27aa14ec9f3053a27c43bc89ea8a7f27cc14084f884cf27cc1408267096f085410981c286eb170c309436d896e27da15cc18d09f10ad6347869103910ace0e9853e82af055c33089ec85531fdc3f981c8823b27ac08b8a2702390a9e698836d1a6509364348a9310c9002e154855b049a0acc1578bbb0572002c5a682a716aa0dd41248b6880170dd412482b516da2e0c0058b9c8ab70a945f242a997f22fdc2ad8be705522fa22adc2af176e0ee41ef838f854a2f8a157c38f0ab60dac5c182af056a2dba2adcb9906d62dfc5ba8b77172e2e2c51a8b8886d70abc5b58b4d056309845a842af84c20a9c5ab426186d6156c2ae82af05621564130455d85a62c9a2adc27f166915664f78af700be2bd22abccad000e32ba2a9cceb000a33b22a8cdbb07e636f22a7c9f50a9e38bc4b98e308a9f27b4717845d1c61152e72d84bf1cb10dce73d82471cf90ade74180091d090ad61538b5b056e09fc15a8b38854f0dcc2a582d3054d152e13f8b3685a72c8416989e9010a2c8a152cbd9054a27cc3498bda8a93020443e89e88a8b057c0f281e080a327bc0f4805108790916630824518c509fe5978097166107765c48b8b0c8218ec0e841d9991a09fc647409993de076404c81dc8a7b0b2417c82ba8a77151c29f453991d62a2c47645379b0221546c1436f93ee260c54a898a86130dbc18444b3896627da069c39901a60e7a29ac9ed031a11540dc4533918623140e445318d7227b214fc29f0d1627ca25fc99b097e27da297c9eb0c2a05dc296c61f03a114ae4cb88bb131914a63aa828d13d9149e2268451140114962f989e88a4727b40c1852193da05540f281bc8a3f02ec05f81c28a3b104c20881c282170fcc1a84109800a042c08482e28a3720a4545882a82ef27ac30a81770c2514661ff832a8a2f18f431f8a028a2b2494490891f1246074431b86391405144e70789271c21143e429885703a1143646389488a1727cc14c850982fe1122282c6c70d96280a281c9ef09aa11ac265834703b202bc04c81ca88ff202c23f45019016219a27fc9f30ede1b8c39e44fd91a2233c0e444fb982a30aa08dc11b13d513e613389f289df1884361877e89d711bc1a644e38cae193a247ce4304523912163c751091d025e04b82c713d5136e6aa8d6889b3372410d8dca89a7399426944d78e12) (ReplayFast.packedGroup 6 0x280a3b1cd511ace35e43b145b3917616ca1b1c36303951e2e3c585d883ef303c0fb8c1087230e446b647ad98c21c7c63142a3983609865fe86008493098412482a28f572ff416989ef183a307c3d28c0517ce0ac23d4cd3b0f4f344469246c5981e1b1460847a5981e07b4608479b9b020ecc6c147979bde380a3cacc37187d1e4616784c70745120614c84808e4731843918c628a1f36042878d8285ef0bf417b81c28f1f081c10481c28f1327cc140817f09011d8e33983b50cea368c33b83e90ec51e0e38687828bdb27c438785ec8f0f2e2c5c48137826e04f40e5478593d60a6408947838e26280a3c0cd650eff35e46c7407b80f617223beccc90f3a332a3bdc1d503851de602d86ea82e716e40b985ba8eeb156c4a547638cf6378c39f875b9be61d667038e188e7f1a2c31c84b10c7e0e3c26983de8a1727cc140850a8e7b1c440e8473b8536280239ccc3f18a91cae4f485a90ebe175213bc9f304ee0a54224472993d218742d184348e4f11544f6865f12e623b22f2c5e513e1030605e80c103851c6e02083288bdb19b42f6471993da15d435d85c48e2b1e64472413f828204fc500470b885629ec2e9470993d2145437d854d04d51ac650184d112d223aa353c3eb01720f32343c6b10d4e14e2341c6870d060722383c15302c2173235bc5890d6d05e60bc81870b2d138e34184e28e0b27a42d2861d08691c0e4f4887d0b4a18743a88434899f27c433684ce835723b40d588e68e0322f445f81c88dff1d2437ec6890e8117962db871109af135c53c85e48df7248c49281d08b5716ac4f446f793da07a437ac03f03711bc6344895f12a51bbe17880c10d3d1bae01a80c10302171a041c087010612b236ec76f13e11b6e4f4828900fe03da365c76b0e86174a361c17f030a10aa149c2810526174a35fc40f081a070a35ec1b5147606da35dc1e503d2072a35cc0cd0d6f0fac1e646a393da0a240a981b68d4327dc4cb88c10b311a7e01b819b0b8d1a6e46488cb03910ed66c88d751ab235821a1c6130c9e31b430c82dd19020d0c2a9865318b20ed4689861b0cca31bc2ab8d3d0c5a136c6428d511ac60d9c1db8d151a5234fc6a98d650cd635ec33a8d8f0cee368c33d83e90d16378c2588df30772381c15b8e1909a618e431f46999bd638121eccddd1b620f62349cd871b350e261c48d768c8b35746bb462f9aba35c2316cd371a990b7e16f8d208c37343469045579a1a349a1dac5570769154e2ab85528c33319c63e461798ce320a30ac57318a1184e61d8c508c2330ec62b43d187a230aa152c2a5180d18365f68c068c170a94600460197da30022fec5f91c2618bc6fe45f98aa218bc70045518aa217e43168dde8aa315446f645f98bf20f6430d8db28bf317d430c8d9c8beb0f8430b8d8887c30e2430a8d7287130e243098d5e87130cdc3088d4e866f0cdc3068d38866f0b7c3058d2285bf0b7c19b838907c2334216fc2df1a1d0cde2f983370c0232522f9c5f10bfa31fa2f8c5770bf231a22bbc5730bea314a2b9c5730be630f22b9c3d10be230b21e8c39507a2305a1cac2a5072a300a152c385054a2fba015c00f001a074c02c8475005513be3ae800709dd153e1f988a48a9725ec2bb43fd939215ca130c2610c890a8e1308b7b0546153c5c8438584c20e141fe8b7c891f123c2a5463d8c7a152a320c48f0c811a2e31e86408d03383470f467f9c16387a33ece0d1c3919ee7058e1c8cf337946fc46779bca37da33acda707e919ce6bf8d948ce335f46ca466b9afe364a334cd7d1b25199e6aa8d6a8ccb34b46a146639a5e350a330cd2d1a8919566978d448ca70f5c68c42dd99120b72328cc8b05b9193e62e8c728c9b317c63a464b9866311a324cc351891002e0058c228c8f002c610464596f60e12130c64504c22d4a322cb4f16cd0ade73982b687bf39c415b43b99ce639da1c7ce711ced0abe1578c0a85a70abc604400b855e002c60642b185a62fc2157c645071e0f7c1dc82b1055e2ee2322c2d317e9190e1698bf2856f39d415b44b19cce12c22a5ce570a95190672a854a8b0b394c2c2463f9ca21612247ce2d091d18f6715848e8ab338a42ac46399c4e15621fdce2507f518de71183fa8c5f37a42a8c62d1bb50fd66dc83f487d336dc1f444d99b6a13642a88dc289b313646e8462d8c3618b46d785511b7d18b626c8dcc8c37366430ccd850c2f35bc30acd5b0c27352c308cd350c1b347c305c2df1a150f5e66c83d6876f335c1db43b599aa0ed2303ccd30769154e667838885bf0f843038553199a0b7c67045538aa633ba303ccfb19f90b7664e82dc86cf326c1b3434399320d0a2b7cc970685155e649833687c318041f08557192215bc65145578aae32c2300cc7b0bfb31942fccc4f0beb30e42f9cc290be3304c1e8cbff072b0a945f54385971e0a8a152c54f054a0f441ca8bb1171a0e12152c2a517b9153e5bc83fd969e2d8a13fcae704fd0dce572827e856f0ff415b83731d010ade15b8e8887fb0ff42a783731cfd153e15b8e86891f123c720854f1c6d123e2478e4a8ab3156471f854f1c6915662478e4887f70fec71e854f1c650fee2478e4687eb0fd42a88dc687eb13646ea43e987d215446e243e989b2374a1ecc3d90aa237021ecc4d91b9d0f5e1eb83d905be33a21ecc55319ed0f5e67d8d04876f))) (q (ReplayFast.packedGroup 6 0x25943aa8933045e08e412084e509ba111c220896a92df22e44a5496b87e6201c1a5805d13dd25a66c589679096367c26c496593e610b42e88a8513e125863a8878c926727cc040893313d1257652c8959126a055c4f889eb13e61fe43b7842d0e8a1d4c432889f112e13444af88b90a71256634489f292af0ba44fa41f9981e07e4608412d825a18944f5407380e201d4117406b80d601cc11749338ea224ca4a3c9e9086a29a429248258ede1d022c5c6e10dbe07220cec19d03a107662c581d913e51f5e010801f17162e243c3812d13d220cc4f546819bce37bc70486810d1612c43eb84d30c7e209431c4935894a2964246806d126a27cc13d89e912871fe443e8866926b1294246806d126a094c4f689f100da1a24294434398aa20841a14941934616d2294c9f30a521e362168a850ba11c06380878d0bb124f6299893b8f261762349c69307b124e64f583f100ba046a49aca590ff224d42a48866926b12942468a5904560a244f4887d10cd24ce4f9842d0ba22a144f8493180ba27ba497c9f7095e295c25a48b593de065c45a48d18d1e23444a4492b90fa21c2494c9ed037e286c0de491d8b6e27c242ec85d169a09245bb8b75106602dc5af838490bb27a45b08b4d10b9243e32f895f11cd242e6c0879b120f03640e5406d845601b4118490593e2312c2bf88ff98aa31aa47ec9e916c221723adc63910921d6a47bcc3f0c220d0a2a2c54513dd0f9640383e491e727a4020828901e9200e4f980c310691ffe3ff880303911c9640185c10b2915ee6308c630af61c9450148db833e003417a803711b5238e6388c4b18a923861368a2d04c9237e1a68a4d069523764d8851691b7070c28f85c691b31eb439181d091af1fd446ac87d10cd232e63c826318ed08064f682810b8907fe0ff82011401231e1ed8a00918b363c70c8da31c0e0fa445bc8491be506264f68189114122d623582da87cb1134293812707b60f9420248b38b4a0742458c11314560452457c15711c922b62ce879303910e761cf8a4d0739226609c8133113227ca455c05d09a922a643f8866910327bc440804993de0154235834b0092132a452c9971176224a2d5c74b0b521752042c0850b5522864f68455111122663a486830ba12256085886a912723a453a88ee911f1b8c4d9898e911b215c37d888b80060eb40e54889808206da28cc9f505d21462443c7a30bb1220e4f781df143a0782440c05d0a050da61b48a0090f327cc14e88370e151d3e3a4874f0b8921de0a8887582ba1732032c11700ca044a437c9b30b5903e607b806b01f114b630e852c90db06dc04d85c48b1b27ac2888a710b190276115809d045d049e09281271401036e06d81ca90c727b432f89730b7121864f6865f12be16e242ec249070a1f145ba485b93de057c0f281de904f085c0e847b98f72209a3b1c58303461f646a08d531a761d8a158c37317fa27bc4f68be90f4a0ac46028c188f570dcc3d5473f8b061cfa31ec5830c7917e60d187d904fe1df41b985f88ceb068c33a43d98fb2068c1ec46378b0618da2a8c3730fb2068c13f877d0aa2381226cc1a309b1190e1b986428aa71df42a946078efa181a2f8c37304fe17c464143b78efa0eda329c77d0ca50b4e1b982d290b30dcc15842a584fe0dcc15242af86e60aba16fc27f06e61df416f461586e609fc30a457786e609fc2bb43e184fe1df41b983e0866f09fc1b9877d066e3532305c27f06e6182a2f9c37304fe17ca42ac27f06e617c463e43d186e609fc1e8439586e609fc1ca438586e609fc1c2424986e609fc12443438fb21df42c181a3068515ce1b9827f0ae6315a325c00b0c951926005864887130dcc3be827f07111a2e2c1868a891f160c24746418b0619022acc5830ab118e62c186388cf31f6433c46778fb219da1f4c1a307d10fd60d18da907e9212e3ec8de090931f646f142cd859a0e62421c191032a070a420c9f304da28c423c483d92aa256c501483b859e0e623fdc807080a28022edc7fb0ffa07222d9c9b3132e16ca298c9ed0bb629d4298483998c2090c63143a7874e0ebc50042ed85da0bcc0e148378dc627c241ac9f304f606ea419cb8b0c4a2e2227fc9f30dc627cc27f876f14f61cda416c8bb0df623b234dc69b039220ae3c988f0904b144c70c48238f320742410c27f06e62ff41e8481f90fa219a408c32b100f0d5c1ac8a00858b0ffc16283508a87159c2a182b2900b347469f8d410fe316046928d071a211b1e60787a50d8e27b23f3cd3b1a7a1604683861a8fcb12c431f84d30fad1f8e15a89488fc3030c13d84f503751f7e1f983468fbb0b4408547d5932e191e3c988e680170dcc32387dd17f61f6c3ea800a8fbb0b4c00547db8f4a2f9a3eccdd711a637621b9cbad02ae2eba13fc7d904fe15541b947d993da27d41b9804704fd1f5e73c82b68fab0ac415747d38b7a16523e8c46508951f3e0c580348f9b3474692450b93e602dc28544eb859e13aa3e5c0970b860e723e4c9b3119a263a3e3c3f3113a0e8a3e2cb8b02522e223e1c2cf07ce0e8a227c1c909fa19bc22747c180b200d23dfc8c1131d00d601a85c68f7b165c0b6858e8f771e742d488248f7329bc41647b793d618742db85968f6b119c22545938b7a164a3d9c9f3032e09a614c82688f6300e42e3407b812201ea3d7c6290c4e) (q (ReplayFast.packedGroup 6 0x1b3437f440b87de0e32204c40b0812147a515c9970fea27c43e4c6e30f9128a64fb87f50b3520de263883713ed289e4f88e61137a398a324c6e518621922121cc5b11c508fe121823f0395289627a85d0944706144f748298fd221f441446e5984a309c106c20d13e61b944f84a059c2a35d47018d8b1409287e22e8a18943b22dc7034a19924623ba2aac6190aa5011e2aa804713d9285e4918892838305540e0463597162e2431a8633140528565a689eb16ee1f141ca4a1387e20174508c46b05d20d1a47ecb4d13d62dd44198394870b2d341c288fc941f0aa44334a0d89b234a236bc6d50dae072211cc3ff0472201a1c2c385049220cc5bb4a0b8bb20722456c4f313e51ee63dc88ad0a35229635f814e8573245c5468918808727cc13c89f304160ae2019c03300860cb21e7c3cf1149209e1d68853104d28262b78c6b1901027e04f81ca940f27cc10584f512b928164b38dee905f21f42d4882e8adf272c2b745539396154a1b3c9cb06cd19464e5865085bb272c16e42df93960b7a19bc9cb066d27fe32e852c904f209c0e547058e0a27d24fec2c10575032e06580570b8d241e1f987c700d2241a0d2c1ab034a07424fdc04f00c20e624fcc89d049901a61d1806907312016695880488c327dc3fa84608f0b27ac02e878493cf1d2c3a049e584220de404a807893c715f46b6479598de238c2bf879493c319bc4f849df93d6017408e46c9897e266411545bb90fe0f543fa886688af303c3648c10833b05cc0ce85ba848f12f4123436388ae27d2153cd311a660a9c1b149dd8e8a1d4c50149db90fe0ca24ecc00503a1275e0408100930719e430048b3916610ca423c8471305275613c806c93a70d4450f834c93a311bc02e8346918f0f7446345bf8cde16fa4e7c55b056a27b44f989ef04f206ea369c6d30f911c1622e895f13d914964f4852514d21c124e6c9f7118225e24e5cc8f051a3232157c2af17fa3012472cd490ff2351a38ac8e51536239a388c9a90e221c3c37d871503a1036616183a301b20d3a315c62b0c6207424e4c9e904f603e24e3c5c30f7927164f6874910c1270e02e83ed068d27060f581e7140126fe2ce8594816308bc05849ad92a229f44a449ab9af2381c6c78725116d269e5f4860d13da306460d87a517f6180246ac2a911a926863fc88d4933726e4004499593661b4c4cc87be932726f426389108dfb1dbc37e498b92ce26266c58d8d0afa35b4317498793e609ec28f84f88c4327ac3b686210b21261616c82da93071e643dc496f827225ba4c0c52d0b1915a62b4834692ff150c37d497d8ad20d2a452c3d3140120b64f9827b018613e22edc5db126914964f485a50c3a1492411c9970df620b4452865b104525ee70a855892f31fd44ac497393e603343d9497190022274432496f8ab614aa4b5c295100d2596630823f18c525764f984f9145e09b24acc9970b4124f63b7842a8eeb257c3ba464d8c9a312c62c484b89e61474256484984f6204610582708ecf004400b830905920f9c1cc45a193ee166454385a08cf32dd45a682488cef27d429388108ceb19d433c43f587ea19e2303c3f50ced15be2b7860685a70b4c60e42af855e307a33cc8490cf112964248df487af12946c38da0876f0edc3be83d71a351a6e1db8d1689b30edc68a44a589b2212a1f4cda507d111ce06784a4852311cc4f7428d851a27b4148876713d1140e4cb869a8093012428144978296125a380c79f0e0124d60a2893c926727dc106886e91c30f9c1f988f6888f0514223486388aa218a43cc29910f11f0605a87c08b6716cc4fb476b8ed6188428846cb8d9627ca383c17d0e0d1a7e17a869e83b3051c0ec403580ae00d23e7c8e113e513b605f87ce88d311a414d84ec8e171c2c4f946c78d8e3042306c6430c1923de43e886a849f1b4412748cb936216822cdc99d0b351eae15981c88f4727dc28e84ae8eab27dc27984ae8e4b368c1f4465980b6171a2a4c45b048d129e13e82731401129606881c2892f1bec32e88e8891b19642df444f92461e8448a444782721fac3d1893c8803201c198434393ee13d4259433b934e16d2151c1d9039103f607e8a2d01e9093e2cf872484970fb41e641d9828604d4367844e836321f4200411b818a03240e1411993d6046450e811a822b19d433b40fb94b21fe407d8866806b02d40c08034821f0e541e884fb0f4a2fea07dc4a5091a24d407d89ed146e01ac43f854910fa23cc4fa40fb888e13cc7108de7169a24d452c87f91a92125c73084a5184a365c2538e4f091a3474432886707e621fc2a48115036229643fc88670a9221fc43283f31a3a111c2798e211bce2d343eb8935107207642528c25186e192c6a484971cc2365c2538e4f091a250c44e89e916c209ec1c283770f3601ac117807301f6190c3d58d590a3e0e6c62588cb021e30c40a98d09059e0cec5ba8c4317ce37ec69882a510420a8c2898c2f11ed06c64f5805d13dd045608a8943113a27a45b0827b00d608bc0398d5901f603d41cd8c4b119602dc0d88d09059e27d45ba8dfb0b02144c5f387d7070a1e6c41c81d9186e192c42c87ab1862310c30682a3185e30fc1a14115822a093c1258064822b01ac117811504aa046a02fc05f13dd08be0318067045d111e52c824d12b2257c4b789f5094a12344ac895d13e6) (ReplayFast.packedGroup 6 0x25c4df82b514b2148406c400793e222e414880070e0a2542003c371066227bc544891908e2118c4f6828b153e27bc231847106622a246f389ed143622e44fa82e7144227a41b883e710fa0a44290894911a225444388691000e2fa442c82af0c9229245af8385134e28dc622864d0e6a31dc16e8d090ca627d42c089ed13de1e941988291117225245fe860109f631041218c8506ce13643318a9f0a42286c37b8a891c9e144c1738a2108e2118c1b883e713d237ec6b68e21098626f46258c55079e079c0de85c502a610041aa83131216347401983cd1a5234fc51a86670cd22a543098615186e2ddc5ba874b0d9a18fa003c4b3097e12ec3dc83cf035e001c0de81530ef609d420040d981b2072a145c283051622ba48cc4c3097612ca457c9f505ce22ba3e4c06907fd1dee45c8a7913722462200c69108021dec49a44018d2210041a7477b85a20d3a1e7c9f505ce0f3a31fc76f0f91100616882c90ef618fa123c28b048d0f3e1e782470801286e4fa82e70b8e00e4420c3bd06511cd64f7833113d22a7c4f689cb13d622e41058279144211c4231837107ce21f414889f505ce27c44a4895110e21cd434887050b26148437b82b5000224d4168834f120e130c4208271077a11cc1238153037a201a420c257052a0f3c1e647a98ade13e63d48a4a86632a7c4f689f304f2082c42084f9025e0f241de89ef009a073c4f6827906e20f9c4fa892902aa054c23982c905760cbc1ff8069090e130c2a48806865f0cc450d832e9233256c41e84d1135e2462552c4c300d117ce2f98552953f0a444f68a2315212a566b68c6d190215bc3d48a4b1ace2a546bc8d8f1537181c1f487598cf622dc2c1c7590b052a566b68d8b1aea35646b04a91917225224e5c2790416272a134c9f3019a09a2503c9f304f2281a547cd631aea35644c44287850e1712246c66f09190466049811880af015c05a869e951322e45444a8d87fa158a2fac5f503851b4e4ce86d2805700dc0154a89932e223a543c37107aa030c1e64a7f851e0f74123462d841a082c215433786fa21c216fc2df066e18b453ec5811a0d29ee25d84b494eb186c31648b186e20f5435c482d93e6082c41643e1916227aa13fc27f07c235b42be86929267082c49989f094e71534538c61f04d51e2e3cf878a94df06a40e84a6d86e20f5435346fd8dc61bf2535c20b0ba129a613983ce94cf0a54139826c94cb14b413545c18dc21702531c9f30d121742530c46b13dd26861b889a094b722e43784a5984f214a2529c79311dd29360b88434944f083437184f904f227ca3d4cd1d13ea34242c087a8943321f42ea45c18b8226fa4e5c2990ac125ee18981b8845b02142d4822c91471e6c0e583ad9b020eb46c147e79a3a344c69287e68013228c00449119c32380c4bd871a911736046c1879b1116143a2c9c59d0b2523960a981c2908f1e6450c4821908e22ca11fcc61047e318a3ecc89d10e11df60a985cc8ec708141ff473f840a074213ac3ff067201a2026c27513e500c6018804c8dcb36041d48d828c7f24440e4427584ea0a5413645c793ea00e42e3833f065900ce5c487d70066072a2fac4030a750f6631f84d286e71fa444e88f6821f1b945a6810e84ff23945a686e513960f643be827f06e617d46cd4681944e1a022fec8e5144e1d8a2fcc6e5169a20822c1ca270e7d0fee3728b4d11ca272c2fc41a391ca1b945a689cb0b060dcc3ec81a30efa09fc2fe83fa8aa323943728b4d13961542316c8e50c5917c65a686e50be1199e472866689b7239426d42a5969a0a9216fcb4d0dca0b7a30acb4d0dca18522bbcb4d0dca15da1f0c8e50dca2d344e583e08c172d3430545f3969a1b942f94855969a1b9442a43d1969a1b941e84395969a0e52124cb4d049113ee37284fa8ae71b945a685728c971b94325400b8dca002c6198c48871323943728b4d13960e22258ca270961134e51384d2949723946a84a498dca30c251bc6e5185d28d64728d52837b0a0c0f381bc922313f43378910809b01342e34a2b8a5a17da457c3cf08011cf6387873c911321f443347e5807200aa3e4c0cd0ba5032e01c80ca866f1b944728b4d1a3a0cda38dca270c821f92350c007140116ee0ab88e9153a22ba232cc6d186e184a071c0e3059e030c05f80bb04b6098c12f86a108ca16ec4cb87f50f9227c22ddc9f7098e09344fa89570fa2042c18a85ba8d43096c05f826301c61a8451584148ddb257c344894a8d931c142e246a18d421b24344815313d91b2645c894b12be054c4f646a1829e27ba2ddca35095a21fc3fc8866881322244fa40e3817e02ec12d825104be234c35f840913ee038c05f80bb0d7e27dc2dd880b0dda1a822ddc0a70156000405f80bb0d7e27dc20488d3056a1dd44a589ed13ea1c142dd871a81c7147c10180870d9227dc128825f01c6265c51b880b10120ad43ba8a49129528de2cc873512961c144af81b68d931b244fa8889146e252a444c70512be22244f64a498e0a06da523c9f70fea1a82522c6e5169a182c27d87db07a128fe11d8a00947b184c30bc6170add28e6382894a946f1cd4348847f0b3128d635f84c713de12d420a8161114a055c25f84c713ea0b3c2378429124e22e447688e90e0a1e741948a4f064d28ce4fa81cb07fe0af41974a3192be253a516c76f0dff)))) (q (q (ReplayFast.packedGroup 6 0xad42e089f092f71b343a048d1862225ea416c8d113d917c663586168adf17c42b745ab8b5627a22d9c06507fd145e7278a9c857327bc55282b9105a27c44f980c313ee27b40bf8517144e16ca416c00713d227c44f789ed13e605fc552851704d227ac44e887d10e10ae655289ed13e627bc0bf84f5105a22e415c48418792210215cc9e9154a27cc27a89ed13de05fc003829113e2281c54f89eb053a22744f585c313761edc2cb87bd0df60ae448d866d0f4214b2552c9ef000e27b44f88aa5154e27a44e6850b12e227aa553c87d10cd2a964f689f713de2a94285800713d622744324aa593d221f44334a9f93e609e4105826c953b37ec6f385130eb1160e33d8582952b13ec308482f935220ba548c3a508092a2643e87d8950f0b940774a4b8f32141a3c0ca350f021c92350c6e50d4215b2158c2b1146d269e4d38a368f9734f452546cf89ea1b3a3e4cd110b3d0cce1ea833289570b3c3e443a3884a0e8c3e583f3095504c65c58131171104365c58b89021a1e1a19ac3f1066929360a188d48fcb03243f249db853209c249ec6cd127926e62bf8c4c92b326a43be48a9800a18aa3bec1bf02ae239a087cb5f13d22fa44f689eb16ea20cc08743c392a2219c38283c28e6f1dbc39b428783ce0a1a367c3e705ce2a1a192c05f06491236367848c8ef734244fa8d1d0b0229d237ac1670ba91bae52685d48da3130c23b467993de2ff43d285768c9319e41c2850b16bd171e5f489ed006b27bc5fe87a5006914fe4f9851f0a7d167e6928300875336046c183a907622802276c679070a1f045af44df990a0d9a25cc9ed03fe1bd445143d38d7e10521e3ce0f124e38421e1c87f01b10ece366874b0ba50d161d9877a848f137c1e98246859b131c0e1840305990ca660c8a3681b303641944341929a2a744a44007800e11bc4f7433f8f1e1df219ec9f71182256219cc4bb09710cd61bc89b8865b0f1c2a943278b3e1b42180cd3b14950b8e0208200800f001c4e689f0821b085c31540d9866a0c9a048c3010df500d630084fa8067083c10881c2800f27b414888b9000e288c4a44007806627b44fa88b9000e01044ed829113de11c42318035066a0bac4a887050d4606e453f8327080611d40f383db042227c45008a89123100d600389ef08e222e41488035065a1c144a8403593ea160468e8d09000e27b44ed89ef144213b463b8be910b20abc3248a49006a19e44d38a37188a193416e86530cca1bac6cb87a517fa180427d8c41048632141b384d91a5234fc51a8667067d00ce4f688b9052200cc5118948806704344f689f51172001c0208289052227bc231809106720d0419a834512a21c1429086a303721bdc193840308ea079c1ee83db140203641e1803307560b8a19cc007021a27bc048832d0e0a0a4445c8950865b27b44fa80410d4606e4194832d08060f741ed833906aa0cf41e1c6bb154a2702048c9f50b023474684800713b627b445c89ef012231dc5f48859055e192452482eb006a19e44d38a37188a193416e86530cca28843758d970f4a2ff430084fb1882090c642836709b234a469f8a350cce0cfe4f8836f07860cfa048c9ed13ea0104144820b09ea13841318a910e0a148435185c70806024419a88a9064d02464f685c7021a27d41968339067a02441ff4a91852225422e3c9f505d6171a4edc9f313da276c0bf89ee9437100c48c49db93e6001c4f689db04161f3c4fa804111720a444f781cf04021c144a849db93da001c4fa88b9008227cc27a8291143627b400389f313ea22e402084f505222544433870513b5286e19a895110ce1c1443f83268da31b443e941ff9b02360c45183b1075207fa4dcc09507311c3e37085928b9719b4492865d0e1e172a485c7050a7123460a9849c915f13ec6204499810a126219fce21067e2a24727482789f6184a3f3cd8b0c6f36046c1879b0ef50cfe6fd8de70a260cfa2c2c63709a71614269451793e613d44fb89b30a2d1ea66898d248ef7215c4134767812e164239acd750c7f34ec5258d608c331d9c23944a18fce292a24ec9ed04f205fc494449588b62802232c2c306aa0d3a003c9e9000e2222200c23f000a23621e7c15507fd0f1e62589f116be27a44f58b7504ea20cc42a86190afe30da1e1cc810f510efe620836e81cb22dc72780e4877715bc6208c8106df312c4828c5508c90cfe6b68d6704590cc66ba8968865f32042b742e383960ffc171428b89f6310462a407d80fa172206dc3a300d2036a13acb5f13d227ac5ba88330c2908b66bc8673076a0454392867b116e03967038e190c721c6a003c275000e0f0c1dd83bf078e0f2c4f689f5065e137c072829114462a42072c31313de0cfc07287b1051503964f6831301ca27d44f4810d10fa0a4419c833f0f6208b438288b912a108b64f6831313ea0d5c4f48329008e02441ff81550a4206f41468a010baa12ec11e822c865f27dc466836f13e10a2e107828a812327b40348495098603bc40381bd02a6070c03e80910b910c4e19789f48517084425080ef038509d600389f309ea09d2003c00704eb27344f840ef85920aea06cc3a701220e82019c4c301de0e8a003c9ef066227a454f8291000e00cc38288b912a100ce4f88211041e08344fa82e714420dc41f389ed0dee286c0e1800105920aec24e876700d2) (q (ReplayFast.packedGroup 6 0xaa42a18b050ede1a0c279842d113e225c3ce8952960b2c140cb820b15ca22e4225895f1572254c449830d0b6a189a582c76f0fee1fcc341879d12a610b2313c4d10df625f4313891d0b212c0e4d4865f12be239a048c91f124202424bfc97f04992c06262840a95ff017c02e858e92ff25fc0538a5f08262b5c3ce8897113e27c43b7868912a610b24bfc9570d1225fc1264afd861a237a36bc7490dae17424bfc9f10ede25fc1f9846b0696227c44b879d15fa27c43b7889f112e1e74279842d12a52bf64fa830d0896065c216895292ff1a244bf46dd841a1b74385497f93e225fc106820b0e6d25fe12689f115ea2bf449784bf00aa11ac57d889f112e1dbc3ce89f515fe065c45c895f0896224c473830d123e24840ab810b0fba2774051874115ae17340ae87e50396162c102897e95ff1dbc216895295fb227c44b89f10ede1e74279842d12a52bee05680d50215254e3a9874509a2257c45c8953112625d44cf89dc91ff30fc47f832e95f3100c07d819310ee072a57bc4550ab929fe2288a7e84c31834130896e855707bc15543758ede0dd256bc19715ad045e4f58099022d2b9627980b715c92bd64f887f514912bce05680d513a52bc604983fe95df015c0e14aed80aa0d6c46f4aeb93d21d4438188910df52ba60c981c28ddf016c3774ae787ce0f32572c19705322122211c4231bf52b8e3a585d094f331ac1b342278e0a22e44a8421d844e087423b46d189761b4248bc91b14f2245a554c4d915512b86546832492930ad412381c88e5b1cb44a44a6182961974257450d8fe61fdc15a850c825f298445c8007052204bc3f987f7056a252226bc4d713e128f651e8d1095bf27040dc4ad78a3e212250ac9e916c22852097c12f14c20d024e7c5131bce37ec2fe8a9d1ada238e392857d1b1d19d639286748f9b34fc33347899ab218ba13acb5f13d227ac5ba82751066198e2aa857f0471110612485c6825f04bc4fa422d8472185456f412f825e11047108c7913e627b44f787a517d22164157800b000e1fa43fa8d6d13ee393c5fe84f50c9230146cb85c7065231041df8c4518b6238c19783670c9a1a6c1db8de71a3a11bc2c08d291bf6198c69f85130cce08b46848ad6825f27d400387f70fe627cc3fa89f70416273c3fc891913de27b40bf8a9f052a04bc3c480b507920ef440383128f1327bc2378d97000e1fd43f489ef13da379c63c87a517d21e24306832913e2312c42c82af188a31643ca84df0b8e0efc197869b1c9e35b45308e21001619341db8dfb0a26160433187cd1a2234223e6c8051a56199c3e685fc95bf15fc2aa4add83ca24a23c4c9f304921e2414c8b7485c70b8c4f646f595261bd41544adb93da0a244504ad985e229b256bcd110b3f34742c0859e95ab01f40e14ad38f1e261a568c9f304f21e3c4ae48d991b2000c11f43b987720ada567c74b0e812b2e209841115952b362de858e9373185c4dc856e866701041994acb93e611cc0214ac99b160fa2556c0b715592b1e54783e88fcf35841da8d750c0e2a743f383e88f5b1eb40ee424b8172092a562c69b1a512b0e01d81b8958325e43bf4abf9b1a0fa255ec51d0be91f063e0876b03852aee44f899a9493265c5244a2f93e606340218a2f153d2ae625f8997125d001e5308006956f12dc1408270910f1e4c44344af8d9a1cf437943df897e265c257438f871e0f7a3c4c9f3070a21743c48b5e956b1dac02b851c9567082c13c89db8236276a3c0c4d90cd234a408a8d3f0f022a72482c905065d2ac65c5862b1711108e211841d0959297652e84ae955f0b9c1254aad850205fc4ed4aab84921802554cd2914e734fc4bc47c986e229ca2a4c7c91ac10f7625e83dd0a912a9e5bb837316c12a9602083d501ed2a6e5c5813f171129ee2608a7a8f0f35ec322878693cf1b344f34a73898e12b2003c00708de27ba526c17f153d272e0bf89ca931719144c54a499176223a51fc05300dd08b64de822c916735ec6c74239986e312c06c4237913a21aa0acc239046e201a0a4c159029222ca51bcc6118c6091451f4a359c1e249c70848a58236147c4f5837313d1084e10980131149176e09c81470bb51bf63a886fc91b704cc52647018272051438046518022003c46d43b78ca20eda16ec2dd076d194e328865293cb0b7432943b989620ee21c7c4b1071d199e51a8666937b28d46b34979946a3592169c2d314910abe1578a4886cf321c1b3496f983628da49ec9bd13e10f9622883e4920f22744834935927a27ca458c4f5116118b6344862c9097212c4fb43b3876627ca39bc73713e5246648c89f691530ecc4f9489194e627a20dec1bd13d92156099896e892f056424b47e5827224d2246c97913ed0c9e3fb8326848f22fc24640b588b6091a015c0b500551dae05989e48cdf1dac4f544e38dbe22fc33784e28647017c191418b83161f923c3cd8f1b162a6a2a9c5ff0b9d10665c58b8911521e1a15dc2bf0575045e20c811685e70a3414085d0800f22e400340cb85e6032a063c9ed02fa1a8a047c0c700fb023c03e44479122250215cc18102fa070a06cc8550aa5001e4f689f5000e010415c83d501b21c1414889508573001c4fa89ed00820ae21e1c44705690ae614883c2800f0a44003844705722522065c1810195281e3ab874709a10ae64f482b9000e) (ReplayFast.packedGroup 6 0x2a6c33284db0cd2045433d88b9145a15a442384cd186e30fc62a8c6b06ce13646948d3f12f235e46c78725116e381c70c871b0ab238547018def12ce362c6ba8d610b3e344430b86130bf22d843a885470b4a28aa060c4e3157211ac4af8689112e227c1f9876f014e0dc41ea86cf079a03bc1b4842d017a03043a987450336134445c89c90a721a1c3c98157039217342a182b302ba13343b1897c809309344fa8a6d009213c412640a1889a0d642b2404993ea0124208841304820932024c317049a1fd43fc836d09c60aa4262893d0cb6246405380ef157211ac4af86890ede27d436e83e70482150c0c988b9099a08142db817702f22bfc4be85df0092201c15680a0862f093432d8ab912be1a243b789f506e21b3c27f870b085a0db43a98745127a22e418b887114b615a44238793103221cc4bb89750b16134450185430bae1c840e8424187ce0dc412046dd89ba29fa35bc657117e239a2bcc3f307da0932125c3d506f6092a0acc35506b605621b4c76f0af10d964e081e0847b1c2c14e823c847731846318245047e08ec1b283688cb7082c36e45798dc21c2a2b4c65b124a14e22afc2950e75075e381855f099905660eb81588a5701742bc450785860d4218ac8bd110d0c4618883150ad5124e29c86570cb627a44fa87511122149426681d115161c044f8870f0d0607242a3852b092625f42b4881d06ba0b4428346b1901a203c44944cd8df623b442384cc814302840ef462d93d21d44532446193ee1b6423040a793e218b4053833c8c5b029c3fa89f68c531d443a041f383e6072a2cdc055069507c64fb86d90b3505ee0f8817a83df07c40f78a008bab259c39a8d8a8a6327dc3f688dc8a2b0a7411ec23d009113be16885d8861734fc4bc8d1d1bce167c6928d611af619cc08a89ce848303041ea83cc847b024c1f0419b83362ba20ebc241047a072a053c0a705d227d2053c0a709e6075c3a88689085a174454289f083af029c18589f4814f029c1b881d713d627d427789e90ff22222277c05d08d6015c55a840303262bf422544c1841e1c1a053c0a705d227d2053c0a709821d442798689085a174454289f08983029c18589f4885f09843ed83288617075c4f489f113d61dac02b8a5f09e601742358a1311be028c185830f03861a240c9820f0a5215ac040887707fd0aae0ac82ab100d0e4e260815f085e10a2053c0a705d227d2053c1d713d60e4c4fa84ef014e1e744f88ab509c6234c444875112be111c43e82a90a8e1bc413585d512ee145440b8892814f075c4f580a70826017423586b70616237a0bac54d04d605d429846278e1214542d2894689df27d40eb89eb072627a402b876b0a390e4e1c982e913e90e4e1c9875103ae27ac02e846b13e227d41f2830d11bd0f96344844b032e1e321c9c39305d227d21c9c9e903ae27ac57a836d00ba11ac26184c507e21dac4fa80571426028c1c9838103860f840c9829707ca112a1efc21100f10d3604080fe83af075c1ef834d13d21fe444443df86e20d364f881d713d20d3427987510ede1a24216434d93e2075c57589e90ea22244381879d0ede138c1a688d31126267c4d1855f0e1e0f7c44b889f0c4e074432d84ef0d610f7e3ce89e910fa138c57588930abe21c21a6c1d70ede2bac4f487510f3a0d341ef88b9112513be38b84ee8c4f27a43a886268863170c21887a113762112313c7010d0607242a3852b0bfe09aa2afc9e910fa0aa440b854709250d36106820b0ba5035605680d50699075e4fa855f0826075c05380c109e20bec1ea86ef06f60f9c1e645c98a8607222afc9f50abe1fdc3f9868303ae13c41b889f109c60aa42a1885f0ede0bec3ce8a6d0d9e1b7421683df0ea61d1445c8a5b112625dc37d84d1123a18a42cb455f93ea075c4f8876f0f3a1b3c2af8897113e27222afc1d70d9e27c43b7879d062f1a2452d842d10e225dc439895283af2bd43ce846b12fe0a740eb87f90fe61fdc34189f1049a0fcc44b889f062e234c52f8b0313ea138c1748a7f15da0aa457d81d30a3a084403f876b1232189c13d825705360a542e4807b100e025c0e5897d0b22085c04e852b097e157c50b862a8c4f1e744e4431793ea075c3f987f70d0609344bf89f115ea1fe418b836d09c60aa42a184c50986227c44b83f315260a743ce846b05d229fc316895f139222e44a983df05320a5444985b5100e189a18bc97f053a13cc126889f112e1e7458241d783ae27c4271841314be27d44bf829d15ea1e74235824d112e227c344862d139209ec12b829b052a194402d851d03aa219c444887f062d194653f82e911be194450d8806862f297c53f841311a60ba4235805f00b61474201807f12320c5c40382b30fba282a4e4c689085a254a110c4c5140104ee09d806e83af27d458482e912fe11ac12683f3112e227c57d846b05d222e44af868915da29fc14e8af50f3a18b44978ab91126239c25d891f124e24840ab89dd085a065c13d825705360a54225880706360c7c26a8889139207340eb80f7039608840bd4b0992fe0a743ce84f3049a225c44f8b058d12254c216497f92fe2c1452f80a708262b5c4f8876f152621a43fb87f30d0610b43ce8897113e254a583c05f11bd2c1658282e913e92c164bf89f513e209343b787f70fe61a0c549879d08d60fcc44b889f09c6))) (q (q (ReplayFast.packedGroup 6 0xbf43bc40ef8eca03ba2e0c7ef0b81084e0078212901f232c4fb401d803a00640f9480d8046007c0f946a380821a8a3ecc0410d791f4e34882b50d1e0aa449d47ad8ede27c2017c351005e0d1a35ec6bd13d90c3e4f6817f0ea60d5c186830f15bd0db61b689f68daf27cc34486d68f5725d450144ab89560b3c1a847a1933e268c50147878522253a3c2c34705b602a404584728f0702a404581c28c4f189c4f4476387fe1d4a04fc1e1005a027a3a9c34f14420d423a2c95f09990e1e40283868e770af44fe47359bce37bc39a4077830627b2029c077011a0ffc02947359bf6144c488471b85f61c6a390c055087901464f7829900a11c6e23589c280cb27ac1f6805d00c900b60f0802d05b510ae2168a810855150e2a1894c83b728ec0ed471792be27b402089f48e1711bc02e855313a11bc64f6845505c51bbe1f983e710c91b0e46086ec880b265c20246a193e21e0c36684d682170fcc0858a21069d1a1e1f983eb10d112a62088413095214fa341c22d0f5a155232dc6e90fa515964fa8af306aa159222fc45f065d0afe6c6896680a7274c1a5805300b2072c15f81c28ca32b0c0e5463b93de1aec0e5815f110511fe347869108fd02b606b80ad0f8d182623f89948beb13cc4f9817913e1177e268896d067915be3b58aee8ad30a4416c83470aa7293c1a445439542252a29dc4110a7514a60388063073d14264f982810a111456421865886cb27bc0bf8364885f190c4f78bfd180a10ba283cc3f13e2316c3ca443593d216a443e8434853f0a7c51844fb87ce138e1678068892727b44f489f5008203e438c445f870a190c6028329077d0a1e14389ec888b386421bc6390e3510164fb87f50b310f964af894a879b15dc4dc411993d6048408c40d9989a03621c3cd63070d0e2e1a48a55069d0e1e4bc866b0f0d07de3668a2d0d8627b20f9cc0f182227bc0fb81f28227025c3048112870727dc371886e86db1b8c2d64369841a20d219ec87b12810c5e1c28643180a0ca430084fb077e30dc625856e8623259420c404980920ba44fa42ab946e0d7c11d42978fd21f62142c4370b7d08f61a580af068d0896168834683af27a42bc83e083371dbc4bd41758f32285a09fc05b0385029e2968946809301244f889f70fea0cf2024c9f1009227a405384f30ea21a243c6412786aa141a060c95f117215a2053c9f113ea01244f481270ea205e40608413082227ac1f8805d0d1211143c688ab02360d5c3c280a7027d030623589f5009227a409389eb00ba0fc40bc887d0ea21a244af8af707ca03040ba878d08a22ae449788b90532133425d8b01040a169457688ab08ca201c0e5894704e618ec155413f87e211ac34480c10f1a22ac48c829913b60d6458084a6824f27c40938049027e234c27189e90ea222444af81d7111104fe4f8813e82f31fd4524414189b619a209fc04913d21d44448812711a621f427183e70e061bec235895f03ae124a093c04913d2196c3a8889112be2ae438188b9099903be4b684468183083453540a787160e1c508404993e227d4053804913d6015c5728ab50ed617d40c9820f01de13944f583f1156a2b9402b805d0dba11ac57688ab08ca030411e86e30d9a2be436840ef832627ac1f8805d08d61a2422588ab0a2a14a4385842d0dc61d4449783110102089443a83fe81830d644f583f100ba201c0938285052e0aac57883e081430ffc0e582c306a5012602480a109e613c40778049014213cc06040ef82f2219a060c897113e1dbc1b487f30d0610b43a9874509a21c2c36f82a90a86257c45c8b0514b615a435886870f3220544ba81d1056627742db87210aa5028602484f1049901264fa80c10822104c1208ab508d6012432d876f0dba029c09f89f50182104420984e3156a234c235804907e6196c3b786dd014e1fe43fa82a91232074c28e80ef0a3e2b5c1ef82950536025c40380a1021625f450083830b220f6c0a040ef8fee1fcc34184e30552150c44b889f0ede10b43a9874509a21ac434382b30bfe18144af89c914b615a43cc881512ea074407789dc827f2924433887d10fe02840bc851f15ae0a5414d865100be016c28e840308be0f7c48c813f0ecd05e644b889f0ede1a244af89c9151605e20a0c141080903be39085ce8183012444b889f0ede1a2427180c116ea2b943078369085a1d4c3a28953117213443c986870f550306625865b009203bc524892f1ab234744fa858115ee2f9c124826110b20abc6228c590f2a002c32680c11a12194c33284db0976029c0508e4f1b2e144c55c895f113a35b444b889f07e61b746f3886710f621f45b0819b117228b452d8569108e30dc4ba8ab1187e15ec2fc8c5518d6184c1b3861709b23444402859f12f235846bc8d750ce60ed408a8725116e19f418b819707e61b7423582cf098e038c085846912d6212218bcdfb1c0e386438d85591c2a380c6f789671b161a8426284688337196c0248ab912be1a240bcc897113e21ec3b7842d0e8a13441b484e31172296c4e489750f2620644ee81c9135e175c2a18721099903be4fa8af717ce09241308859055e311462c87950016193432d80490182365c2718513157211ac4af868915da347444e8d6d0dba16046f380a70ff21fd454982a91c9e0db448c8543098a131c31b84011a1202846ac8dfb0ca6) (ReplayFast.packedGroup 6 0x12fc45c825f04ae022c16d805f049a03344f5851106ca187430f874486cb27bc4f6825704be07840f289f500e20b444e4826b878201a43b140e788e6093206ec9f700e20b444e4826304be096c12b890d1206131c06e89f7080e0e7206ec39d04d6103c206841d0842017c012811b0806070c4f889eb114a27ec3b783a301ba039c24889ed081612f41b2439d93ee1f2426384ad10fa1fe443543878fee1c3a1a1cbfd13de27b45f4894284d7107446540d393de0fc402e8347130a1ab2038c07113d6033412640d187e215a2038c0710499027e3fc88f680e3034c4ed89f7070e097c12b80d1019e030c35f89e904d60a441f38071013e0ab404589ff0d5a14b43c2805f1475027e03889db13ee09ac12b838701a6033c06886bf018627a412f89b7147614b433689f080e31eb412b826b04be096c4e4838711a6276c4fb80d3019a033c06886bf0186248c48a82ad13de26dc1b8809f068612fc4fa800504a2163c04b839d0c32021c0ba8070813f09ac148825713b627dc4bb825b070e234c06980cd019e034435f80c313d2097c128848713e219b43018005124624541568a0b0cde16343118799013e055c2dd8539133e20f204fc09f10a220f44e146038ede0a4406189e9019a097c12b852d0a5e26e404589b684d7030c4f480d3070e234c06789db13ee034435f891b124a248c29680cd0a3a1444396860313e21be40b5826a8e5b030c4f48925124614b406685970e660d02135c9e90a5a09ac39646f98f6e18a637d891681a7276c12d89f7139209341b8893d068612fc06189e9070e234c12f8251078227c43b787bd012e1be40698399073e18a40548473010e27bc03889f48f7b1dbc06189e9019a1edc1e083c901a2276c4fb8387019e1afc469825f04ae163c3de805f0df6245c148878480e327b449486bb00ea01c4119884193d21d2c43e85ab0b5210d439486eb008e1bec50b89c30f3a1c14420449192be124251dc0cd0a2126e612f8257019e03341f382f7137216324edc17913e100b64f7802d13b62bb21f7c3ef140114464f587ad0a2105de102817707fe2c1a518c7f910fa21aa1e6c2e906810e1e4f7824d13ea356451889ed04c60f7471082e70b02030c5af83850c860abc0668b7513d227ac419842f188a043c62082430f4a2fa4005864d07ce379c12f825b04ae21f443887f70fe61fd44f88c4b077e0ad472787c906ce0d043f78dfb1a3a0edc1488c370a261994390812717fa277411f83cd1a12136c45185f30d3634443bd84a1070d28e61488226946303344f580c304c6096c381c9e911721d444af8ab911221c0c2664a2f8cae23b250dc1570d79203e40789f6942f16ec44988ef0e0a1af2508c70508aa253a165c2cb13a108c611889ee888f1d5c22349318ea21d0245fc931117d1d063448740941726dc45c891a8cdb19b44ffc925117224524f3c87d0f0108c623782da813f01b404f82308873234c21c8a3893a70ffc237859b0589261604582da8f071e0c4c249c99392274c43e878093bb008c00f89ed02aa1aec24e45218e0a257c29043bd877a0c4a4edc08b0d59274e4e480cd13d6117a1fec3fd0645273e382895f0ded27264f480c3016e27ac44e824c936f017c14882da91d723bc53b88ea8f0321a454b88668d83197c360477386ce1e02123c68f048d00264db877312ee00224e1c9a9108e27fc29c49b980be1e122ccc59913ed2616148898492871e9418b4617847e185a3b1c2e70ec518a634486288d5b02ac01381c283c727dc131825b01c6131c4f489430959023604d808d03c506de02386ad036d1c864f781e90e41059e4f4887d0e9616ac0cd81670d1e283a4d7c2c90215268e4f783dd0d1227b24cacbfd13de27a45af883314891f4620387d0931b0a4446f420183961aec01d820092ff27b422a81e5037125f6703867d0889243e70387348d471a8c4f6464993e613cc51745cf9172243a2d3c5a70b9d0a1615782d310b2190c5fd864917cd00de05f80370509078e4f781e11442078a4a3c9f30d9a251a4bdc6890a8525b6467855b0a85233e467895092d734746848a0c92a727ac2e1889d0ede165a4a3c9f30d121cda412c6c50e7e07ca3f0c20b0fc1202e371882490132024405855b129525062748b008b3323042cc492d93da05fc171485193521c4c428892d0bad24ee4f6818315b51f4622a82e90fa116664cc8598923b0bfc2ae491187e20b3c4e848e791f237ea0d5c65f12be06aa162c2c50395237602483dd13d9232e21082da901f26c44078a830b5922fe15688b4917b0a7414c842a914b27dc52e84b2902309e44084887809227b2441c04713e9088626182208e4727a443e859d014d0c8639189f085a70b4c60782af10b22fa45f38a4318210c764fa8047063901164f48045064107de3b781f6879b0f3418b424b85ce092a120c2e7048114560bf8ab288bf1fa454442858022145209ac13505090f461e8845e90ef058c53046d18da227da1bac37513d521d657189f287bb0ba457b422788aa089a147c28f07b921be55289e8908b1dcc55d481d94f627da3e4c7c913ed206652f8aca8fdf1dbc4f3414982b605222d7c473114916664fb85af15321662215c42b13e51e364c689f68ef30de410a80bb00f5196e405865a8a770ddc29d4113853a044a112c3f304491d963c689f285fb)) (q (ReplayFast.packedGroup 6 0x168c0ad87050e9612bc0ab81b7081214420b3c16704a2097c0168705007e055c0db840910fa16aa0b3c6fb04c6096c01780d3117223a401f874b0b521e6425789f0805b22e4131825b005e034c0d581671172098c12d802f01a600fc3a5825f04a2095c0ad85a3005a27bc0ce808c805b00b41b18721052225421b1c19d13d900b6102816713de00fc01683f303960b0c3b185430d221a3c46a41ab8df623ac476865d0f3207420cec65f095e27c20b3c26304b600bc069803f0e9627bc12f846b13ea0ba44d183dd1172112c43089ed06c61c9c2a6865f035606742d184af13e1034e25f8999125d00fe069803f009227ba069c03f005e098c4f689f507ba27ba01fc9f116c20e1432182af001627a42178c450c9a030c7108d97004a27246b6825f04a2095c131803f02f227c201fcc4b18b21e5401f88b90d120f9201fc5c7077e0d9c72789ef117234746f389f51a1216043298665011a13640458d291a7e199c3348115153a1c946ac8ac0805f27bc01f802f13ee27ac06480c50a3a033405b825f04ae034c28689e910fa219a01fc263078a27d46848257139200bc727802504be094401f8e2102ce030c6cb885d134e34746ac85c7011a16045f48859055e002c622864d1882090c329866509b6234c6f38d6d011619a408a8a9d0e4a363c6bc89791a7e34a426c836f06cd02364f6808d15b9059e01f8e21078a27d42c089f1005e393c46980251ab2043e6848be910b20abc0058b5f070a269c622864d0b8e3104121865313d220cc4fa8de7139235b412f825104c6347433284db021e277404583bf0cd20d9c26c8d291a7e25e46bc8d8f0c0e2a7439283e91b2e362c0668d7516ea35841a184f8811736046c1879b11462234001808a821f26a44208166807f27c41e289f50b0234245f48859055e002c0178e4f13ee00942898dfb1bce27246b682510822104c01f851f023611cc4f48b5f16ea043c6cb8d1d10660e144d38c451882193412186530cca059c1df89dd06ce228c26c8d291a7e199c33481150cf635644bc8d791b1e1c9445b8e070e6a259c6c58d751ac20d0c27c40d385220324062878301a50f16024895f12f50d961748aec83c71d1c3ab8a0281c7202c23f8382805f05e44f84025804a11bc4f7402583c6098c12d8025004e038c4f482cf005a0fcc12f8257081a0f2406683c5005e0d444f58365120d1036131825b004a009c07189e911ad078e41b84c7148d009e00b801113ee103420a402593920b3c01683f304b6098c4f7846f004a05e44f8402593ee131c4fd8025081e1f240f1402587e6070c01380248983103c260444190fa283a1ddc6551a3a34a2099c13316ea09244d385c7077510966378c4b18b104ce0998b770492269c2e383ba8583225c350413382662d841c289a70b8e0eea099c2b104160eec2e3838516be27c42f7820d0e6e11043478133000200cc01589f4826704cc15a40d7858227f406b84248c030e14300444193da0834511873705622ddc22083ba8c2f1d2c2d489a910ed180e078811c8bef01741f683e0823f0484049811e800f0aa400345ef841627ca2e9c7e9125516ee60283288b6327ac56681c88b4b137c1058c768777082c63b83ba81cf008401180e68a6b1fe41b888668a5f2804493847a8a2328644f4441d93d214b42f743c1922a2a8448943a393e61dbc2e9439d98b231ba03ac1310801019e0338075073d0096012834686cb15144f686fd13e10146028863a869f0d3c1a48291079904ce09982a90b250c3e28e83dc805b00b40bc89f084d7115c412403f93da07a401f8534834f0f9c09340e787ce1d8a016c02d13d2030c126402d93de00b44fb826301ce104c20884730499039e46e89f481bb21f4067c5a90bed00b64fb802d06e228c2016c02d13e9022e4f6879b075a18dc35d803f12521714038c157121500b60168291117201c44af8689129d01c64f78263005a093409789f700e20b4412d891913da02d44ee89c907920f0413584c5061d00b606e8e4f005a022c066824c8117356462589f11c422ff4169800b13de01c416889c91ada379c131825b13d62dd44198249085e3474622864d18b21e544fa8d090b02194c33284db0116030c126408b96be26541df836709b234a469f89791af219cc12683e70e060b9c1a3802f13da2fa4093805f0f4a185430b858d1a22187c2cf87e6805b0374727802d13ee121c045824d018603344f58aeb049a01c4168839c8117093425f88b913ee121c03882d101160e744af8a2e811712fc06180cd13ee121c04580e7000201c41688365073900b61268c4b13e2356406180cd16be27ac5ba8385132a10bc1df80c3019a27ac3b788b913de01c416889c904b609444fa802d042e0f9c1738763068e2bfc04b83a100e626a4420402d97fa0b4c0618b5f070a10bc62280cd13d62dd44ca8c4104860d9c68484d913ea002c32683b70ede033c71089ef00e20b444e48d6d1bce098c12f8257074605343cf81a70a1e34740168d3307ce0b9c6948665068e34fc26d8aff12f219a42de8d79056a363c3038a9d07d2362c6ba87ef1ac230dc2cf840114790e8e06689eb0ede097c12b852d0a5e26e402f8984873b27bc4fa89c913ba09aa1b2c9eb11721d4444980c102ea2244316852d03a2151c2d285250392204c2d885950e62165a045c9f7090e) (ReplayFast.packedGroup 6 0x1fd444745bd8d760e941d589c0859727bc14c82ca866b131c16783348b47131c41d41d790fa075a295c52b15fd165626f82628b271804413431980ba0c622bbcc4b104d0926124896f17fa2aaa2b0cbe91555102621788af08122f9a01fc64b007d038e26a84ed0c9a132c07145518f6227d2152c089054915366a089788a4335044de45179a82199a286cd3f13790eee34d83ba8a031a6c69544d989b20eea27fc4d91a550d9e6368366865f31b419742d385a6310a005c2d300150abe1578c4289db0abc62244d5855e002a257c5f90c21122e2fc8612885f17e46204385870a1832202c3850c850926124860c861316241844201829a0d14525419382fe0802046c08d13dd05460c98150877f1fd436942ff85fe27ba0dbc1b713e50e0e2fb89ea85eb10144fb409f86e2027a0cfc8cd111d00de1758036826b1b9c09a40fd870627da064c0fd13d100c606482f5033e00c218ac7fd077d00b601689f6850b16f4370859484c31fac18a41fd89e22b620cec0351a1100fe326803e81c7137c16e403f807e0b72044c2490c8500d601a8c7713ca022400584af13e219346218c3701c627cc3b788a916c20e144a389a681c72ddc124842e81132ff4169403583fa0a1426a89f103fa0a1442c82af001602240fe803513da28b41428859055e2ddc1248261095e194c625848a811330dc621864d0ca6141c1308249070a2ddc5b0808909da0abc61b8c4301c6312c62c40e3855e30dc6218507041609245bb876f04f631bc41c896507fe0ac44f7874100ba0a6436f80e305ce0fb42b0819d069513b64fb86fd056113564f58b750492098442c82af188a12bc32989f10a0e30dc1218c41145a171a265c9f1189615fc1ce40e3870a2d8412484cb16ed00d60fe84d513ee0a1442c82af13de2ff43d28c05065212bc62286530486310401a8249070a2ddc5b0874b119a038a26ac6cf03fa0a1442c82af09aa09842578c450ca6090c01a8c4089ab09245bb876f070a2d843668acf0d1e1106348844083fb0a1442c82af18f207f44f244cb849a2354307885489670abc257c00b188a19321c1c8cd07050a161428643055e27c462581fd0ca610bc245cc4518b21e5223fc9eb16ee1f14152428589160a14124848b17d22dd44f78ae512be25ea142c28508fd122e124838516c22ddc5f489f717fa0b4c23f86fd13e111fe63c81fd13c907fe3b788a883fb312c4f8800b0c9e19342bf8c37188501de024807683f707fc0fd81fd075111de4e085c488db27cc13c848a8673130c19c40d98aee0362230c1570e29036633180d8888b13144e043fb8aa20fec70b42db8c8a26220aec28d02ae1aa416d415182a2057420985cc881f27cc05b87b2881b27c4366876f0bc910263d289ee86130c2456a43c98f96347430d438d88da0e321e2c555003a115c200425788de095a17dc9f30d120bea1dfc6e90b250dbe4f684ed134d0d8e4f9858b0e6d0c1e17884f108950bfe02e84ca85f725844f942f993ee11845518a2885b71f644f642d78e3e27c216acd81109e360a165c9ef00ba22d20f8c9f70fda07c2134c9ed12be0b520edc1db05b5098e68e83bb0cca29f426c425f916e25f212dce07088906d66fd867b121d06860d081b484af0f9c183425193e605fc13440d3855221c2044c261070a2d7c04480d313ee0ac43a889ef038b1f844f940798f1e01e20dbc17f04dd06ae0d589f2833b07145fe819c835713dc4b941a587da0b2a0cecc0f0b75059e09089d681a709841248b75070a2d7c2f585e713e2196c06982d70562215430787f510e1034e069885917fa30141948c110562056e35286971295034e4f880890562034c27b84fe815f1c6c17d83ed00ba02bc26a408981120ac2087c2c902b50226130824916ea0e145af875113e602dc1f8810f13ee17ac42c89ef17fa21e402e8c0506523044352869702ce0694130824916ea27bc02e838516be1d444f980b7051a034c52088b5035609bc044819c835727bc0cb8880834b21a4280894b0c1e215416b419d84120bfa0b3c38516be092408f8b7482b70be41a3410f90b2043c1948bfd1809043e60882b1021e1a9434b8542821f1d4445680d384c20e145af824916ea1d444f980b70f6627ba01fc50709bd00be0d28538805b12cc52f8476804b27d401288b910ba10bc5fe82d3188a00b461b8507001619344f7803f005e379c4e48d6d04be094412b82631ab223747108d090ca6034c4af85210b8e022c1df836709b20eec26d8669021e030c0668b5f13d62dd4419834309f234446b088051aea25e46c58d791b1e181c1f48a9d1c9e05e44f8410f9c42365c68e815b1c9e05e44f840d384c600bc4fa89ef11ba22e44a580d31b2e35644fa858110ba10bc5fe82d3188a00b461b8507001619340128263139200bc4f788dd1a12194c45c8d1d0cca136c7108de71ada097c12882570d12171c046808b077e19a41b3811509b234a469f89791af227c46c78179021d056e2c0842f17fa0b4c6228c370a0e002c32686530cca136c45c89ef1bce171c046808b077e1dca087c7250a2d034e01789f504c627bc46e8025117238846ac8581018603344f586ed13e205e4727810e805b27d401f874b005a052c0a689f1048e21f42d486eb018602dc4f584410a8228aa016c26304b600bc069803f04be0944016816713e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc24b82930f2604642b382470552125c3f282d10f261dbc0b7816b0a9e27b4366829302da15c445c80411352017c1f386cf05ce0e8c1a3874d0522285c422891f12420b0419b4119917227b40208a0f049a21cc43d889f09a2285a059c04502de05ac059854f13d902ce4f48045016627c471089e913ea067468489eb155a31dc5b0840508fe2ddc2f384ed008a05b45c5816f02d6153c5f4842f0486137c26c85131822190c0bc8e4f1a3a28343e681190d5a27aa08ccdfb1896241468884f91a4a14845fe822d0ef6358c6bd8673028a097c6cb40b3830627d422a816f02d6153c4f580410ba20ba4235856513d602cc1f881190cb9097e1738a6c828b379c2c14045808a27c44f485b913d62ab44fa805f028a093c1e1857908560a741f0824f078622e44f5854b072e03441a0414593d216e40bc8e4f1172144c4f58aad1ab235b40a28d0913d227ac5568c7716c210143d2847f065213b45bb87c50bb2090c26f8d1d141a27d42c08a731af2241427c8d61033a136426d867318961ab46fd8bfd0a9638843768be9045a1dec6f3825e8a9727ac5568a1300ae0c3c168809501661f4c336842a828b31dc5b087a516ee27a44f587c5080a11fc19486cd0bb2241427c8d611a1213b412184df1a3a28344fa858114e6067426c84db1ada35e43398c4b0d5a37ec0ea81450ba2152c5fe8e2117d208b43bd8de704bd17664578bfd0c1516e64f489f503ee27c224bc327129107de020805f0d9a1dbc516829303ee093444b889f0c0a1dbc36688b91352103426b86fb0e7a1c4c3868799143e20f450d88f083ef1b3451681f7064e22e402089a905ce1b3c1f383a30e6e119415a87d30f261e7c30986bb092e1cfa2a9c3f30aa61f7a2cbc5970b7101164f68689008a27122a7c95f0a9d0ff64068418808b05941fe80448ba3015c187459782ca2b8402245758c2a2ab45ba45618ac2209a2b8c7430ed21c342ee454f8e921a24360454b91321b5a183c183060d14ce3d785968a33032c1bd451193da2f9c362862c8107020c10943c982663442191c983115d0b0644f8605058106be1e48d6082d330142f340cf91721d12017c9f1035e27dc06785a90d9a27d4017874b159e22a4498816906461b3c288432382d60c8a0d7c3bf13e103764f8857f14f1033e01783f7019e10ac0b488d4819f00bc1fb80cf13d6009428c8667035e0372067c24d10fa17fc0678165141d146601786ff13e1096e6fd8de70a26182445b867b1c9e096a1fbc6d50d1e2b3a017c02f0d9a27c21e5c3010a410c964e485d0863b2b142a641879a22061a170c8af15290a863fa86d2835f059430141878a02188a08ec67b0d41044e3eb81ca81d71604554402f805e1dbc4f8402f85f203ac4f6802f13da22e4376402f93d621f428c85a90e96298c4d4865f12be22e457286f3005e061c21a40eb81d6268452340eb81d61dbc4f840eb8e9616a402f829d022603ac288816510fa1464192857105420c7435a897b0e9616a402f829d022603ac288816510fa146419285710542012418e411382261dbc4f84113948e27d408982e713d60fdc43e8519053a017c46d88890fe60ad443a85430d6a16ac06e811c822721f44f586870e96146402f85750d4e28941e5816902260c9434782a905c21a942a589f110e214cc3c985d9114e20bc3b8883f035e153a353c9eb10fa14642d4874b0d721a9c43a8a630a2205a4373457590fa27ac1fb86870df21d2c2d489f5008e0a7402f88db049a222409687f3056a150c38285750d7610f414883408d6b059435a86e681bb21f43a580dd0b550fde1fb876f13e114660b6816b019d0fde4f589f510fa16a43a582f90a320bc427881fd0d7214443758a6307ed146643e89eb0d0e27d422a874b0b52011c02f824d0dee079409685188def017c14e8183087a0a444fa84550e9616a40238a5b03710fde0b286e6825b27ac14e809307c20fdc0968434808f010402385108c0705ac37340eb81d6180a191c323151a0c722b1c1850ded0ff61fe85628dfb107c22546f994461bde0bf88748dcf2b8418e46ad859e0fc4385411d816e0472354cc79004a31da352c2b50e5e26fa2e3c8bb0b8d04a63fa898e81bb04a406e454d94e61fc42a646a1918a10da16dcc370bf1097e32282db1b220fa4303825e869b27a4090834c8d3715f46b68d748d2f1f5c0f9406f83d2015403744ff899630dc28343a19a2213fa067c74b019d0e6e1cd8a57074119be0e482b50b7d19b64f5829d063227ba333c9eb0532277a331c9f309ea09922abcd130aad197635d81b88cb7358c53a8d088cab012417e89ec890325dc4cd420993e602dc240407d818a082403e464b93da060c22a86f6860f115418344e3898e138a321c58113e918ee30e85168c5b2aac41346238a9a187668e8d248bfb00dc0e14583822a17f42c18d6d11c622da1c5c2c30715186e1ab83e306a1186609381ca85ef21fc1ea8866834b005c00a82f70349146e154851a870b0e144b78bfd0c0109964f980cd0532099209dc6bb0276072a309c28d0e9e1c144ac41db83b627ba308cbfd155518362aa81f3104d17e654a8577065d02664f7805d053202622fbc859011210145f38b7516be0a240db45eb93d62dd4419860a8bcf0ca43ed82488bcb209c3ed848a834f0b9c0d3409b8de2026c45045c7932e) (q (ReplayFast.packedGroup 6 0x27c408c803113ea02344f886cd0142017422a818305d211ac0cd83250aca15e445e81168233093c1e140a1806227ac44e824c8137227434786910ffe2192046c04913d901c60ea85fc808f27a443e85aa806300c44ce811911a61fd444789f0806327c40468a2d023201c44fb804713ea104420989eb02360a640cb846b05d20c641f8805d0126025428e803101320282046c9f713ea0234023807113da065c140809b00821bc408c84110826147c52f846b05d217f432c8379042a01ec55b83ff039a237a046c08d008e01c44f6811913ee10442098a5f0a2a27aa08cc119009201c208cc11900e227b41ee89f4823301c402384f313ee1b6417c402f87e2017408f402b805e00aa023c9f10b8e011c0248070808f01c44f6818313ea04644f88047027a22840ab812c808f27dc03889ed0306011c4fa8119080e131c4f5805702d504b63668737064e26a409689370c8e0ad20b5c9ed08aa27dc56d86a308060872096c9450e6d011e08c89f5008e01c44f6818313e226a44f686cd064e091c096813d0e6e072445089370f26118209ec6cd0ede0a4a023c9f1023227d40ce8d0918ee2fa442c8b77049213b426584df09b204f44f68c4b0b02144c6f38d9713d61f143d28e4f1ada05ac4828bfd1a2214043e681f7022a167c06e8725116e06d44b38a8f13ea27b45bb87a517d231dc023877b16c208b20b5c249115e2ff4555413d93ee01c44f5811903fa27d208ec31913d50466038804913e227a44f6807103061d2c36683a3115227ac14e82ff03da172c0c7407180e2257c4bd40458d8a115c02240dd9ada04f2048c3f307ce0932046c76f0d9a27a4567869107ee1d2c4d4887d0b52185c15487290dd606a40e84071854227dc0ff811913ea1b3c6cb819d0b02342404680dd13da0a0445c8de702fe009420689f10afe312c5f488590f4a393c7108d6d02d609341298d1d113e2d843328bfd0562180427688af0996315412d8a0d0f9a35645398d790ce2045408e846f059e1ab42a98b7504b213e409985f104e218540e68b8b05c61274048807084b3379c08a89f513da0a0445c817f1ada35841da8d750e4a22dc34089671b162774045411d93da1e945f48dfb0616047468881330aea17c2046c1ff13ea06742c08d0902320a844fb84f51b2e096406e89ed0502144c45c8de702fe27c43b786cd0afe312c5f488590f4a393c7108d6d04a609345b08d1d070a19945fe808d09da180404584cb115e315453c8a0d0f9a19a408a8d5914e635e46c78725116e1a0433e8967086e362c70c8d751c0e35846fd84f90d5a17c45ba8615171610642fd84ce83ff07fc06e425b93da1e945f485a514f22ab41918c5484a71dbc3f783f7088107fe4f889e90fde1a443b783f70e961b341938435055221f415a84fd0c3e21c43c5873d0bf6135a09ec3b5027a35e20fbcd6d0ce235e46ac8186827b1874290411997d2216463b80dd13e207fc5b0838501c613b426584df1a1213644fa85811bce27b43d28d6d17fa180445789051a22140431d859f0a1a04646bc8671076a181a08ccd6d13ea160463b89ed0f4a2fa406e89f103fe2d841c286cd17fa1804457890510b213b426584df1a123444280850d1af20ed44f4876f05261cdc0208247117204b408c8b751896388419382a91352125c0fb87d30f161e4c2f68a1715622404116825b0ef62b1a096c691126904664f880dd0d9a27b408c81850e6d04664f880dd03fe1b3439b86cb0d2227b44f489f101ba1dbc3668293048e22e419389a913ea125c3e9879305a2046406882e701720f54113849281bb27ac0968025053227b40bf82a113ee20445f4885916ee092427684cb09aa27c42bf8c4b0c9e27b43d288b913d604b45fe8aab115e315406e83b713ea16042898de7053205fc1508e4f13ee38846b684f504a6365c0468d1d04c61ab40458dfb1a1228343e68669022a19ec21b8e191c0e22dc3928d8f1af23564539412d93e204f44fa804785ea1b3443a869105520ecc14e887d13da158c2d4874b13d60fc402e804705ae21c4073812d0d7610f451c81b8827b27d463b89eb13da1e945f482a11c9e16043568dfb17fa347442c8b77049213b426584df142a22bc4828ac501c6098c3e689f10a26379c4f589e90f8a2d846258e211ada08b468984a11a4a14846bc8671076a181c33d84371c32381c45b83e9151e1dea08ecde717162e2409e811c85eb1b54347887485af21d444486910551063e4d485a90e9621d443e84350d1e1a44375851b031e1bd4537411d8c620f1c31b811c80df0ffc03781ca81cf0b0c07342c18ede16c2150c2a113e1097e364877c83ef0ad43e9879311f6285a0c0cc6305ae31820b9c02300420a9a0a2c01900360a9a059c9f70db21662015c02b13ee1b6446082f4808b27640f9402b808a00ac4f68a2d13e10116059802b93ea27c401589e9028a07da015c9e913d600ac1738a6c805701144f489eb005605cc108830e82e7365c0228d5913d61ab42c089e9033a2d8420289f10afe1e9423f832902e6098c68e8d09141a1f341508e4f1c4200ac45c8033059203441858491079105ce27684250b4905b63928e4f0eb100ae0c0802a82d71d344ad833c816727b43a4865f12be1a240b98596808b27d44f48045016627c40a2c16f02d6153c4f6856702da26a43668571048e) (ReplayFast.packedGroup 6 0x2b143e68d6d1b2e09342a982cf1bf6356407240a993e20bfc6cb89a91bce27b40208be90b8a06fc22e815712a223b413188f903a621f443d8b610469021e0048c7905e605945f489ed0a162dd412484ed0996137c68e80ab158a16040048c7905e605945f489ed0a162dd412480e309da132c26f89f302fe05b401b80dd010e02a413187cd033602ec35f8dfb1a3a388404a81e513e207b42e5841903d2228c1df85131b2e379c62587a51a1213e40eb850d06e619ac5fe8b61022a08b433d865b03e1066e004816513da27cc0bf846c815705945f4800913da142c5ba82490f4a31e44828611115d02a62088413038d021e004816513da27cc0bf89f101ba00dc1df89a90082234c14085c5037e097c22d8459010e1e7420181c7025e02ac054861b02ca00244f689f302fe17bc3e789190abd05b600481c481bb27d40b68d09006a05944f685131bce00244f984f51b2e13cc71084e109d20bcc5f4850b16ea0924276828102fe1e9404a8c7913e2132c1df82ff09be13640fb887d10f62d841048d6d1a3a160450687cd046a07940f681fb0b9619a420c811500a6241468884f901ba1c940ce813d077204b431c8e19033637bc4b48d751ab235820fbcd09006a002463c82f302ca2fa44f6850b16ea092427684cb09be13644f9816d09ea13cc4f883bf0082144c45c8de71b2e388427084e9050205fc3d288670fd235b45fe8aab115e241468885010c7607dc08a84f901ba1c940ce813d077204b431c8e19143a066c6f7825b03f625a46ba8d591ac108d62c08d09006a136468e8a0d0f9a27b402085131172379c7108be90b8a06fc12d845d02ae096429c8d59046a247c5fe80e50c6a0f4212dc9ed0b8a06fc22e81570a72239c4a842598b02342401a84d91a3a28343e689ed008238845f485c508b22a6c6ac8bfd07a20392104c89d0499074e6fd8d090a26365c710824910ce1fa45fe8aab115e241468885010c7607dc08a867b027a0ee409686391c32287439284f901b905b64f883bf02d9071e0e989f282db00240b289ed13e605fc4fa803704121f3c0b6800f080505b6004816513da27cc0bf89f504121f3c2c08c7905e62fa42858b750492038c27684cb09be342426c8d1d141a1f344d4800f095a131c6fd89f313da0a040dd80bb02fe1f3c45c85130d9e365c1ee8e210b02379c020853f08ea0b245438d590f3a29cc12f81e5039a073c0458347072205b2007c01713da05fc00781c710590826004820b13e5076e50e8e2103b5076614e8afe83a7147c133416593e2025400489f31172197c4d4895f13ea096429c85cf123e24843ce832705fe07642ad82a3099a1c440e985b704f60c8c0cb824f09e608243d785a7109a11ac174853b04b612dc4c383250b6e1ebc16b8591112e059421d8862864b104c225432393e20c9c45c8774863322744e3430b913a1fa4218400b87f6002a17cc47105f107fe50281fe805f0a6401742ff8eee227c24042f98536102a137c0b704dd0bd63f984ee85e721640448be705db142c5ba421d843a0e1216bc5b70a650ade710863883b30764152c55b0b910a8670c855881cb34240c380e48527065c0cc854284b71db43bb8a0284b3230c32341ff8ab207fa129c8270d2e17920ffc13503fd025604a89f4823b228c198409593d600244f980b70532047404a850b13da094c279825904f6112212cc8430592034445c829e84a700244f989eb016e0a64229424f90f61d8419d41d7958a34440fb8d25022a0c0433d80dd03ad091e17688b081cb13e4072421d8fb616ea10ac12d077103966b080e483ff04b41c740e5831e35d408a819301c907f66ba86430c7d00ae12487db0055039633d872501c905b6334877f022a05b20edc13d1c32076c1c741f19166075e09e872503ae0e3a0edc6390259075e3ad812c836b37bc0cd41ad9b160f5a0d4c4a50cf9068e2528e08833b22dc33e419b916e38220c9cd7b1b21063e6bc867082d735e46c8415189aa19320a1ce4d07b104f6727868a826b393c320412d9c9e0f6208fc865035a219a005c1a305a62164602860112de30fc12184df141a29cc6bc8d8f0e4a22dc7038c551412344469283011ac235d46c589671bde380c70d855909a6002c326865309b2136c33481150cfe123c15b84b11cf1046627e866e801f003c19f4083810627da059c19313d90236029857280f7083c0a8406580a612ba01bc00d006d018e0a1813480a70e14217404b80f6070a004c063011a00244f880310e9602cc36685c10232066c02589cb13d5012e1e1887480570a941944009809627c436680310b861dbc26b870d0e2600ac004811706fa0a5a025c06313d602e401589f10d9a22e4046803107da017408c86ed0682252c17988bd13ea0a44382871710de0e0c03281db05ce1af40258052822f22e44aa897512a1028626d866a811b00ac4f6895f12f500ae0318031005613c4059402b93e202844f5803100560232050c063006227c405089f50caa2374209824a814327dc4da81f08137026c39b406380c627c2046c89d06e9018e0188119006202340318341006227d402e824d0af222f444e8569072e0f82046c9eb113a0932031c9f505d211ac018808d0306010422a80a100ba27c408b828d0e961d3c3f4824f0aca1aec4328781113a21fc2b58063078622f40eb41178062))) (q (q (ReplayFast.packedGroup 6 0x93e6f380a1049d0cde097803113dd02565fe8b5f17ce180404a89ee864f28744b481ae8647312c39c42b792d20a2a151c9e90ebe0cdc32f895f11720bfc43e89a9064e0a8c292870910550a2e0ce81b5036109d64f5861f0ace1632132c63f11fe1e9a0ecc67b0e4a0762128c1150efe1c940ed424f822a0c8a0edcde70a2606740ecca1d036304f41da812d077106be6f38513056d05462ab81ae825f04bc12789e90ebe22e44d4895f0cbe23b445c89e910fa189c4bb89ac814f029c4f4412f935227cc1df89f7025e13d44f485a902a206c4414415193e627bc4f683bf13ee04bc0ec89f10afe27d42c08de709ea365c5fe8b5f17d2180410e840509da1e9419f815118f2137c1db8d591ada312c1458a09077634743568ac50a9a37ec1c18115061618fc3d38d0883b3144c6f389f3077e27dc09784f51b2e2ff45af8be90c02087420284ed13de27b43d2833f02a231e426f83b713d235644fa89eb16ea20cc1b983d11ada34741318581158a15341c1811513e234243d3863f1aea064c625872504ea06743bd813d0c5e0e5c1dc412f877e27dc4f689ef13e605fc09789eb05322a7a097c9f513d204bc2c08bfd16be2fa4300821d080a13b44f789ed0f4a0cfc0a88c7909be0edc1318d1d06e635b46cb83bf1ab2379c2898d09141a29cc1c1811513e2312c2bf828b14121e9c31f8d7503261c940ed819d1bf604f4356838f04ea04b43bd83b50c5e0afc0da412f93de27b412883bf13ee27cc1058de7025e1fa41f38d6d10be0efc3fc89e9106627d4173858117fa2d7c5f48601043a101427689ef13da1e9419f815118f2137c1db89f302fe35641328b7506420f441d183bb14e60e0c68e87a90c7e35d40c98607077a27dc6fd8423098e0b3c25581d907310ef60ed8abf0c5e1dea128c25113d5076604b81d8825f0efc4f989f7041627a443e89a90f7604bc4f789f313da05fc02689f505ce0efc4fb837105020ef2121c24313c60e321dec919016a11b440383bc877f0efc4f843238efe1c940ed42a393d221f419182a283b7379c28981da872f04b415f81b507690e464fa89e905ce235a15bc7971c2a19fc15b8390866f269419b4391872e0e441dc43e183320f944f643c39c2a0f0a1ecc2e101c5076e33d81da87af1fa44f5889d10fa21c21e4c9e913d620cc19287a71a11085608a8725042908e64f78bfd0f4a08e21e2cd090a910c2e6ba81930e4a0f1c10aca1d033a04d41da8214815335d40c98725143a02a409e838f025a28d41da4163829a058c185421d880a08744f7416993de02240b442b79c360ada1e1ce1b0ab104d670c8134876b386415b43b39bde1a621d1cd130a010e5e7108584827b388409e43919c4218f20c7c7cd031d0e3628b818e8707136c0c7437d8f9a19a21bac5170cd10d463e6866a8487145c335405380a6090a19fc8af04850c061808d628347187c0d142db867e0b6a08cc58b0231082610489ee83db07b44f64319863227aa1a3c5e513dd093e4b1824e867f00ac204433d93da12e422c83a8867700ac5fe860b081227bc54a87db00c901f613c807d11ca01b219bc88512b616d2191c32313d10cd620388dc86631fa440f432d8fd221f4433432993d221f43f486eb104106c641881b0864b30dc4f78b5f080a2ff410e8c3f16ea05b416d41d993de11bc42d81d90a890c8e2a3872a805700ac4f742f397d227d417989ef0aaa192c11f42d7853613241c6425393de2ff416b4095812a0014129432193da27bc3d28bfd17d231e41964059882214742c4805885e72d7c4f489eb16ea20cc24542db85b61e940ee405980b2154216bc7a50b25039650e80e481bb27dc4d888bb132e1fb43c6401d96ee27ac00e80dc85831e944f6428185362c02139c2c113d5077e4f781e900aa077a022c8390089099e61b8be71896122c4f889ed078a08e2005cdf10015097e23982c680c7195c031425b81960c2212cc08f038508d6260851884132d7c5ba816d0bc907fe53389f2823727cc08d87b280c71a14031409597ce2d7c4f48511012907de16788e106a1066e139819a83e3130419a81c283db09e40bf81be836f06dc4f941e5859e131c21441dd986e2f9c1c28c3f13da01941ca8a09107230dc2fc8a09008b0c8402241459aea051431f41b784f206da0ebca4d13e5074e1648568839f0abc0a8407596ee01d44f541c784721dea03ac07514ea190a0d1c30b0a59066e13e880682e729cc2a68173028a08fc504416d96be17ac4f44165986e1e6c1d681310c1901d661b8b5f0c02209c03a89e8826306044b2888a81cb38640ff40e38aee0d9a06ec13101b101d6341814d00e902ae6f881a28153144c0ce409583ba122a03acc370aaa01d406c4009801227344f8408793ee2004466880e801327d4004816513da27cc0bf80dd11a60bcc5f4850b16ea092427682810f4a025463c80e30996137c0b68d97006e021c27984e909c2128c71082091ada02a413180ab01761afc6fd80e5120a22bc5fe8aaa81cb34740fd8d6d0a2616046f38ac50f9a19a408a867b027a0ee409686391c322874392877f1ab21532055c00918f20bcc0b28be913da142c5ba824901c613b426584df13e602543d2817f01ba05b404384f309460a0410488d309d213846b680a904c634742898e210b02379c28481cf039a2ff455588af120a) (ReplayFast.packedGroup 6 0x1dfc0c5801d042e27ac4f789f513e6277408980d7010637ec1cb418b9b2e0f24392863f07ea35d44b4817b9bce0a2a089c9e901de257c4f882ff1b02360c16a85370a1e214c44887230eba1eac4b6408387ce27cc27a89f508de0b3c16b861b0105035e4f4887d0a4a257c4f888b90fea018c18a896d0eea04e438087e507ca074447a88910d3a140a062c37107ce0b3c26382570732017c3b3408386e227cc27a820b1232131c01388a502be1f24041841b08e606ec253821f044605ea032c5b30695014643e87e910d5007600e895f12f60194028823080cb007402889e900ca1a3434288d480cb011c00e8bfd16be01944f7805103e627d43568dfb0b02101461b82af043a141c63c84df007e098c68e8d971ada257c6ac88b90f0e34245768a0d114629cc1be877f0e4a0fd40ed405585c2067a028c9f1139a27a400e82fb041627bc03288b913ea198c1f5829f0322065416c8569131a0b2418483fe803b27a402a89e713ea011c03289f1139a27b44f7805113d2015443e83f9018a37ec2c08d591a3a34245af8405186e0abc5f483850a0e272c63b84df141a29cc2be87a517fa1804170819f0f4e18fc45981cf0ca61994050845f00ba05e4232801d0ef6191406b401d97fa2ddc5f489ed186e08e400e8112818b032c0d28235006606c202ac9ed13de1e9402889f1008e05e44fa858116be101461b82af17d20e142838d59039e35b40628dfb00aa365c68486531a3a19940c589f50b022d7c2028047186e0abc5f483850a0e073c45c805100aa34243298d1d0cca27bc6cb80c51bf635b44f687a513e205e46ac827902fe2ff430082e101c6283453983831bce022c128418b98ee137c5fe8a0d0c0229cc170819f070615240d4405580ca01444f780c51bf635b44f687a513e2011c5af8405186e0abc5f483850a0e27346ac89cb18ee00fc26f8bfd0c020b840cf83bb1a3a015418e81410efe27c40bc89f50b02356468487a70c7e35d406bcac907ea076a062c0650d5a27d2028c9e903ae0cb40eb89ed00ca011c4f9827913e227344f781f3041606dc062817f0f4a365c5af8405186e0abc5f483850a0e31e426f803f13ea356445c8d6d04b201941f8817f13ea062c4f889cd03e211bc26082cd0d7e131c1bb80d70126014212ccdfb1a3a098c6f3808b028204545fe81db0c021c94170877f033e0c72118c9e910fa1e020f9c9e911ad075e4f689f313e2273403289cb13dd06c606584c1034a09644e941a99ada35d40d481930ce906a66b68de70615068e63b819f8aee0cba0ccc9ef00ba2744213823080cb01944f483d6813f1c742eb406593e227344fa819f1bf627bc2378065098e068c0cc804713d227c417d820b11721bb416781b10ff20de41bb809f11c207dc421855313a6016c07d86bf05f212d40ff881d035106c66fd89f509560fcc12641a9897a201a0d1c4c706e20f9c255419980ca257c45c8809033e37ec26382cf13de27d44f482dd11c20dc403489d280cb27c44e689ef033e37ec0cc81a308de27d457688a316be10140238c37055e2dd44f489eb106600ac28381cf17d2019447e89ed0f4a038c1db82631a3a16046cb8d6d0a26379c6ac8141022a34245068a730efe1c9414589691aea18fc1a187a68157365c6b689e913d620cc5ba80470a262d7c6ac863f0ef635d431781c70d2606a405581b0838f35b44b482bf0f360eb431781f3038d068e4f488d70333067c6fd84c713ea0dc416783e709f61d8c4f7416f93d627a443e852513e2058c4f7889d13e613d410581d103461c8c18c88910b1a0a74146816f03ae09b40cc826104d217220cfc19f13d227ac22f419f833e27344f842dd93d2235a0a5c9e916be2fa40238b7513d620cc1a1814b13d9067e6b68b5f080a011c61b82af16ea27a44f588330056141c45c833d0dda31e426f8325039e0b741dd8d591a3a0c741c183bd1b2e067c4fa85811a121e9c31f8d7503261c941fa81da877b22e419e86ed13de067c02a8397808e27a468e89eb1ab235b45af8405186e0abc5ba88330056141c0e78c7909be0b7419283bb063a05043bf8d1d1ab227d42c08de70c0e076c5648d750c7e1e9c684433d93d227ac0cf8d5913ea16046b68b5f080a011c61b82af16ea20cc0158507039e27b45f480651a3a0cf46ac819f1a3a2d7c4f489eb10662dd40238c3717d201944f689f50b0235b420282af0056141c0e789ef068619e402a8367076e098c18e81410efe0e5c5ba89e913d620cc5af804706861e9c68443978c7e35d456483f503b50cf66cb8d090ca619941a186790f4e0d9c31f831d1aea0e0c0c9872507ea076a190c20b13a9052e11c87a880ab0f9c4f888b913ea36046c1879b1116228c42b83ff13a61d8c0a5805505a22634314419f93d627c445c89e9132e0c540cf89ad0eea1e4c2ed88f51125067e4f887f5008e265c0cf89f313d227ac46b84f516be101461b82af16ea20cc015850718f2137c0e782dd04c634741058d5913ea16046b689ed068602d418e838313de05fc0eb804d05360cf43bf83970c7e35d41908ac91bce181c50e81af035a18bc3bd4397808e2dd45af89e913d620cc1a183210f5109a632b8268866f379c145416d97fa05b2097cb5f17fa0872023c12f13d20cdc3a585a9008e21f43f48435135205c4219861713e10cfe4f4854114e1)) (q (ReplayFast.packedGroup 6 0x14e4fa801b08d627a417d819705d2112c228804903fe21f414080630fea0a944d088710bb60ce440387dc805b27a44d08d6d13e227bc03e8d1d16be10144f489eb10662dd401584ed17d2014c25989ed0f4a2ff404688fd1ab202640188c3701c60edc1a18ac50cc20c741c189f50b02006c21f84430106101c6fd84550c96144c6f3802d127e29640488523024e228c11f877f0c0e19ec62585f30f5218fc6ba8ac9143a04d41c7812d054238543cb81ad0c5e1dea016c9f113de01f404189191ada34745af840513d227ac4198b75005613b45f48053096627b43d28bfd011a23f46ac8099006230dc07183b706862b14330831d070627d42c0801b087e110c2038dfb11a6192c2898de7005a13142438c4b01a20fcc093823f0be61ea431f8d750326181c33d806d1b2e1c9450e8135071e04b41508e150f2e0afc317877a805b27a44f889eb070e27bc018807d003610fc22182ff0106101c46989f513da1154325802d097e01cc1f98897024e019c4f5889707e627a41c382ff00361f4c49b82b505a2089422387930732017c47780970c421342033ca590a46072c102806700d214a41688233122e18a40ab8a07067e02aa039c9f113de01f400d840711a609344f489ed10fa03144fa83e701ce27a44f5876f0f6e0e1c018801b13ea27b422a864b0a46072c03380690a520b44119862902ae09d4055406d93ea0fcc093889713d20e1c4f680b510be01b41418a59100e1f743e9406d93d20e1c01882ff003627d44f684550c96148c0e58073040a01b41688157122e18a43f28119140e0cfa068c48713d200c443e801b13da27d422a80c50a4603441688073049903464f489eb0ede1edc43e801b080e234c4c9862913c209d4154887080e70f9c3b1822f00e60e6a062ca590d221a3c06940ab82321fcc3f2409993ea160468e89f113de01f4041801b080e37ec5af840513d227ac4198b75005613b45f4805313da1e9432584b30a26379c6b689f318f220644ee84df07a2365c62588a3076e0eec18e822d02821dfc3d481150e4a18fc33d80e4810727b400d8179103201d203ec9ef13da006c1ee89f480eb27a446b404793da12e41d481550379006e00d89cd13e100760bf83e08037007400d89f513d21fa41738888803b007400d89f1008e2d7c2028c37055e27d44f48d590106007403a807d13d9020e4f98c7705f605e44f68be9025e27bc5fe8507007e1e9430084df00aa0eec2c082e705d60b946cb81f11a1234746fd8a0d0f4e061c31f8243035101f64fa801b05ce22e44f488db135a1dd4068879305e901d6023801d13de05fc14c89f500360bac172807509d2138468e81f11bf601741f88a4f0b02272c4f481f30f4a082c43e88b916be101461b82af039e04bc46d89a110ce141c3f9877517d22ff430082e101c60edc1318083056a0f341a78291058610f435d81eb03ce01f404983a7090a0e7a041c9cb1b2e1e946ac8d6d18f20154562831d031e06a41e2407595a20094408401d93d6007400d89f513d20b9c1b9401d93d2006c00e89ed117227d4173887d11b6219c3f98774803b00746b68b5f080a011c61b82af13d227ac4198b750056141c4f882ff003622e428981cf13ea356468e858105ce365c04186ed022e22240b688db13de2ff41a1833b17d234243f982b50f4a194c3d3894b01c6199431f895b063a35d41c181930e4a0fd404c8d6d1aea064c39283f513ba05fc4e788a300e9026663b876504721d1c2b680aa810734746ac89f318f209e44f7817f13ea16045af89e913d620cc5ba802b080a011c61b82af007e199428384df00360b9c6cb887d003a35b445c851302da236c43382db0fe60f24562831d0eea0e3431f89dd1aea064c3928de701160fd415b407592d20cda00ec3910037006c4e689f0803700744f889f513d2006c041817913de02645f489dd18ee2ff4062845f1a12011c61b812f101a2d7c30080551ab21014157850709be347418e857d13ea16043d3863f116600fc1dd80a113e21ab46258dfb00ea191456483f503b5031600d801d010635644fa8099008e27bc2c0896513ba31dc61b8be916be27c45fe8601101a312c4138555025e015468e87a90c7e1014157850709be0e8c2a68d6d1aea064c01f83bb07061ab46fd8179018a0fd40ed409992be25ea041c9f313ea00744f789dd0036257c45c895105260a4404c401b9ab2011c00e8965101a27c445c851316be101461b82af13ea27a44f58b75106600ac283858113de020c0bc86ed02da27b45f489dd05c231dc22f80e3141200fc6b68d1d04c62ff411c831d02960e0c31f8d75032603141fa80d71ab227d400e858113d2011c45c89f113d6020c37689ef13ba31dc68e814b0c7e25945af8b75106600ac61b880d02da0b845048405055e141c071831d08be35b46ba8193007e098c1c189ed17d208e406283f502f2006c6fd81da81af365c0e3817a818b356455f862f0ef5006e4f489f113d627d400e88b908be0dc41f3876f0036085c16784c704ae03143a987c30732017c296835d012e248c100858f0f3e243442f870f0fc5020e4f789eb003a085c4fa89e913e62774041816f06e5020e6b68b5f16ea27a44f58833005610140238c37055e31e401f850709be27bc4fa801d13e6277419283bb1ab2347418e83830b02085c28980d70226) (ReplayFast.packedGroup 6 0x304460781f503f2203410582810a3a1f3c0e689f50dba0ba446f895f06ae0ffc4038221040a12ec01c411b93ee26cc08d4167847a0664227826a823716b408d836881fb27dc466893301fa200a0a8c4f3139a27c20a6c113186e2dd40b4873901ae0cbc3d2805282970cbc50480d30915052614e876f0f9d051626083d2826b1b8c3df4045986e0112023cb75008d04ce45c86ed0a861c1435140cd819a1b3c4fa412f819a07144f741238c7e190a066c0cd13d600b444e89e90ba50336066801b024606ac4f7412393de033400d89cb110d03364fa89ef09ea033414c884903221dac123411b93ee26cc1b6411993da115435141138012010a047c70512be1c5c047411193ea34242c080350cc9039e17c811108d1039615583610475011602282c101c5034616981690a0e137c63c86c313da2fa43d280d0807700ec0f481ec80971e3c02540d796ea27ac61b80551412182c069c1810621011661b8a79008a038a068caab07b1032e4f682890195033e351841e81971c1438b86bc817302e40b340af93da28044e08459037100060008272811f27d44f6832b07fe055443681a10465021e2fa853c80d30b3c03486ee806727bc4f98087003627d417880af07da012446e8077115627b42088413019600cc2c481c306f62abc04786bb11a1021e4f489eb005a117a021c087003603444f984f313ea00b44f780cf07ba010c20884130b5d033e4f689a913d216a43af802d10fa1fa43758149019d02a650e80a881a327a43a5802d0b5226a4194861713e1021e043802c818b0df43f88374815304d43cb83c3015102ae05088b3022a1c9433d8a1d027a0ed4054c12d077101ce6b68072801300244f740a78f52054453e863e813323243ea40958fd208da046c1151ab20c743d4863f0151020e6cb8665063a0e0c3bf8082807b048c01e407d9ada35646cb831d0f4e0e0c03e8083822a076203ecd6d1ab21dfc0b581450c6d00f601e835b147d01d66ac818700e60e0c10a40739ab2061c3d38d5902d607f2036caab00a9019e5558aa70c01018e4f580b70ccd0166459869b0325011e305804680a72dd45f38aab0a22011e5ba89eb104e0ff41a34039904612d2016c02d139a27c2018c1650baa190a016c01b005a13cc4f989ef0092379c4f789f5003600b44f6846b05d216042798c7716be10144f98031186e0abc5f48385007e141c26f82631a3a060c3d284550c96144c2788d970bea13742728d6d00722444509805d1bf60b0c46f823f06b2011c5fe860100aa2b141be81150cf6312c12985550f520f2c3bf8725143a04d41dc812d054238543cb89691aea356431f403993de27d400d802d13da11ac174858109e631dc5af840513e600c461b82af17d20e1401f850709be098c68e81830f4a115432589f113d221f428984f11b2e17d426e84e51ada27ac5ba88fd10660bfc0488055024e2b1411f8c4b05e61ea41e5838d022a2ff416f83011aea064c392819d007236046c1853705aa011c0fd84b910a608a40dc821703c6220c20e403992d235b40da8135077204b41508e1507661e24349402d96be1014016820b13e627bc0188c37055e312c4f88c77003627d41078211083e144c6f38d6d02f234742c0846b066a237403b804915da37ec28e89ed17d204cc1b7805b04a600e427f803f0e72237c5fe836712fe0eec1aa83ff158a228c11f87d706fa15543d483cb0efe181c33d8d590f4a27d45af863f1aea2b2450e8135071e04b41508e150f2e06b44b4862f1b2e0b7c0658b74805b00b44f8801b13ea0ba41f8805313de1ab4509846b1156012416882c905862bb41ab835913e6046c0cb8299050201ec20981ff12ba22fc0e5827d03360e9c0ac8221097614bc49789b30781014e00d802d13da19244fa89ef142601dc45c83dd05a2014c00d841313d227d417486910d1e1f4c46a81d500b1014e6b68b5f17d20e1420284ed003600b44f6864913de00c461b89f514260b241ee84130a2a31dc01f850709be098c6ac8d1d0f4a2ff43008055063a0e0c16186ad1bf622e4325807713e205e422a85810a26379c52c85230116072c3bf86070cf6096c6cb8725143a04d41c7812d054238543cb89691aea18fc3d38d08805b00b44f889ef0036012463c8b5f080a27a44f5883316ea00ac27682a3186e141c26f803f04c621f429289f505d211ac57682fb050234740cb88b912be144c6f38d6d1ab2014c2088413080e37ec0318067019e100431b86fb097e050429c806d03ba0c743bf86070cf601cc1b887f910cd01ce6b68c7916be101401584ed0a0e137c18e877f17ce37ec4fa801b05d216042898de71232312c04a8bfd0aaa1ea431f8d751592287409a838f025a0a8470a879712d206b46cb862f08e60b7c0dd8ae703f229a2029c01b13d20bec0cb804903fe03bc43e8525018211ac14089f505d20bfc45c895f1572112c067884708a2224405387230eba014c49784bb0a4e201c10d88df09a2017c29c88ef10aa195c40a881b0f7101b60ab82790d561abc24c822a80cf006c209841113d203bc4f582a3018221f417f88b912be0bec0a68891014e1c8c146875d058e02142398067112e134429c81570cae08ac15284bf14a5019e4f4887d13d603040a680a712be09d443582a9102a205c35b40638036104c208895f13d2208c03a825f1121)))) (q (q (ReplayFast.packedGroup 6 0x7c4a980f5052d044e00d8041051206d41ea80b8808b27bc0218113186e0ac42838be917fa2d8430087a505c201143cd8d970036379c68e804105121ab41a68dfb1ab200940d180aa807b27bc00d89f511720104144819100ba1dac1f884650d7600f40e581b102aa061415c86bd059215a450841bf93de006c4f68289036205540c280cb0a8506f65b080468303044c61b8bfd030215540608560837735b4451877e830f061c05040ab8f4e18fc18e80aa82cb1c9408e412983960a9c1d6837d079604a2046cac51bce29cc08c838302ca02320dccd59010506d60408121036906de43f887d0ad506d63f488890f0221fc47941b387fe02041aa89eb00820a244f8817b012a03d44a941b193da055456e409b813627ca0d7ca73028204a20d6c843023504a608a812883570d6c2cd41a9919e0ad20d2c4c3088906865118689037d04a64d58128833b116424a419b941217c463b8039104d06561ed8a90832727ac5bb87c5062d0646523847d13e10626020828903060ba422a8718826f27b41448153031103d609b85e301e90636344828913d905ee43f83d5012900ce01980bd07bd05e64f682890306010422a847680f302ec00a807882df13a4238828081ef03dc4f441338266006a06bc21d01ad011e023820882db05ec4f6404b8a3e012a067ca51019d05661258032803b065c00e414f95a627ca0a2c2db13dd026610580988237046c4f9400b8416002c3aa4143840e053a022c113008900ce019801a827b141c01f8594825b03040e841298cf604a41da812d077104d602d869e80872ff40898c3705a500260048042825b050c005812c825f002c0a240a9801602a2055c00b01550236005808c80eb002c03a40838016020a03ec00b00f904a6005813c823b002c14541198016093a068c00b03b5009e00580268193002c36840b18016246204cc00b1095021e005892e80d7002c20a403b809224ea005c00b1182265c4fa803b12be252c346895113e226cc094849b0f26176c47a889280771fd44cb88c10076263c4d989f080d31384147403b93e227bc00587f5026a27cc01c812f18f2230400d8d09006a01ac10689ed00822fa40ab8d5901ce30dc043803b13ba27ac5ba82f711ae09245fe80f701a22aac26c80550b020e840c38099042611d42fe8377146625c40348489064102666cb8de71bf634743d382430c7e045402c8725143a06bc4b88d6d023901ae4cb800b1182006c4fa89f1136604a4374809913da010400588c1132e34246ac89f101ce30dc5fe89ef0fea04d44f989b3025208340438b7501a200e463c81690dd202645f48aab00aa061c4fa89dd13da006c01a84d9025e27ac00e8d9704f6379c2c089711a3a35b403987a70706181c392863f1aea01ac2608dfb01160c9a035c00b1182265c4f887f5026a27cc09789b3025208344f7808713d6219400d89f501ce02c446b80f7006e1ba404c89dd04f611d42fe8403135e0b241ad83ff120e0204244806b01910266460895f01321dd207bc27b00fe02ec07b40b190fe1fd400589f500360f5443340878036007408d400b801627c43fa81348017255c4f789f3025e05644f5816f08d634741f98d59016237ec2fa8113041604640168835017e02ec28e81970f9e0a6c6b681ff1b2e00e463c8b75186e312c466844b13ea342436e808707ba05b42c08127089a2f9c6f3823f075209244cb873902ea235c504810d16c21e9c31f8bfd071209fc0e3800a82df1fd44f9812f10c902c605889f2823305644f5811913e505660ac89ef0bea05bc024840e82df27a40168033066105664f6864902f227c2073c009008502c64f780b113d6033457289e9005a21f43c040b193de082c20385f50226065c2338119005a131c13d89f50dba05b417488dd059e039c3da87cf0c3611342af8393097602443a982c502b20ebc040806b016104660668970810f05bc2fa820b13da021c0c684a908aa02ec08c891d13dd05be3fa813513e1048e02f827281bb1e9c09140c382de27cc06689f70fea05bc4f980dd031a03344fb89f1136613dc0618a27118216b20b7c9ef02de27dc27880dd0322004c00a824113e906460b789f701ba0bf4235851d060e27d20c5c1010c4a03da0b7c16f13e105ee14481830a4619420b7c7f50269037601680dd006703342788032826b265c4d9813482db11ac1b240cb92be032a0b5c14d0a91059e35f81e482b735d46258264807300e44f7415187560e94500855f08e22502084c10908f500e601c87a513da054436388b918220f940ad89ad0d1a1a1434a89771172257c29c82a910ce21cc2ef406393d604840314151819a27dc460848d13e1046e13d826e8073065c3d289ed1822303c0fa81f902a200e43fc87f50fd227dc016820b117201243e78835039a02fc05d87a3109612fc25e8175044209ac1f1835f071503f61f183ee807300e401680fd019a14c207ec039117200b44fa89e9032e1e944f6846b05d227c44dd80fd113a23da07ec9eb053201741f888bf02cd00e64f881510072033407e403982a21e944f6816b023600e446089f682d705ac460811a82d727dc10580491069046e3d289ed1822303c08d80b713d600e44fb85a110ca219c08f889f03662644282411b82a21e944f6811b0416012441a4039804a02ec05f846b02a2065c3d289ed08ae) (q (ReplayFast.packedGroup 6 0x684289897712ea1aec6848111075a01141738d9711122d8430082e101c602ac433811f10f6312c2bd819a808b00bc00380090066069c126400188ea00cc000805a802727b4009817d0265004e4f680070006002423a8013003627b40aa80cb0a85004e1ff8033008a0644001800708ea013c126847500360bf4199837b038610e415d400d8682006c001800d13da010400389f100121a3c348802f0066016c00080c70e0a002401783ff0d1e1a44154801b00820a240a981a1119e1aec009831307aa21fc161889480b700241ff800711bd000602f805b00ba00040e1404f857a04fc06a404595da072a01ec01b07aa21fc435403387e606ac30c401395e6035457d8122801b27b40208475044e031a003c00300360a440068475079a080c3448691000e27bc1828303018d00361488013001a27ba009c9ed11721242006c04500660a440c8846f1bf622e42488d59007a0a4400d8033001a03c41a0801b00820024017824d07fe01bc161810a801b22e41488009002600342ce88cf056a253a01ecb6101ce006c6f38043186e0ac42838be91a3a04446848bfd0f4a01041448d970b02002430082e101c62834539802b022a034439280590c7e1e9c0c9805503461aa44ee817f007a022c5ba877f062e35b45c5817b031501160198d970522160468e819101ce30dc004801b1ab2013c02280ed01e62e245b08405055e27bc23787a51bf622e45fe8d09022212442dd8be90a0e18046f382e101c62834539802b022a034439280590c7e1e9c18b803d16e9013e14889ed11721242022c08513de004e14889f1001222e40068491119e253c3478691056a0aa400940338522002400d83d505ce27bc45c849113da00344a84013850a00f44f5400d8036010438280cb079e0caa001c19101ce002400d81d5042201fc00183d505ce00a44f68289011e003414881a91299003601489ed0036000c1ea819101ce01fc02080bd0512040405a8015001a004c019821113e2011400d83d513da0104080809705ce00243b7810703160f9c2c8805f037e161a022c2e713d60fb40818105008a019425d809c808b0b9c1f68159024a0d2c27388068007000c4f6802992be25ea001cd970322039c00d8d1d186e00240208de7008a27ac5ba8089055e01e45b080291186024c12686ed10fe342408883f3113a2fa436d8d6d0492312c354804f00c2141c39c85a309be052c6fd896b0f4e144c0df8002805301e45b0819101ce30dc0228b7501120abc4f889eb0ede006c144807f1bce01040ea8013001a160468e82b5010207241a0824d05220fcc44f889d112e35b420180290026064400689eb113a100c1f981d5056a006c020800901ee01a41ed88b90a8627bc3ba870502de27740bf892d07fe02cc4e78287015e16f40d282c3015a036c25d8108805331dc216807d098e0b3c2d1879113f6154c04b80ff00be00a46258d59056616441e381710d6618cc2008637068a2fa41ce824909be00fc39c814b0106239c45c8543022e27bc4848705107a1e840ae809f082e18aa03ec24d113a35b40c880e7186e02241578de71b2e3474004801b1bf6144c45c89ef17fa342408887750f4a05a45f481bf0a0e2aac26f82e1033e28343d3800380fa000c094408183aa0ad44f8808080f321f4049819101ce01145ba8bfd02d230dc4f787a513d627c445c86ed17d22aac1708089055e141c071801b1a123474088851306e6003400984030ede379c0ea8009056a02040e4824d0682252c0df82910e0a01e402f85670aa60b0c16780b31bf6068c03e4093828e044a03cc00d00360acc2f485e10eca164404b8078810327bc45c801b0dbe16fc0ab80cb0a85011600d876b032100be00d8689031a27b451181b0805702844f1818e801300244f6895f12f500865f3885913da0e142dd8b6100720bea004c19113ea006c010804105120f5405c89eb13de006c4fa80210f4a0a240208d5913e20f9c1b88d1d003627d468480350b0219940668c77001230dc1ea80b916ea0224157879b003e00640c28d6d09c605046fd88b917fa1bb40b48be90a0e2aac6f384df05c2068c50681730f4e06ec31f86071aea2b2406840218036002441c8c3713ea342401a879b003e00646cb81911172024c68e85810cca00bc5ba8089055e008404a8d6d012214d437684e317d237ec124850713de2ff43d28aab1bce0b8453c8a0d06fa04540688725037635645394021801230dc0178b7501120abc00d89f51a1200d42c08d1d0cca22e414481911b2e020402087d70f36008400f887f10fa03d407c8b610d5200ac2838de71ab2137c376896b17d229cc1ca8351028a04543d3863f008a254c4f8404580b21c942898d6d0f3604744b48d751ab218fa017c01b13ea0a240408041036e00bc3478691141d00be00d809313de00bc4fa828913e2020402081b70e6e011436f8112808b27d400d8191012627c42898d09006a160468e866511721cdc1b187650dc21dd412680450c1e17a415941138272283a017c0b7005d024e4fa801b0012064441c8d090f3627ac04981210226312c0e387f9038a30dc5bb8089055e0e746b68191003600d46fd851313de2ff468e893902d21604354873909be28246f381b8838f27d400d8289010201044f581b710cd07161f884e280670dec01981c2830b006c040817b0042) (ReplayFast.packedGroup 6 0xffc68480350a26003c2c0803918f2010c5fe80e7186e27ac5ba841902d2141c26f803100261dfc6fd872508de13ac08e8aed0066017c4b481cb1aea001431f87a713e20154305898116c1004e6f3800d1b2e136450681ae801f0b944f9800309e6006c4f7801513d631e400680e7186e010c5fe80390416009c2fb85bb0a0e137c2c0827b1ab2379c6cb88b9003a09dc23c8c4b001e37ec00983e51a12347409e80310d1a1a14506802b0552045443380d110fa1c945b0816b00b1004e4f98003004e0b94279801b13de00544f588b9003a09dc105827b08f2003c6fd8b7518f2039c61b804317fa00e42fb85bb0a0e137c01f85811ab22774008808b0776144c6f3800d1b2e3424009400f93de13cc45c801d05ca006c01b84e109d211bc16784c7007627b44ee800f0982108424f804b03be072c4f68a4f13de0034126809106921f1c0e6815108b20b8a007c9ed008227bc01b827b041600340078475080601fc06480af07b60f8c36d810106e6037c3c8403b91720b9400d89ef12be26b41f2890d11f21a3434285390552055c3f2821300e21dd2013c2e513e6000c279801b13de00dc2c0820b0176147c45c80271bf611bc35f816102861c1c0b38157007627b2013c9f3000613cc63c800d01ce30dc0218bfd003602dc5ba8169027a27ac126889d1ada347412e802713e6000c27988b90a2631e400680e7186e010c5fe8b7502d2141c26f89eb049a22746b682030036379c4f78d9707ca342403a868d11aa2d84625814c804f27cc00184f31172144c63c800d01ce30dc0218bfd02d2141c26f803f003609ec6ac8de713de2774008808b0105000e02289f3041627bc41a80bf0176000c23786bf004e01ac09782cf098e210c45c81610b9a27b421481570077257c4938538800731e400680e7186e010c5fe804513e6082c4f78835016e2dd40b4850709be00fc2c089eb017e02ec6ac80391bce365c6fd85131172000c6b6816f007601340cb86dd0a3a0ba40ff83dd010e2ae422589ed17ce12ec0ba844d01822aac2938ab1075201541dd8141022a19ec02789ef02de231c36e80fd05d202fc05d80e10ff6186c1bf83810131013e5b08267074629cc3bf8725015225a46ba8d1d014d013663c800d01ce30dc0218bfd008a27cc10589ef106a02dc5ba81690a0e137c01f804f0776000c6b68dfb0b0227ac6ac8d97189601446c08d83075a214c029804513e6082c4f788350b02000c6b6804f00a236046c183b10dca0eb43cd8c4b02de37ec05b827b18f203a4070805b02fe01a4026806f03f606740e0405b801a039c61b804317fa2dd40b4850709be00fc1dd8d591b2e2f9c5558d1d0119014e0868b610c163474046405198f200340738c3700862ff44f9820b13de20d405b8b7502d2141c26f803f0a2637ec6ac8de71a3a020a027c04513e60034073820b13de20d40018d6d1bf631e461b804317fa02dc5ba81690a0e137c6ac8d9718961ce45048131027a0464018403b808a27cc073820b13de20d4001816f1ada37ec5fe80b716ea05a42c0803918f230dc23584631442013c0bf8069008201341d48c4b0e7200ec06b8a0916c220e44b2824501ca28dc07080fd032a04ea027c9ef13e60034073820b106a11ac63c8c3700862ff405b8b7502d2141c26f803f1ab200e46cb8be7155601541dd8c4b1a3a023201dc5131bf631e400680e7186e010c5fe89f3041627bc41a80b716ea05a428384df007e35646f38d1d0105000e2898dfb18f200340738c3700862ff402289f3041627bc41a80b716ea05a428384df007e16044f58d590072379c2be837316c2342426c800301ce30dc0218c7917fa01144f9820b13de20d405b8b7502d200fc28384df09b2144c6fd8581017e02ec6ac8de718960534187803a80072f9c001860108d6015401d4003801a039c61b804318f22ff402289f3041627bc41a80b716ea05a401f850709be27ac68484d906e62d8444e857d0a2637ec2c080bf1ab200e46f389ed17ce180402a803b032e0ba400187cf029e27c414e807b02c60c640bb812c808b27cc10589ef001a27a4016801b10fa065c23582e9008a192414c805d059625744f682ad051a014407788b913e20fcc112889b0c4e26ec0cc8914808b003401689e906e627aa018cd1d006100ee0068d971a3a02aa018c9f51a1203aa017c3c71ada00346cb8074805327b435d816c802f30dc02a8072802b27cc105876b035900465fe816913da2fa400840139a3a02aa006c0cd13e600340004009989630dc0298008802327bc5fe87a500d900364f780cd13e6030c02489ec801706f42aa400996ea27ac2aa80d304cd001e6b680070f4e262c018864314e9001e61b805501b9000e00a8011002e2af420882ef002e004400a86dd057a028c052846b0006082c4f989f1041a00ec03b804911ba08644f6864b09e2026c0d889eb036a072a001c003009227cc2798ae50132065c00589f10dfa27ac0ff87cf097605242e1831f061a0c6c09586770a560f8c1a9400388d60af420882ef13da192c49d84550aba0104183815509e6072c4f981b513d606cc0bd832a800327d44f7802900862ff4003800313e2039c61b80090562141c00680130d1e1a4401780010d1e1a4415489ed0322039c00d8de70f4a01041448be90b0234744f88c37001213040a98dfb1ab2))) (q (q (ReplayFast.packedGroup 5 0xdcc5b080d701ce30dc39c833b00323132004c0050afa27cc00184f313de003400d8d1d022234240608513001e160463c80e7186e010c00b850709be13842748d591bce2ff46cb80ab0f4e37ec31f846f000e262c00982cf14ea27ac5ba861b06e62d8400f89f3000613cc002800d1ab216044f78d091a3a1e9c31f8d970a26006c088857d18f2039c61b8043002e141c26f8007002627ac1b98b61113a262c53a800f1bce02ac6fd846f15da002441c89f3000613cc63c80e7186e27c400a800b1412312c39c400b98f2039c61b804313e6000c27989f1002a141c26f80050afa006c68e81111a12144c2c08d590f4e18fc00388390fae00144f9800309e627bc0068d091a3a03042c0801b1ab231e45fe80e7186e365c4c5801300c629d41b98c4b001500263f48bfd0176097412a803d001227bc23780410a8a130451985fc803f00745f3817f04ee27c462581631562011c2aa824501ca236451b89c1033a0dac241401d93e600e463c8bfd01ce30dc06c89f10033058c558401793e6082c01c8bfd13de16ec0b485f7016e2dd200ac01b17fa27bc01082ed02d1001e6848de7001a365c018818700b204540b2400593e6000c279801b001a342468e81110a2616046ac8c791bce010c5fe80e7186e365c6b6801316ea05a428384df006228340158115000a006400f879b107206ec392811d02b625a2002cc7901ce30dc0218bfd00262dd40b4850709be27cc00184f313de006c45c8d1d022234244af80371bce001400b800d01ce00144b28c79186e010c5fe801316ea05a428384df1ada27cc00184f30036342468e81110a26379c6cb801d000e0a44073800512ca2ff40098b7502d231e461b8dfb11ce00545048c4b0e71007603a8a0918961ce200bc29f12da075400b80e712ca2ff40b48c79186e28246258738802f00bc6fd846f02be00544938166802b003c4f9800309e622e400682cf0c3627bc0af80e712ca008c6f38d970036347408885811a1231e461b804317fa004c5ba81690a0e137c5068d59006200ac08a89eb1ada030428984e109d201cc3d387250c7e04746ba898b12d229d46c08d830aaa214c35883b1021a07bc0f08c4b052a011c40381f716c1001e6f3800d1b2e27cc00184f313de006c68e81110b02342463c80e7186e010c5fe801316ea05a428384df141a3564018802b022a144c01c817f17ce2aac02a80170e4a04746258006802727cc00184f31172006c10589ef023600541f881d3053d00164f9800309e622e4007801b041627bc1ff8005023601744c6829e800b379c0068d9713e6000c27989ef003634740888d591ada03044458141022a) (ReplayFast.packedGroup 4 0xa2403b8d6d11ba192c0d881370fa20ba420888a31bf61f045ba80111ab2144c6f3800d1b2e000c4f7800100920ac402180e7186e04f468e850709be2b1406281150cf616042a6877f0e4a02a44b48d750c7e1e9c6844005800600b4012800113de27d409a8003000200b44fa86dd000a104c4f7820b04f6065c0128271053614742018779016201244f6817907b60622002c9ef0006000446e89f4800727d400680e7186e010c63c89f3000613cc00d8017007e141c26f827b1ab2379c4f78d970b0200144f689dd02fe142c4f58b7500220eec0038b6106e635b468e831d158a00ac08a85131172022c3bf8725023a25a46ba83c4800f31e400680e7186e010c4f9800309e6006c00b850709be00fc00289ef13da142c5ba8011077605fc4ee858104f635646f38d970a2622e4004851318f200340738c37008627cc00184f30036005c28384df007e00144f789ed0a162dd400883bb13d62fa42c08d590072365c2be8d091a3a1e9c31f8007131629d400e8c4b030100266b6808b0282045400489ef13e6000c279801b13da142c5ba89eb13ba2fa401c8c7901ce08e420c8c4b030100261d18a730efe1c9408e89691aea3474053400593e6000c279801b002e00e463c8bfd13de00340738c3701820014004805500ce2f9c28589eb16ea)) (q (ReplayFast.packedGroup 3 0x4dc2b74005812200346cb80071a3a34240018001000a13cc63b80e7186e010c00482b10a0e137c56289f50b021e9c03987251bce00fc1dd8d6d09ba27bc4f6818309ca00b414481b108aa12e41be811505d211ac093802901f6138c0068de71b2e37ec289867b015225a46ba8d590c7d00260018001009227ba003c005000600044f780070012000c00089ef030600142798c7714be00b40738c370ed627d402b800b000627bc024800080170ac43258137019e15bc201873b047e0c8c5044009809227b2003c003000213cc63b89ef01ce30dc5ba8049002100164fa800518ee039c61b800313de0004024802d13da) (ReplayFast.packedGroup 1 0x4f889cd000627bc006800108d60014003800d000a0fc44fc89ea800f27e44f5805d021e27d40068003000200144fc89eb13de01243f4888913d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a008205400000040000400000000000010009080000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a008205400000040000400000000000010009080000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008205400000040000400000000000010009080000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 79, 84, 87, 100, 154, 174, 202, 204, 206, 213, 219, 229, 231, 235, 250] 0x40008a008205400000040000400000000000010009080000060000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
