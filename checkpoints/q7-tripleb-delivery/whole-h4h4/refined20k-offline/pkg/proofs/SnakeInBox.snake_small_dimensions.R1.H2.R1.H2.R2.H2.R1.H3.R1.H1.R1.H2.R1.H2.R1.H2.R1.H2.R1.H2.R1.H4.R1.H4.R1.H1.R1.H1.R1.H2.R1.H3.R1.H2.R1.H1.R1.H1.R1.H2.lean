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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27cc1348a4504c910ae4f686b902ce1ada212c65b038505a623c8168883727bc235838e883339a40f18e6a882f184c4f5441591062284434440b8dda1bac0d844098bda27a2201c9e90ea217b2200c689129d0ffe4f9876707fb082c133426584ca27ca1fdc6e313ed0fe60f184da84df27cc14c826e87ef09bc4f943e1896227da1e2c9e9110617b21e1c2eb05ca06ba177c2f505dd0efe4ce8984877b19bc0d843bb93e609ec105826a872f074432a86850c9d0e461378a4904d10e3e0ee89ee8713235446b81b0870b17c44f44373908e0dca1bdc37b06fa06ba1c1c19d10520dce42481c286a717d44f442ef85de06ba1a2c121024606ca19fc7eb0fde06c219ec4ad06770de41bb81ae833b20940ce882886731fa4435433786aa0d6c0d943359d163a6a153c2a7198d0cce1538cc486630a9c661432f854e3302196c2a7197d08161028bd6865708145ea4329840a2f4a193c20517a10c7e1028bce849f093c5e4431b849e2f1a182c24f17890c0e1278bc285db093c5e0425984b22eaa171c25917510b8612c8ba685bf09645d242dd84b22e8a16dc00b1735095612a8b4885b309545a342d784aa2d1216ac2551685088e1118b288497092c58c42d384962c5a126c24d1615087e1268b0884332bec10c821f15d90b1e10c8ae8857f278c33142bd93ce15ba15cc9e70ad50ade4f1855e810f278404342b587e2044a159c373035d0ac61678346855f1e5c49188ea855b072c2cf87f70b25045e08b89ea855333741688cde854f32ec0008cbc854b1f7c3f18a02854707644f7416393ca08d40b1427f80ba27ba13bcb210b562c8a130c5c513e109665cf81d11741093e5de8bbf046b19c44f84229975a28e45d7422197b22f6c10ec19913dd08165e581d51799080e5c58b8916be28cc5b0400b969a002c1298255170a080c59c8b4916b2002c12a8223170a080c5c38b6d16de2d7c5b08b55168e096459b420396ee2dd45978a291661002e130827704aa2d2c1298b3d049e2cb41258b1f046a081410e82210452080c0058e991d2e2aba005c00b1579080e1018aca845308a456a422184422b8a10ec21d15e508161028b02846b08d45884277969a2d72130c25504a6088c5b88b7316be2d845a68b5916922cec12ccb2916422894591421984322b5c0e28ad88433086456d4255967e074c5a042538446093c595422384a60954111821f04322bf457f8af715d62bb45738adb01da2b6212ac24d1619094e1258b1a849f093c1268235161d093e1258b1c849b2c140018b0684972c4c0e58b14846b08141118b00840b08741028af0843b088410e8ae0844308a41108ad2845308a411a8e971d2a2ab211ac00b157508a61018ac88447081410f8aee840b08741028ade843b088410e8ad0844308841118e951d262aaa111c00b157108861018ac6843f081410c8adc840b08741028ace843b087410f8e931d222aa210fc00b156d08761018ac4843308145668219043a3a3c7468aa4843b002c559421984062b02102c20504323a447478aa68433002c55a42059586080e4f28abe8017278455840098012299c00541f18012299400541e38012298c00541db8012298400541d78012296c00540078012292c0054005800a284c00341d5800a284400341d3800a283c0034003800a283400340018002282c00141d18002282400141cb8002281c00141c58002281400141c393ce278c4ff41b393ca27844fe41b193c6279c4fd41af93c227944fc41ad93a6002a0d5c9d1001506a64e0800a834f25f400541a5915e002a0d1c8ad001506863dc8006833f1edc003419d8f66001a0bdc7b1000d05e63d7800682ef1eb400341758f56001a0b9c781000505c63bd800a82df19fc003416d8cf6001a0b5c679000d059e33b800682cb19d4003415b8c9a000a0acc64b0005053632480028297191c00141498c8a000a0a3c643000505162ec80068287175c00341398baa001a09ac5d3000d04ce2e88006825f173c003412b8b9a001a08fc5cb000d04462e48006821f163c001410d8b16001a085c587000d04262c28006820f160400341058afe001a081c57b000d03ce2bc800681e314e400140ef8a6a000a076c533000503ae00385310009039e003852f00090396003852d0009038e003852b0009037e00385290009037600385270009036e00185250001036600185230001035e001852100010356001851f0001034e001851d000102c6001851b000102be2868008815b141400440ab89a60022054c4cf0011029e1fe8008814b0b7400240a385b60012050c2d90009027e16b8004813b0b54002409b85a6001204cc2b70001022e15a800081070ac40004077855a000203ac2a9001101ce153800880e30a94004406d82f20012035c177000901a60ba800480cf05cc002406582e20012031c14d000101860a4800080a702bc002404f815a0012026c0a90009012e05380048093028c002404781420012022c09f000900f604e8004806701dc000403180ea0002017c06d000900b6032800480530184002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xffe1ff8e4a8a13142471f84ff1c6914261ff8e4889db13b471e84ff1c6513b61ff8e4686670ccc2808dc68667111c6ea4331866214046e24331888e374a197c32f0a023702197c4471b9d0ca6194832f055233a2197c50319ed0ca667d8d04864f0c9c19482a919cd0ca62818cf4864f33ec6814305860a0c9c1548ce4864f140c679430599f63402181c303060a0aa467143058a0633c2181ccfb19fd0a9e15383030a3e32aa181c50519710b7e19982df0a3e32a216fc505196d0b5619882d50a3e329a16ac50519690b4e19782d30a3e3292169c50519650b1e1638329049a2ed418242c784422f8213bc277064e0c0c16f8bb284ef08845ef421f85aa13b413b82d3043e0b1c28445558aaa010c4f445999b5a21fc6d5433d93ee131c19e459393e6063428644db839616642c94079839601fc03c44d58002136a258c1c509a911760e8845c891712c44fb4489923e24842458488829f07440c88161029d165e0e58592855b1b5c15645958746289c1ce426b93d217bc5378352837727cc2328a3f04d506e64f681b9146e06ea25ac4b513ed12b625689f6896f12dc4fb45918e0e27c22c7c70313e1163638289f08b171c044f845898d7e27b22c3c0010f11078e0f189c48a0f00143dd41f183e2141a07dc0fb13d116162f689e88b0717bc4f445818e7a27ca2bfc73913e515f60e985da8577000415d457b83a2053a202c1d7080915e60ea86808aeb072c03c40ff81fe27a207bc0f713d103e607c89e881fb03f44f4456f838a00aa0efc1df13dd06fe0df89ec8adb06e44f6406f800601ba0dac1b513d915ae0dd89ec837b06f44f6456183a2193a155c0070555157e0f889ce801300244ea455d930627da2adc98d13ed15664c489f68a7f26144fb4115822a27aa089c11313d512be25789f684db09b44f94391872227ca29ec61713d514ee0e585928a73186c4f545378c2627aa29ac61913d514ce30a89ea8a231cec4f942e18e6e27ca16bc0090a21010e021855913d9093617082d717262e545c58b89040614cc16b8b9304062e245c58b950c4a2ddc5bd8b65169a0932299c9e902522dd45bd8b65169a093216bc2d70a6614d416b8b4d049a2d9c5a782d509da09dc169821f0a120b1c5728a1915cd14d616b8b6116ca2d34126453396be2d945a6824c836f06dc4f6453185f20bfc0d7452f8196031c0d7408793d216ac0434119823227aa284c50915f113ee27d8e5e8a5b13ec72e42d785ae2e0213bc277164913b62768b328a5738e44bc8e3a8a5334c41ae8d328a4f318438a8c628a4b36044258d828a47318438d8c628a430bec433451f99420a7464f451d8dfe27c207ac9e901ee28ac07a451b819a13d413841e183c227ba28cc9e901fe285c07d451793e6063413c826c8a2b11ac0c1844a8a27152c3e7450f8d0a1a340d842a1938e158214ec29d0a1e0a844f7450f8eea27aa14ec9f3053a27c43bc89ea8a1b27cc140846484cf27cc14082670427085410981ae8a17170c309442d885a27da16dc18d08c909664f68157051206da129c68f0d2206c2127c1c50a7d055e0ab866113d908a63fb87f3036104764f58117144e0472111cd3106da34ca102c86915262192005c2290a160814127824b177609640058b4d04462d5416d820316d1002e16d820304a62db45c1800b1739142e1108be484532fe45fb850b17ce08a45f4450b84962edc18d832b05c708845f1424b85c6142c16b8b830496094c5b7450b97320b5c5bf8b7516ee2e5c5c58a3517110b5e1258b6b169a093610c8b50849708641118b5684330b5c285850d0496093428482188a1b09dc593450b89da2cd2284c9ef15ee017c57a4505995a001c657450399d6001467645019b760fcc6de44ff9c6225c471744fb9cb612fc72c42d99cf607c473e42559d060024742425384462d6c12a84ed04a62ce2111c2d909f609dc11144fb89da2cda13bcb2104ee27a40428b2284432f6411089f30d262f6a27cc15f03ca0782028c9ef03d201441c7424598c2091463144ed965e025c59841dd97122e2c320863b0385076644185490f9d01964f781d900ca077226dc2c905f20aea26cc9f70fea12c226bc88b110e280a26ac5470a7d134e4758a8b11d913466c088551b050ace1b782b2896712cc4fb409f8732027c1cf44cf918623140d844cd8d7227b210ec21d0d1627ca25fc99b097e27da265c9eb0c2a0444264c61f038512c64cb88bb131912ae3aa828d13d9129e2268451140112962f989e8894327b40c1849d93da05540f281bc893702ec05f81ae8933104c20881ae892f113c2298a0089270fcc1a8448f8fba1f9c0e1448d90522a2c415411193d618540888612891718f431f8a0289132494490891f1246070c31b86391405120e70789271c2112064298857038511fe1168a23046111f64f9829908f705fc1c8447993de10cc235841b068e076404e8065036505ce0b9886688ef1c7438b8a0288eb27cc3b786e30e7911b646888cf0361119e60a8c2a8237046c4f5410f821e052c0d8417382e61f3a232c26713e5117e31086c30efd117632b864e87ff390c0ed8e4484c31d441ff4097812e09844f544579aaa35a2223cdc903ae372a218ce650861110620384ac886f1c244f8443388d60d2a20cc4191cdd10c620c8e6c885f248448f8a02885b12dc52384ac84d3)) (q (ReplayFast.packedGroup 6 0x234c6ec42d9975a055c5d7421f843e1c2c4f4855705b11e1e44989e88f0b39e412a4783849a092a3c0c5bd0a751dfe42b882287bf0f7c1e646b393e602dc359439d812e170c1ce477d936623344c7477b87e622741d14779971604a45c4472b8e5624623bac2cf07ce0e8a1cbc1b108da19bc1cb46eb90f21baa3b9c0590eb11dc6460898e8eb300d42b747558a7a040c29b4651838619443cb81a10fa91d3e4f4861f0a9e1a8c53685828e9318843118a028d471a8c4f4473f93d618742db85388e7b29bc416473b93d618742db853c8b2f16f42cb473993e6065c398c29904d105ee3e8817b0f9d1cbe01c856e80f7024403d472b82f22442393c62714051c761b181b28e331e2c2c347159c0638520fbcc0f03ee3042386cc610e3e318a13bcd751b1508662de851c84070864101827686130c1c18481b68e170b64021821e8e13344469246c5981e1b146084707981e07b460847059b020ecc6c147039bde380a380c72303851bfe04b851c8dfb30dc61f46fb98c21c8c63144819b0212046c146f792ca252a09ac82d026a209237ac79b12ba05b2377c78f0b0d1bae3ce81088dbb0bf417b81ae8db7081c10481ae8daf00040d746cb8f2a1f540cf882c8d87197449288e48d8327c43878692827b00ec0d9413797162e2409b813d03651afe4f5829902251af66bc8d8e80f701ec2ba46bb99921e74665463980b618e235cc50f12951ade7038e188d6b183c28084190b9e0b8c218832a8d6727cc140847c8d631c440e146ad853628022a8cc3f18a905b6473816d11dd04362a887d1021a13320b7c545049d05960b781650b211aa64ae86a78f3604263e781090fa91a8e2a7861f09491a864ae88b90d3116e64f5861d0b7214f234fc79b1352209234ec55312de1f3a34dc9e90b521d7c2c245a393d218742d183848d33191432846498c9227c2060c0bd018206ba349c66d0b2105064ab8950827f050409f8a008d170b8453d85808d0f27a424486450a9a09aa341ca03085e25a4475468187d602e41e6467f8d621a9c269467d8d0e1a0c0d8467b8b6e1c642c546798a96093a33bc15302c215ea33ac17d0af519ce2cf89a90cc519c64f4874b0c3a168c44183848c5b14bc3164139823e04e429e466b93521e6c474445d8d061172331c79b0c2519864f485a50c3a0e1232ac9e910fa169430e87510709194647788ed0f2e19740e1464f90ea2204217464d917a22fc0d8464b8f22161a324c5b70e22163621b8a790b19191e1478a008c8b248c49281c28b5716ac4f4464393da07a4320c03f037118fe344895f12a518f617880c10c2d18e601a80c1030215ba31bc76f13e10a4e14082930b0118d6207840d035d06d60da8a3b036d18be0f281e9036518b61f583cc8c3727b41448153036d18664fb8997118214fa30bc037033615ba30acd911aea35646b0461390f22092308cdeb1c0917566f58dfe865f37746d8832e8b97361c6cd45c99aba35da2e3cd5d1ae1171669b8d4c85530aa469045bf9a1a3482282cd0d1a4d140e28285028b77319c63e45b5863e31422d8cc3b18a116be61d8c5685db0bb4615402b8056301a2d6cbed180d16860158c008b372fb4600451f865a172c6ce432d860617246c443038606171c6b94303860617146af430385a616fc6a742d385a616ec69c42d38552147c69142a985520b4c181832d19a10aa61548d0e85a715dc16985b5192915de2b985b118fd15ce2b285af18d1159618f85ad18a50c7e18f85a118790c7e176859b18590bb6110831f182d088601582ed180500ae16e822117dd003e007800d038a01641e1802a88bf1d74003845e89ff0fcc45244fd9152159227dc97b0aed0cd64e48572849313f412442198432175213bc21916f609dc27f8b9085bb086416e833516f90ffe1ff84fa8b9b173427d45d187fe1742307c5cd0ba118367068e1e8c17382c70f46099c1a3872303ce0b1c3918166f28df88c0337946fb45fb9b4e0cca2fccd7d1b2917d66bf8d928be735f46c945f19aaa35aa2f6cd2d1a85178e6968d448bc334bc6a245df86523462153cc89054d177664582a68bb7317c63a45d99866311a005c00b1845175e0058c208bab2dec16e42198baa08645a945d5969e2d9a12ace7304a90cae7388254863739cc73b42e39ce239da125c24b18150b1e1258c088017092c0058c0c849b0b1c5f8424b8baa0b8c195831b049a092c5dc45d5858e2fd22e9c2c717e5095673a82548833399c20c44fb9cae13ea2e8ce5509f514b6729852c8b9f394429643ff9c5a0ffa2e6ce2b07fd142671485088a03389c28444ed9c4613b2199cdb906650cc66db8330888f36d422385011b85111e2238dd08b9736142e4cd6f0b8f356c2e2cd4b0b7f34d42ddcd1f0a3f0aa4685432999b20ca2193ccd7064d0c1666983048a07333c18142a9865a147c2818ccd05523382281c50319dd147e67d8cfc854f327415342df99360b7a16acc9705a9141664982d2865b16d419685051922147c65145058a0a32c22dacc7b0b6331942d7cc4f0b5b30e42d0cc290b37304c18fcbff05db08845f542dd971e09da110c4ff04420c7c1768bb1171a0b72110c22117b913fe5bc8335969e2d8a10fcae7043d0b66572821e84ab0cd412a82d91d01095612a8e88866b0cd427f82d91cfd13fe12a8e8687ff0ffc72084ff1c6d) (q (ReplayFast.packedGroup 6 0x18762d2861d09491ede4cb86450f7616ac32d87b693431fd42ad499b93e6033439c49958a1e12c24c9cc61047e318a4c8c4bf0455262e4f98465145e09b22adc9970ab526263b782e08d73257c35c45db8bb6312c62c494189e61264256412f8b0604bc2c248ff84f61f6e10582708353239c0d488ea8ab727dc29f8a870ab51f465ba8b4d040518166988d330fc9180647d89f1085e191447f867a8b331664302433386661812182c3330c010b5616a8304858f0b1c60e424b8496307a302c7d10c09147e3e88df4865f111c6c38da086530cbc35d821f05b2147a193c3270d760ca468d4767864e345a23cc3271a29111e22387da866336941984473819e2502148c47313dd0a3614689ed05221d9c4f4402f805e11e249ec0df12791e363cf878c918f0364463498793ee08343f8498587ce0fcc4bf47a381b21e8a388c71113e11dce05a877293071dac31085328cef05f433b461793ee265c45d898485eb0bd430b48c980ae2322444c88913e5086610c89f08d171a2c4f946c78d8e30422d6c5d30b59260614e876f072125fe43e886a8eb710bc244875b070925f64d8855a92f71e6c4ae87ce92f326742ac497393ee12642574969932e27da417c79b135220ba4b3cda3066125660ca894780b615ba4a2c45b03e1250e13e82731401250606881ae82f705ec0e1493d8c8a1974474493b8cb2158249ac9230f4224523d1c0d50fd61e8c463493393ee13d4259492f934e157a1cbc397036124ae1f683cc9253033c2ba439781ae034c3678396867321f419c491f818a03240d7491d8aaa1f3a08dc79b0d3904664f58119143a046a480c5990c0123f652c87f910f2219a464c0b503021d6245ac8b51192280202fc05f13dd23c601e8047045d238e6c588e18fb6367c22348df8ea2232a312c8790a4107e660781f9182104b6096862513d523760268053045d236e4f4838514d2129246cc6e10dbe06c246bc021003e2e2c5c48137025a27a43df89ea91ab1fe443e886691a3268c2af44ab93e612ac465c511150a15fa464cd3106d634ca3c6c64d0f1a161a463c4cf116f1e4c2c348b59a660d9c69848b386ce0dac50045cb8b960cba458c05d13dd22be4fb84af14ae12d242cc9ef032e2162456c9f30ed21d1c2c048ab90fa21c2454c9ed037e286c0de48a58b6e27c2451c0a50365012e115804b046122864f88c4b0a4e226662a8c6a8e7b27a45b0873c89f313e44f743e58f660f9244ac9f301861f02449cc6118c6148c3928a02911731c46258c54911309b45168264910f0d34526834a891726c424540fd8fea03f2386c70d0df6070a43bc9e91106154c2c1486d8fea219643e8866840327b4140856c83ff07fc1008a0090c702cc05a81ae90c30f6c500485d8fa237ca42dc9ed031220d242cc46b05451d363a6896b0abd0f9622684a7024a0f6c1f2840490ab16940e1484d810a184a08ac11314560452425c15711c9212637189b5131d21162ce87930361210e3b7851c90830174219483f90aa078a403c9ef100e00be4f7805508d60d2c017841a8b57265c45d883c810b02142d5483593da115441a483d91d229d4477483b8dc626cc4c7483990ae191441bc003075a06ca41ac041036d20ce42981c290431e8c2c3481f93de077c50e81e09027054c144822a9023220c433480780ba11e21b4c369140120160a8880382ba15ea3fdc117008a044a0cfc7d50212067c0e147f193661572264c61d09911f9e0db80690ad914d64f5853314e214d2093c88310d101ae115806b045d0496092812714011cf610182dd0ef22dd2385c9ef02be07940ef46b583aa070a2fdc73d104d093616c8bfd13de27b45f48707049a301460c452b8a561ad22e6c52b0b9916662cc85fa865f1c2c2cc832e89db14ac27644478b32111a2e9c2d90ba5140e35d8502860b1aec182457385b2087c2b98c82864f1aec19345df8d76177a163c2d9058d1f8e16c824c8057087c16c802a84970b6412542a9843e0b6435d82a88b6b0b6410f85b48acb0b6410f85648607087c35d82d906050b4e10f82d90d760b4c6a645a1843e0b642d0457785b2087c2bb47df843e0b642b98c7c85db0b6410f82ec84430b6410f822085bb0b6410f82dc84070b6410f8202863f0b6410f831f18ad176600585d88c1f14ac30743ff8a560ffa2e8c52b0ba1142629585088a0314ac28046058e161812300c70b0c010cc62cc8330866716646d483328fb71c2c6f047d18e16378a3e5c9e9024600ec07f42cd859a0e623e4c191032a06ba3e3c95512b6280a3e2c3f3113a0b3c1cc47c38f66101450045898ff61ff40d844cd93da162453a84cc875f31841218c62874f0e9c1d78a008f8327cc13d81ba8f7f2e2c3128b888f7b27cc37189f308ea1dbc53d87368f7722ec32288ec8f731e4c47847b78f32070a3dac21f05b22ff417647b386ae0d6450042c5866e0b141a847b1810a209207ec87910cd03e64f480f9144603f22a1c5670a86093a3d7c5291a4a341c68846c7981e1c1c36389ec8f5b34ec69e85291a0e16fa3c2c4190b9e10c43c242198ede1b8410c47ab84a625223d4c9650d711c4638885b70b1d1e9e061827b09ea06ea3d2c3f3068d1e5623584730f1725744a8478385a2124a2ebc79311cd002e16c85d70f162fec3c4878300151e2e163800a8f131c1c5f3470b9bae) (ReplayFast.packedGroup 6 0xd3a56dca7b000a1c322ddcc4b13e22d7c4f489eb16ea2b4c3df87df0b76149c61b4a4d988229320adc85d1c9e056a56cc2d518823204526cc4b114231545264ad799020b5256ac4671882315203ec07d0ae92b4e5af89e913d62dd43df85b482b7381c70c850102b50aee16482ba95a322e43c546b7898612ec259428b80920cda0f8c28b03e115de2bb85028a57181c42e86b70a55146e13c820b0a351cc64f980cd0e612b3e70789271c2124ee6b18d751ab226da17ac66f1275015e02b80b505e92b364d486a09597236434544d589aa06ba369c99d0da5003e01b800e95930dc41ea80c307992b1e14783dd03e12b16106820b05c12b0e43c88708b8b1e6c4ae89a911cd0aa615482d30b8a2b062948d06957f12ec25a4abd8b7e17123c7c78f10412aee08881c2822b04544f549878416261c4f84ab98a9a2ade30f826a8e331e7c38c4ab5833a070a559c37107aa1a02558c20b0afd10ae4f6855312ca10aa30ec2730c392abe14a827304d92ab63cd88228b831b842e04aab88d627ba4e2c37113892aa645c863e954f09e42554aa58f2623ba0b3c1c30c8a059c2694107820e0e1254fc20d0dc6119413c89f2939b1aa435045c18b82273228dc2990a350c4e18981b894b716a452d4a9b8aae2a66446879b0f9d2a5638281b3152336041d68d82951f083c53947ad9a3a344c69287ac951b074c31748379b02360c38288370901165e2ce8596950f1e6c4124a7f82a606ba512c7991449211e423838294fb16943bf406d851a1d440364a7b98c2090c6314a75913a21c2539c1530af529c61b8842c94df074c19b4a2d83a6070a252c8db094a155c0db427584ea27ca4eecd810752360a4edc5490b0909d613a829504d9135619d84d48b9f173c21846e58fd222744bf421f93b61b945a6821e8653276c5a686e506511ed63728b4d0f6914ae516852a8b8b276c2e24573969a1b942b945f193b617c222bc9db08ad00ae5a6802a85532d3437282a88b6b2d3437285b48acb2d3437285648607276c3728b4d13ba0c0a2d0cb4d0b4115de5a686e50aed1f7e5a686e50fbd0bb65a686e505d908865a6822084072d3410144678dca119a18fc6e5169a0c7a2ecc6e50bb1002e372800b1866312220cca2d083110c6516843094db276c6a84a698dca30c2533c6e5185d24a64ed8d528123024403e892894cb0a0c0f381bc94c7094c4a94a61911a155c2c24a5b911a1a7a358c70f0d61294643e886691d300e400747858072032a169c6e513b62d3468e82d282b728b42e8878480db27b40aa88a900da08c20a5c14b02b6239a425c15711d22a744254a4d98da30dc2d84a4b8bd21f3a523c95f0d12252a522c9710ad918664fb87f50c31290611d8a00947f070c51ec56702dd28ee4b8894a9473257c4a74a3792ba23044a54a35897e1e6c4774a33889e27b2518c3ef05ad25e64fb87f512f128b64f88e61137a398a445cc5b11150d4e1c28a6b06a5090e121823f036506160c289ee90531fa443e88288dcb3094613820d841a27cc37289f0865b38546ba8e031b160cb2515c2c9035d28a650f89ec944f21747034a25924623ba43bc7490eba21da511c5bb0a05287e491883c838305540e04a1d87e2017450dc46b05d20d1a50cc46b05f60d1a39ecb4d13d62dd43df822085bb2d3416e873c942f21e4509c22910cd284623c8d28941f25744774239866e08e43d9482790462a4c41342dd85ba080c3df8b76908b21e441645fb8bf6211424645618d1e1582506c917151a2462505c15711cd0b6e4f9827913e6082c16d461d879e187235ac3ad10a61ad2470c2d518d6320235dc06d0365111e4f9820b09ea262a196c8e11bdd0b660448249048d087e4ee844705b21aec10f832d1b410b564ee82d486532774194450393ba140a16fc9dd05bd17764ee85dc854f277415342a993ba0aa2169c9dd05a5228e32e84c88d6b1ad40d9477b85820aea065c0cb00ae15ba019c3f30ef601244514031806200cc1cc4049874601241cc43bf93ee1fd41df46bf93d6017435f4a0984220de404a8078940f14946b646fd98de222c29386fc940b19bc4f848e591ca2a6c4ff46c9981e1b2460841f1897a07c2472c81d103623924ffc81d1036239a488c9111536244a4fecd311a66088c38e49fb8e8a1d4c50149f9800a070a4d3c08102010e0e42a8382908f211c4d349f590f2219a4f3cd31091e34ca4f2c46f00ba0d1a430c3dd10c1278e337856093c3143c12989ed13e627bc13c81ba8da71b4c3be417b93d205ec534866093bf27dc46089a093bb323c1468c8c8497092c5fe8c0493b735243fc8d468c63197c3cd862b91ca2a6c47340a585860e8c052834e845b18ac31881c280eb08ac03a822c93b327b40218289037d00a601481be84d30a7431b826893af170c3aa49d5879a0f5c1e88a00831f063c3b949d391d22a2447649d180ba0fb41a349cf83d6079c50049cd8b3a14ea4e5c95114fa25224e4c4f7032e09c24e3cbe90b5a27b460c8c1b0e0e2fec2cd4865845221924e2c7f910c900264dc8008938726f4263891093831e3c1148586937f23844dbcd8b1b1a14946b685c6936b27cc13d849b08c926b64f5876d0c4214e24d5c27f0545269e3cc85fa932b03544ca45698ad20d1a3ddc569069518761e98a008b131624463417b8c3a27a2097c12f02f5)))) (q (q (ReplayFast.packedGroup 6 0x23fe0cb829911fd0c763ce831d0269298e4ae88b914c5108e2118dfa8ab31564551853e96231d2c2bf42438e3e27e41214a4b911a292a53cc4bb1621245e48d8a79122d05ae492816b09a52da635b89ce8de71cb44a4465d81be1974379458393d2153c30f85828b1b16344f84b67893623fa4edc9e9111a276a5b2c3e3139d16664b3859896c734fc2f84b5d9ab2171a569cb5f13d227ac5ba8ad30f7e2d6e511852704712d661018af68b6b08e42da852714452c4e07784ce95f3079445448b595f227b2302ca93162608a2003c605000e22d25abc79b0f9d2d563cd87d696a727b4144883482cb14740b2859085ef0bdc15d49db93b608a20b2c11f02c92d461788ab2923327f40e989e688cb27cc27a827908c9061e02081870c351cae03e81ae82cb2464395816503852d3e36d89b4863727cc13c86db1315095618d8254905b1d2c3a043df87a20f7a0cfc413082227cc23982da826b04d40cf882c969b362c198493b92760cc25a5c747070924ae05c892a96931d9c6944b47807606e258ecb1d13cd2d1624c84d48ee71dcc4c181ae8c9b193432581b0966b265c59a435393d215cc1a94b439a3a344c5988d251a0e14a457d4b41812e0e8259fc1b10c9a2cf632c88e6945f27cc0c682db145e09b2555c4bf132e22ba3c2caab0f092cee109828104e11bce36686b10de50cae25f8997095d0b8e171832a9673260c02b8498963f082c13c8abf923e2c7a3d0c9eb113a1e82450c8a115ad29765c5822d1711108e211841d0959251652e84ae8cd30b9c49546538406166a2eacd3f14d1146e1b8851a87bb12f41ee894481ef01041ea80f6827f2e2c09f8b888983130455f4561918a1b7c32986690ac1146e26384ac89db05fc136443182fe146a1ffcdf11c06386c28083ff0636095421884ed1c2e379c2ea4b379a0e2cc24dfc5c9137d2cd645d883a966735ec6c74b318a0a29b468e85be847330dc6258502846f08e411b87b2965f039406e838294833184631824514812c8670789271c21270648f849b13d61b944f4458981aa036c2c4492981b627023c6c0b11641177606a80d90f190c9e2ee8326854f0a9c19345df8bba177a20cc2a70bbd0c6e20c831a85c7106417145f1925217c2562c9291acd29a64948d64858f0b1c534424b849629a216fcc8705bd299e60d8a66937b26f44f844a5894a27a21f2c45107c900ce44e8032931326244f943d387a627ca55cc689158925064a089f68e6f1cdc4f946b78d6e27da532c3d313e5298655c89e893b7276c4f44a3594ca27b2504ca6113d126864b88a34932b02c44ca493d81ca24f2463c0d5118d167e4d089f685eb1fdc2cf41f1917e0bd205ac45b03e1003e05a800e930702cc50448e9930627aa22ec6df117e19bc22e42b980be0ae215fc157057d062e0c588e892c311b44b04b19842201fc115457d8bfe15f209bcb8b17122c6409b489182ae2cb2421c9f10b86210a1a9c9e9091219142d283528f0b0a4456842f385e61e12063c9ed02fa186a047c0c700fb023c03e47df912223420c0c18102fa06ba281c7df0a051e8e3d182528f0b06043c245738eae1d1c217431386220c4a16ac57305a92cb64ae879b11cd2cae43c8a0d913a21aa3d0c9eb0b8626ec39d853d0eaa1914506891b0cda1e84264426d93e609e4105826c9653227456149618f1e06c23b1c88d12c21d8a593c4670b5d1d8e3b1892e8eb71d6c4f4486f90f221ba202c3a5080929d643e8a74964b0b9415d4a158f32141a13bc277066115ae0de8a150ad509361268a66938f271c5334a6d9a7a29b2584c95d0d222c22367c4f50d9d2c8e4f78bfd0e0e0b4a145c2cf05150e762ca83a3073a0fcc20b4131971604c45c445b397162e242d981368da30fc43684b2181ae2192474c0c911d12c7e14c827093131b344c449cd93522732377c2530ddd1b0632486c103852c760ea89fc8e931d241a94b1b93522c5a58cc00504592c5e0df815711cd2c564f98889072202fc1094ac983ba0aa239bc76f0e6d1b3e1f382e715910af602f82bc85eb1b3c17a4b1381de1612083c1070b092c4626183e0961f27bc5fe87070ac92bde5f489ed13de2ff43838af6961b27cc061850c961716742674b09899e2542583c87910cd0ea66c08d8307520ec45004a7193ee131c53847d18fa20b743b98b5e88cb27cc105840f081a1192582c03b037d2c0e64282de8c8327b40ff864115292c0631a833c8d6b383c4938e1087a71b343a5858087670ecc35a41f189be0f4c0f84aff84a623643b782e0859b131c0d7833b05992bf660c8a6695eb253454e89488ab727dc460855a897312ec25c46d186f22bd22ddc5bb0a05119623984648b3f167c3684afb9a7629b257cc041040116ce0ea822c89b716cc26d4af78b36119a4ffc20f042206ba378c04300821f3a34fc79b10f21a7c4d486f113fe2112368c6d10f0107fe6c08d83152a0ec41d481fe95eb02541cc4af38dc2165a387c66d124a1974387857895e325c42694aef88ce3102204c08508112bb623385b08c0b34c469986050fc2280a575cd811b061c1435a4325864a0c8c2b6452d89da10c6296843095d3344c69246b590ae1ad2573c0970a712b9669d8a6d1ac10d8e69883631a651eb63d68a6c950f265c5434ae38f36283a570c9ed04f205fc4544adf88b6280256ec2c306aa) (ReplayFast.packedGroup 6 0x25bc318407793e2133403b4521853a1bfa03bc0770ab5133603b87f513ed122e3a887408913065c27b844a83e707cc0d9445f80aa0d2a187c9f70fda122a186c29d03df07bc017424185a2161a11ec0c107aa0f320f7c0930229066e0cd8b6c8137090411e81b2810706bc4b2819b123a032a03bc0830ff201dc43c852080ef026c27980770ea21a24288857f150a27c203bc09b00ee07ba04dc08306e2026c4f5830d061e27a43fc8a50861f0174235805716720cec0c98b3f08950c36041837113e21174313430b841e19da041c09b13d61e7404184f106160ba44b7887908be27a44c1853103a22e04433430b81060c2c3a884f30d1214442bf8a8513e10c2e04181ef00ef026c4f489f113d6260c02b8a5f09e601742358a1d110e01dc185830f035e1a240c9820f095603d40408805066d07be27889f110f225bc3ce845d1702219a0e2c23703de1eca089c7e51405020e04d89eb0f3a044c20980830a6221e422f898313d1020e04d89eb0226071418680830f3a27c459c845d11a629443a8895f0fbe21f411485470c7e09ac2c289770912205c41e4083813627ac041841300ba11ac316830b110d042e2a6826b021613321f2c6870912169446d430d838a026c4f5811313d2015c4c18498838b1e74186879d0226234c4b785ff0826020c04d89eb00ba11ac431887917060fc44c18647035e27c432581c5033615bc22e88d90aaa06c426d85390f990c364f4888d0d39044e3ce8113061a21e422f430d82261d4404d89eb00ba11ac4f883e507260c3444343e58f3a223434e43938d12112c0cb88ca82272de43ce811305d223944b7884513e211745c0411393d2044c04d89eb16f210b402e846b098613141f8898313e211743138057143a01dc1c98381035e04540c9829707ca112a2c7c58b0b1e2a144f8462792be1e745c08b0680f3084403c431d810203fa089c09b13d623fc5bc842d00ba1e7423582fb07da24ac05c895f10fe0f5432389f108ba2e044e883930226144c463829d1595026e04d8627063a27a43fc8a508c4f0dc418e45ff8cb62494475431d93e2026c4f4831d09e61d443b786890a21117e174869c863b27c404d8b6f13d21d4453086550f3a1dbc22e831d11a620f44cf89a30aea2bcc3138897113e17fc0e1865b08be1a0a313c79d13d221f422e8b6f107a15d4438431d81361dbc5b789e90ea21e7418e832b117220f222fc71708bd17fe4f487510bba19f40d88547096217fc135457593d221f411488170a8e100a29cc48f110d0c76106820b0b0108b628984ce8137026c3b789f0813718f43ce8b831586189c3ce822d0c7a234c27883711706104c04180c105f60f9c4f8845d079a25bc43c846b112e227c04d86eb0f9e1f542a5836700be015402e805b0932072c108807f0aea01ec326809703661e0c0bb853903aa1f9418e81c3133e268c393464785a20d1a31ec627082608b404180c109e20bec1ea863d06f60f9c1e646298a8606c2087c8e7021e2092313c79d13e2189c22e8b8d0c4e1fdc3f9867d045a13c41b889f108ba08a42a1885f0ede0bec3ce8ab30d9e0284288832b0ea61d1445c8aa9107a25dc322842f114a18a429e4627845a13c45bc8627045a27c43b7879d0d9e191c44b889f170d191e11686cf13e21dbc3ce836a8c4f25bc313820b1089189e050884486d71a24554851110e225dc4398b7a845b2de43ce846b0c8e0a7458387f90fe61fdc33e89f1040a0fcc44b889f0c4e234c52f836b1706117417482ab16e208a404d81c50932084403f89830d6e2e3c13d825705360a542ba807b0f66025c0d987bb0a72075403584b1097e146450f822c971f1e745c34627960e27c43ce845d171a2c1c3f987f70cfa081432389f116f21fe45c7842d08ba08a42a184c50986227c44b83f315260a743ce846b05d20aac55c895f170e22e45bd832b05320a5441e855f0f66189a5c7c647053a13cc102889f112e1e745b34b8d92de2e025c3c6890a222dea5c2c4c5140104ee09d806e96cf1a245bd85108c8f2c1c3238a5f0106104c5b389f10ede2a4c43487f70fe619f4288879d112e227c5bd46798cf2017c4434b8392de2e0422e89f097032a4c11485128c8f2c1c549879d0c8e0ba44b787cf0a9608a422e89f08c8f1e74583860113e208143b787f70fe619f4549879d08d60fcc44b889f08ba08a42a186470ede19f42798511113e225c3ce8b7a8c8f191c0cb820b11fe22e4225895f15562dec41e830d0abe189a323c76f0fee1fcc33e879d16f61442313c42f0c8a1eec31388a50a7118064b78a930f9e152c50b845d13e10dae4d4865f12be239a1b3c45d12de1e9444382d10fba192c32688d909b619140e1865b11d501d644b896f0826297c469846b09320cec0e5807f0d6e19343c1836706d6180441e88eb097e26a40ab8b1900ea191a5bfc4c514612df602f805d0a6d239610782110a61211643c879d115e12fc4228663026a196c4724b3f861a221a31bc9a9167d028610686370d15026e04d80a109252dee3a98745085e257c45c8953107a25d44cf89fa913330fc44c8ad6958f115428a42ab88a22b1a0f7c1ef0555142e3b7850a96cf065c5b348ff89e602dc47f4b7993e21fd459a4b7381260cda5b8c05506b6221a5b7c9e90ea21954530864496db064c0d7463d80b618f25b5c3e70799)) (q (ReplayFast.packedGroup 6 0x138c4a645dd88de017428989e48b6f27b422a88b4879b265c1e645ab8d121bda249c3f3092628841a745878f2220822c2c9e911061d3a1ecc3d915ad15f65a381b282bf27bc31781b302be207a2bcc643036508de29882368aeb1a9c0e1456b82ae197c0de455593e61d0c3b485808a9b18bc40f454b89e627cc09c89f085ef10bc4b682f68a87054c04d82308a7f0a4413f83470a27293c1a445078f36140e4ae87ce89df2534271caa11295013e0bf89ee807b013401e839e808b013c022839e88f727cc140847a878706bc1e184d58f92251a041c9ef02fe020a255cc3f13e2316c37e446793d216a443e838488bb087451c4445859e0f9c4f280950db9102e1f38403859e01221ecc2dd0ba6301457e8a4c879b27dc3fa853e8727257c4a5438b93d60fb406686be8713153c3e64387989a140a1b7c56b13d90dae11a81e086d30d2452a834e86cf1fdc33941f787b21e1a0f9cc0f182227bc0fb81f286c727dc37187f0867f1b8c2ae431189c613bc500430d96c227a44f58b770ef208e217bc87b11a10b5616e85d3180a2bf42cd8467149a30dc62582d48577231c0d84297932604da142c02f05d218943cd896f170211744f841138fc2044a11dca4106be0392112c04b03df0db438e41c5867e25820cdc38913c5059e1a5809d068d0456168834682171e6450f40f78992236a017c02f13e227dc3fa855a81430dbc17b407393d20a2407b402f93e200bc4f4807309e61d4434488ca80ef0d541b1407592be22e40b3407393e201d401789e901421d4409c8077082610444f583f100ba1a2422288cb1082247c1ab86bf00e6045203bc46b00ea00bc4f480a113d601741f8813910fa1d44344895f158e0e4c03b810b1196114455588af11720a6421284bb16fe074c2d28b7110822b743d981b311b609cc31d81c4822b0fc4235868900ee232c42086b705322afc1ac8b7f128502864f880a1005e0454469845d13d21d44530895f0a0e294208ac9f1022904e63fa8b34824b115c2f94115805e27a43a88a610142234c43e845d07ce1954322846b12be141c20140a1805e27a4050875114c2257c555865511721092088c96d0fbd01de1068ab080e70e2c1c38a1a805f27c403a8077005e27ac02b88ff1672260c26a8193041e044427289eb07e22ce447f805d0556210403981ef0dc623f453c4111832627ac1f8805d08d61a242258841061a12ac34585110dc61d44457831101020894401833680e70d644f583f100ba1ecc0928285052e07145b98114805f00bc08884f309e201cc017811109e604e2039c07310cd04e644b889f0ede08ec3f9867d0a221d4c3a2842f0d161b7c114854312be22e45b38aa902ce153433f8799102a25d40e1824f13f616dc390857c822300bc2788204805f01d40178411082608f4088807508ba11ac3fb87f3152608a433e895f0a950446433887880e7225c44f876f0d12257c5c38a8b027100be050802f022201d40398b068273225c44f887b0ede14443a2842f0476117445c8aa9170e25d43c9881913f606c44d781e30a861c84212411180ea1174235895f0d122a4c114854a80e71174555846b12be1a2444b889f07e61dbc03b837107aa1b3c1e682bb0476144405e80c10ea61d140cd842f11722e1c269867f0f26055c0d8857b0a86093c0ae842514de1eea017c20500ea2acc01784f1040900be03a802f0822104c11e8204805f0d9c10287f50ff210b422e8229098a26f405086b700ee0aec555846b12be1a243b7807505560f9c11e8543032622e421281d30b6e044409c8b7d0f76162c01787b3046a01ca1b3c20501422aac4af86890ede01d41b886cf0f7a1a2c288842d0ea61d144de88b906d621c45548167144a1e4c40c887312ee25d446c842f1406150c0f18721038508f61f3837104790aae26e82aa86cb195c45f88e681370d541ad809a84771dbc2ba407580ea27a408d4075847601d44b7879b10f2144c205423b80ea1fd44fb4083939e078203ac07509e2020c58341ef8d160a740f74237831e06ba072cc6118c6091453d823b06ca0da203ac075046e2c1a041c79b0c0101d64b788790f36144c072808310f225bc03a805d0aa901d611b89f1166a27ac04188d30f3625bc2ff823710f204d404180a106e208dc25f89a30966131422e876f0142234c4b788790f36144c23586a70faa21c41b3889f00b601d2072c9f70fea102a050c20b0141020e4b788790f36144c2bc887912de1e6c03b83710576020c4f8876f046e21e44b7879b11722ae40728aab0269020e4f5898313e2020c0e8820f11722aac07283148af327dc3fa840a89b301741a3440b93ee1e6c26c86170b5622ec47d8929081515d6370868a82cf196c49284d281cb037c07280eb0cb62494336816b02ce15e22aac4130822046c5ab89e90aaa260c4318499033615ba2b4c2950d59152e33c854b06ba2d52283c6550aea109211bc79b1705026e04d823686c70b0c1a84315970204d2111cafb16860d8c1118a7b14450c46188831501e912c65c586331711100e26986570cb627a408d875114c205ec21281c3151617744f88af30cfa06c42a384b108061eec2b4881d06ba0b44283411b911a046a2bfc2d113a11536406880f107913364d484cc8a7327c446c8842884b19144768a25084901ce03981de877f27dc36c83be899b) (q (ReplayFast.packedGroup 6 0xe7405380ab080227b451884bd0105146e4fb851b098e12b443e87f910d514f63fb8af285ab2ff44f789ed17d20b52299c41d0df9122e4f783f100ba0d1c3dd87cc809b01344f580cd04090dd61f8853e809b0134102426b8cf627c20f1c7f912fd0136026882513ee0dd412f825701a2033c061863513d209ac14883e703c6122c11a8063100a1f34264863b00be210a245c1e3104a27dc135825706ea013406780d10c6a030c4f4825f1006210c264881913e1078e12d882513ee039c075837103c624cc25f80e30ca9078e135829104ae20944fb897704b60dd4469804d019a033c0688635018627a412f8251090e27c440c848b000a248c48a8235103a23a429a86230f32078c0ab884b09a6267c3e341e3805a078c3e387da89171dbc14880c313d2033412f82570992132c3e98063100509ae06189e9009a0dd446980cf104a27dc06886351236249449184c9019a1264299853d0c0627c424580f304d514f606189e9124a248c26480cd0a7a1ccc57a426b93d2132413586f289171cec1a0c645122d027e2c18644809b209412d89f70b4a08141b889bd126612fc06189e901a20dd4067849904be09441e089f10ede0d0404b86f9013e0e641cf848b011611cc0e8806113de01343f7869106850d063b780c313d2033439d83c10792034441289f706ea033c31a88d304be095c29b875500be191448b82910c7501364f688a90c5e014c0268233068110064af84009087033429947d384be095c06780cd07ce1b743e98534904b04e44f8462187de28022adc95d12a514ce4f586210a6511063fc887d10d510961748af486eb0dd44f74389888227da1bac20513e210944ae80cd018627ac4f4826304b61dbc39d83750ab6146c45784ad097e26f445c88190f36223451284cb038604141c44655917219140e18797141d156e131825b15561fd4460883a86eb0dc41ba855a884b10944f6826307ba030c4f4887d10e21fdc3f982530fdd109606689eb0186098c12d89e911721d444af8aab14c2195421248218fee165a325c64b13ed207e425883d11de25c40da42cb85962792151c2a313dd1f7e3ab87de8e9f27a44f5874f03851bde45886f6903b200c45c891a8e9f220c3a748198cda201649288b912290a8e23782a2805b012c01682308f9f234c21c8a3a858b0cdc237845f05891eee03182a28c6718cc3e745a5900a206443e87f0893b008c00f89ed02aa18bc570406b8046007c4f6849d02aa18bc3dd80850b4a01ac32289a09033201406689eb07b1203e1178233097e2242405c72d1291202612987ee900b27a406180b713d62274102480380be0a4415147fb91de29dc47547f190d22a5c43347ef92ba138a3f5c68f03e11f964b886988fb726a451288a309a51f4e02f863a8f9f0a444d542d58e0e0b520f0c2e703c1122e344848a8f9b026401381ae8f7b25943a947bb837e2822349c9f10e3e1a4a3d3c54912f5124e16484928c1b153c2ab81c3151a2c5a100c291110d04f64f68289093a04f410043ff8c1a0ffa3c7c9ed08aa07940dc478793e613cc5174441898e11023bcc9ff082210b208fc591023e14723b2c9ed04f206d233ec8cf0cf900de05f803703351d4e34484e28e8b1b1451681f28e4f082c3d347139012202c287894a83c726a43898851125a078a391c9ed03062d4a180c301119111a6002862e88c311842348a008e430fc416789e48e3b23e46fd471790f22d5a162c2c503651bfe14283dd13d91bf621082a28c9726c43258a830ab91bde11a88588dbf19b44f845ff853a0a642ff46bf93ee251425946bb8432094a356c88d0aa625bc5aa46a184f21f6a34ec88d134625ac3ab855e8c2f0a144f644eb93ee101c2788a7087d313ac1f445938c2e1f521f4c3e905ad12a62618b84892327a443e859d01ed030637d89f0805f03f417d87f50f36265c24884a911a600bc3fa8413082203044cb84a911a6152c2c9883b13e100be4f684cd12de239c4268157045609ec4f9802f13dd0b1e1638c0f04961f8c5f48be71486304215bc9e900860ada036c74b00d900a601489ec847b0b9c11e44d582fe2c7a1ecc7e914e9066e00884d481a7034c0cd42ed85da0f62086c10d13d908b654e822c8cbb03ac32e44a5894a27a22c3c8bd0b0d142e28589ea8d172c444f943dd85d22b1a147c28f07b9130626089f68a37146c4fb419f94be067a341c0e7165d19fe23989c08cfb1fac3c745ff8bfe27ca33cc98d13ed19ce1bc8215017601ea08ac3f3022918e646589f285ff0bf431c41118eca0442121c7230485063e17f818e8b831fbc2e0467181aa24a2325c97d13ed007600e801903e5191e011801f03e518fe34882530d1e08a445b46218ede27c21a1c95d117221e4114879b15c6249409a43418ce2161435041df93de0d0c1a082c30c5e077a252c621169505064ba8140870b0e1414684a4836b06d44f6433f867e27da198c9b706610a2e14582cf06a118f64cf89a3140518ee1a382a30116018c23946338116018c0d743e587ca27a20f0c3370c6100b60f0802d0d7518c61a78a2106a118b64af84248ab315644fb4579830627b2036c75100da15e2313c2fb0c4d01464f7829900a1189e23589d08c4b27ac1f6805d0ff5185e53587d2805318bc0d98029071d18063f48b28805b078401682a28bff144454082e089c7) (ReplayFast.packedGroup 6 0xf344fb41e386e2078a2f5c8cd107517a64d2874c806f0bac01b40d38dce034a1b1c36313ed10ae3fe842a805b00b44fb45878ffe161a2f0c4f116a101ae2ed806a8b7f2c0c153406b80d60a9a2bcc2030ba502ae4f88c4b0a4e02aa2b2c24b001631142ed4363919a0d8a0ffc2c7186e002c62185da83fb0a142bc41fb83fe07ec0fe83a887fb27cc13c83fc8973130c25c42d78aca0b5a2d2c1570c55166e44187f081f7223c07d4595841e204a1c3c15713c627c216bcb5b070d0a7e14f84c509ce0b5a0aec9a9155905460a8815d082615ea2bac9f10d9a1dbc324456f8e0e27ba2a1c16d026914ce1b083508a370acc39544cb94da34742df43d587aa24aa252ca23003a1b2456d448b88de0ac2220c28513dd0f864f9868907c110ae3748596884327b43e889c6883727cc46c8736881f0bc4278844a881b017420d43f9882629ca1f0c8df13e50efe4fb83bf154625e21e7c6590cd50d4e4ba895712a50d3e38f89f0864b36044278d8285f327bc02e8858859734740b485ed158211e20cdc1af0a6200d40cd42b187ce0ac2137c9f302fe1cc2131c22910e1097e39389f284b705fc137425793e613dc4cd425187da0b2a123c121134d085e35286971295027631382fb07da017404e8432838b0b2417c834680d712ac58140318eb215bc54d89e8805b12cc52f83e0805300a44f7803104b6098c55586ff117225743f78401144a1cb406180cd004e27aa014c8b913de00a4018802d07e6097c12d825104c6220c4ae8aab16ae2894596879b15c61aa408d816d0aae055c2c9864513da04d40df876503a6183442f81e503de0b0c200843d0c6100a6018802d07e6097c12d825104ae098c4f4806b038a27dc45784bf042e27b44f783dd12ba1e6c43c862b0de21f54353815713de06d405689ed037e07940f3879b08d60c2c25f84bb116622e440f843d0c8a18c40e982c3005108963cd88790d8604d210bc06b050a27ba0e2c9e9018603f2035c9e901861002018c9ef006100fe6c08d830e0a2a5441c8003007d00c60e289f711a600c4208841308e6126c4f4881112ba247c4f5802d112e227c44182170f1a1fcc40b8a63094a25d431e403193e2234c4ae8401018603344f489eb110600c4123874b0492168c3a7403193e21004035834f13da098c12b81c513ee0c2c46980b5080203344f580c313d20b9c12d8251005a1e5442f87ef15e618fc12980310f06000425f854308e503261e789cf064901ae4ae834f13e2234c12f825b04a200b412b8951052206ac06489eb07f21e6c20080c313d222342c986a9034a0f2442f869d0fde2bcc1a9872d0c7e2b8c269806b0f0612fc0ab822488032c1c3fb87f310110fe6469895d12a227c43f583f901861fbc3488a1687f327a444689e904ae097c064874b13d6160c2d18acc81930a4406480c50c66122a1e9c9e902350d3e142895f0ea50c2e2388b7e85831d1c3ab8a02842f247c4f5879b11de2894016849b13d2009c44b889f0ae5071609c89f0804f27a4446879b0cc2160c0b681c2804b27dc008840f0049004600b801113ee103419e402587e606bc013802482e7103c18541698bc23474694400f801e2dd410189c715ee05a2007c00f16ee080c4e38af702d102262e081c4801f003c5b082dd138e2bdc0b4400f8582312c1268c37187e31541058c7715ae31ac630821713da05a457b82dd16be0a244f881790ede27bc10685810e6e0d3c34785eb0bd202244f6800113fe00d417f800f036e25c40b940898112094a160c9f102f21dbc10583d281470b043bd80a30b290e7616e859a869f27b410681850e6e09345bb8b5902d109263a585a913521972123c79712461fea0bcc20b13e505de3f488aa82eb301457e4169841631dc56c404d8042008c02641638ff20dc4433415f9402249c1fc412f93d213242f7410d922a2a8448940d193e61dbc2c0405393da259402940ab98b231ba053c3171a0d014e4f488830aa610ac086812e808f011c029839e804b00941a3409f80a2057a046c34f06920a442124089816208a42cb408389320f72016c02d027227c2031c6c90e8901361f381e0805b00b44f480c3040900b601680cd024d00b63cd804d13de00b44fb826304b622e40318413082211cc102406393d622bc25f89f10ede1cec43e86ff12ba05b42ba404d93de00b4031804d02ea05dc10289f704c6096c06880cf093225cc04184bf117228a2041c3dd0b262572033c5a90bed018e4fb83710ff221f4435402d93ee00b41b88440805b00b41488ad0807f27b43828a9115d618bc01f88a90ada055c578402d84c6096c01688af097e0134018c8b915c623d4568402d806227dc131825b005a013403188f5040a030c06689eb0105018e25f88b915c500b625989bd098608144f888b913de097c12d825704a2033c06180cd13d6029c4ae8ae309a626a40ab8231009608ac043808d011205a4124802d12ba27c43b788b903aa01d40b58693048e1cd451a87ce805b027c002802d00c6019c0b1409f819a27ac3b7825f04ae132404f40a7819a27ac3b7804d04be095c0bc89250992027e26587d300be1eea041c8b9111a202c330809e806327dc02682d10b4a098c12f825b04ae243448184c7006227dc203851a8063146c299840f081a1074210805f004a247c19d81af13e227ac35f80310ede))))) (q (q (q (ReplayFast.packedGroup 6 0x19c469819b0aea072c1bc821500f607b411287430e5a07c40b781b10f2225744a98a0f021225dc32742258ede1b343a08691012907b6322869913a61f94544856b08d21b020a1c13313d21d2c2c281428267015c28989ed01da27dc208841314be13544f540ed81da0a1428940ed81da144c4f683dd026505763fc8224826721e40998575139904ce099813913e104ce02b89f713da00a409941438286119a099c51300ae065c07689eb05321a82076c51300ae13cc4fb86d9077d014e3448052816727b40f38287162d015e4f883ab00ae0a14289409586ce1e6c4d4887912ba133c08e854280af07b405980570a2627b40c189f1135227b436682f50fd6158c04a8737036220d449b87930b49019e03380ec8167015c2ba887913990256366876f0525015e4f881ed13da04cc4fb815d05c227ac289846b00ba015c17488b9039602cc04a82b5040a17fc08a863e826721e4366815d0aaa04cc3cd89a9160e22e44ae8a0f0fee1fcc10287d514c606944bb842e85c307b4289879b10f227b40c1843b117225742e286f104b105764f889f70a2627ac0f685e113da060c4d487eb0d9a27ac05c815d05c21a441a1415d853a17f20a1c9e90b52220c1e7815d028619120f6c513050a07b21e7c9e914b616a41e789da83db27c44f489ed0a26060c3a586cd01a229944f5829d07f207b4387840e83e71b1436481f28bb3225c43a88688ae335b42b845a387e60f9c102419d8ede1b344f4882d0d221b543a589a910fa16a412482290b46041c0ce81c28ae318542b88d788b1b35b42fc8d791ab20af22b8c6f90c19158e34889888a572af400c8aea8a2727c43f588b912ba1fbc34882290d3d103e4d485a90e961a2c43e84670d1e1a4408382dd0286181455a43cd866e01bc0d9404d85860132150ca45162d03ae631834f18c10086011802113f9037606e80df13cd039e07380eb13cd006600c801b13f903b607689f70db223041e641f393f207ca099c8810bd104ae4b38e4f0a5503ce4ae887916a903c61f985130f49020e323813680af015c04140ed8f3603b445c895d00be21e43de8ad10fde1cc4078822901e60ae42b882a1056e2d5c3eb835d04020b9c58340f38f3621e407940ed8f3627a414289ed10f203cc076841108262b344f886cd0f3626a40958575026627ac2c6823710c6025439540ed8f360a1443c80f3081e03b415b8563066a0ae2079c10501e625743eb440f8dfe257438b438b8bb22bb2156c183081d047e4f68be70d8a1c62081c9bd023d019e0818575111a019c56641038dfa27c4366888d00ce040c3a585810716025c2c682ad0d611bf64f886cd02061bf2156c2ad0daa20b4078846d0dd308a437443cf917e0f3a3a4c22915851b4e09986448d83070c36086d31279132e2658d608d273014349462d917218b237ec82d01e21b5443246d3937a1b4a36ac6d50d1e20b2081c1030d9a27c228ac2fb0a2918de57d860c8c4b1e6c31b45fd85f618922fbc95d099e252a2eecb490a310af668882bc89ff2bbc59344fb91ae27f21e2c0030ca90af630186fc835b235c0d9410382061dbc4f8410390fa019c2d48103057a13ec453879b12ba0474561882f035a068c41884fe823b26a43fb8229099e2cf2081c74b01e2152408e868a80cf040c079806682530b3c1f885dc823b220c14e805f078a17dc2fe89eb025202dc08e474598f200a463b43ab91760eaa292c7f5131d14662ea87af0c450c7661b86c2824327a4090831c81ff14946b68d7481f727a428c80ff01f6010c5ab473391ae07ca398c68f129501be0f4805500dd0e860558c370955019e3a5806687370e6c52b83a08e5f06c412989e28e5727ac14e82b513dd14164f984f5019912b6689850487ff147c70383fe84131fe43fa84ac801325dc004407d818a082403e4727911a2a1a321c9ed03061154321440f88aa103a201c4c708051c7e37c85f08e33194c57646fd8c461be668e8d24869b0d3452983488de700dc0d7436985860da2374c7190361122617d846b091112361ab83e306a1094603b81b2802f005c00a86dd04a10b76114848c84cb0b745338bfd073903364f980cd0532099209dc62f027606ca373cbfd0ca51b4e25f8999096518964f583ed13d627bc31288068da3288c0f98aec8d872c9c31985ee80cb27bc02e829900c91a963f185790a362f9c5ba8b5f0512096a34bc9eb16ea1efc2d0469395fa1e24101467b8e9227a2335c89710ea21c2330caed0f1216c2299c2c30a6501a62db806910690eae4cb87f510750e9631783a50756273a17cc9ef05320be22d3c4c7059e1b42095c5a7025621e40ae465d96060b2a0a2c39d15d904ce0998145104d0ad602e82b48c771e6c43c87d48c67312c57642038406299c5fe86528bb32fa4329456f8b5a2bbc2b78be680d7176403545bf8016174c2ed80ab0b7d00c63978030805715e401546239a8229a2306cd41158917c66a085f082d31d9c0b446038ece34aa23cc47902d10b7e63682de8bdf31b456b42c7858e310a125c24b1885174e1258c448017092c00545af8f6a16ba2d8c7b50b6116b63da8c4085bb0b742d6451b85ba174a101c2030b590fd6297851a8767038c1d98a14853f1de44fb419387ea0a7a0a8c19302a110363fa86d287f310344f743d585ce0f520c4c18907f1096e12d89f2879b) (ReplayFast.packedGroup 6 0x27b42528238869311cc13040d38cae034a196c2f307e90ca655789f2864727cc48f873881a71a1406943218cfa094c27140ad97ce2d7c4f4811f015909ce167898506a1084e139821285fb05cc2d381ae85af09e40bf81be84b7096c4f942b1859e131c214422188de016c17e82b080a727a44f6875100a507ce4f488771405030661b8be704ca30fc4f6819b044223841d78c370d86238406081f2803330dc57d87ad00322b6c2bb402196ea34745698020844734742f7870904450b4e6ba801915c90ace3a886890c71096e13c825a854313b44f94281872a0e3425942678496002a073cb3115f6039c133823881cf341c6888d25166e2bec27d82d6804330dc5af89e9157a008407381d513262b22133c1d501ce0772109c27d0f65008661b8abd004200644fe8a7b042508762ea85190042006453d88e08427235c169420396be1a5c4f441ef86520ffa0e4cc370e0a2a4436881b581d6264c41b41799c320cb20aecdfb072104c611484da823b18cc16f410182620b5a076c48306cd02b60ee85b0808b01144ef89f08157030c36d81af056601ea04cc04d0365022e4fb8801119a192a022c045015a234c02b89f3099a27b414088790b8a26a44ae879b0d4e25ec0ab865901da1bc40da8439011613bc0778a16811713344f689f100ae27cc140817f043a030c28f8981041a1922022c057099a27b44f9817f015a234c2b58be90d662dd410185d305021c1c10e8c790b7e02ac581811d1b2e00dc04584f309d213842518e2103de02641658045017618d46fd810111422bbc5fe8652820334740fd8d6d090614a46f38b4916c617cc4808607050e095410a85011c32289c4b386bd1ab21462022c057099a27b44f9821d02fe02b408e808b050207bc4698099093e125423d81cf039a27b40208281040a168c07882c3059218bc3398045007a0f0c0808061036a0c8a04cc9a913da0104150879a8117015c63c856b099a2fa44f686b316ea080c2e980ab160634740ae8b490a52015c63c856b099a2fa44f686b316ea080c2df85d301562c0c4f9811d006e02b404582cb16c605e405d86351bf608744f8840d1a3a27b44f9817f006e026471081e903ca2a542418d971bce15d46b6812b1ab214620bcc057099a27b44f9817f07f905762668be900ae27b43598b7504061c1c63c88a10dce2bba04cc41108260572045c057099a27b44f9817f13e202b401b840d00820a042b681bf08b61164030833b02ba1e1404c808b091a133402b89ed13e605fc0bc88890d6e15a208ec05704bd02b602b89f3015a13d427981c910f225743cd87ef10ce25ec077811c83df227410241c9899a27b4020805713e602b427988b9135213d4524828102fe21e45968ad10f36055c14882a1036a21a4183831707e601dc1a584930c5e072433986750de505762d689f2815b015c05687f504be27d2056c267015a26a44ae815c815b099c02b84cd13da27cc140817f043a26a43cd895d0642030c43c86f10aea273445c862b03a62c5c0ab862f036a0b0c25b805713e6099c1908879139a074c26689ed13520a040bf879b12ba1bc445c8b170c5e0b0c31d81e503de18ac0ab81b50e2e02fc10e89bd098a130c05689a911722b8c4f882f512ba08341098711000223dc31280ef0ab502b644488af039e07340568b65069112de25b8585015a0e942d183a28643015c26689ed13e60a044f8817f043a14344c0820d10f219244e6426790f2058c02b89f3006e13344f6828102fe010413389a90f36257445c862b1636055c0da8321164a2c5424d82130b6d099e02b89f3006e13344f68041050205fc1338b250f3a0c844d4895d036a055c31545b7838e15ea1dfc3671bde0a1c1df83ce863f289c710831e8b5f0a745be45ad8936099a236c5ad0d0a11b22d6c46d0d1a285a2d2c89d13ad16162388584865b0cb41dd40098eee227c0044585853628c22bac7e9165509063f982408ad71f8c2bc8be70ac71acc5ba446788ce09922aace210a01143e28786288a773864284451f93e613d45864513832e0664271450b8eda1ddc50144699186175a1ddc50907750fe657687330cc10eee11283f88723289c2418468843b015c4f989eb016e0a6435989ed12ca0eec27984e3043a09ec1c843bb80ae27ac4f980b705320eea267c87b0ec224ba236c96509dd11a6303831e88cf1e240ba440f842a09521fcc21505c5056e15a8d7512020b840ad40dd9aea0374572402b84061e24015415b8c0e259c0ad412b8be61af4480812a863f0a1c70c831f05c50f3e70c8255063f140410a43039bde0c7a10fc3031b1a087a197cd8b065d0efe28f8e0886cf2174304431f90ba3822170cd7b1b210ad66bc85f8852735e46c8400b8016176a143ce4f0c1d089672785d0842b393c2e741f1810a14ea0f6c46d0e5d06760a1831e82a3083c0a8419b828616ba0c4c20f031100de006803681a7035c069414384ca16b2099c07b035d00ae0158afc821322e44aa897512a103b60b6865080d3115c2fa406793d62274285405780ae267407688d30fea20ec4f8405793e213344fb80670212015c28989ed032e0a0403480410b6e03b420884130936297c23582e90de6251c1bc821500f62cec19b81cd110d04260ce813280cf26a402b89ed02860a04076851313ee1044209849b02661dbc366819714be)) (q (ReplayFast.packedGroup 6 0x1ca433d4135850e379c51383ce812327a44468019026a27a400c859b09e202444f8413593e613d43f8409192ba17041904087878e07ba033c70d0fb2224a013c691129500962fa88e312020efa00cc9e9111a1e6c4ae8019026a024403389eb004e27a409a8025003202441b88086804f0dc426388b90d7e1dd425f8ae302da1aa454c85930342009c0e185e50efd040e3988228810f27c42e080cf010d019e4f48281004a04d400c89f1012227bc00b806702e625742e080cf1532021c2ab837d06f61b740c080ca810f1e6c4ae86bf097e05b40438ae2812322343cd895d1182265c3fa854280cf088417e401993e227a401280671a3a04d41a683e706e235b44f587bf16be30dc5ba83d317d2066c4468d591a0e146c133824b0502052c44585df0ede0d2c4ae8c4b0b620b7c23c8457036a284463b87450d522a642ab854913de2ff416a870702fe34442c682bd0d42349400c85711bce057471082fb08d625640818439093206e4048836d0c5d040e3cd88b912ba2aac0b6810282bb0c146b08d751a0e09dc2bb834f02b906d66ac8d0716be146c61b826704960a04033814b1116177c4f489eb0f7e2dd41e98be90336312c2d882df08f2115c68e834d1ada0d2c2418dfb0bde34442c6860313de1c1c11185711ac235d46f383050c0e2ff4010893b0b8e289c70c83bb072237bc1978d811b061c140da8857043d06f60c1843903790db60e68166869f24ec2958b4c843f2c7410f434d80ce18044f541ef8f3625743ca81d9068e1cc411482d115e60aea033cd5916be146c61b82671a0e0a0409a89ef086231dc20c824b004a0f4c5f4826509562c0c23c8457187e27a4446879b00ce35b402e8707069622e44ae87950c7607643548bfd073a2c9c0448e2115a21fbc398810912ee08a43a481a505b20b441a68c4b06da2bb45758de703dd0b663cd86710c7e23642ce88ad0c7a184a044c88d0d5225743cd81d90c761a7445c879500ba0fb417d829d068e0b4433888d9115a060c45c8433022625dc4dc82d880cf00944f48067117225743f787310d220222033c13513de0d2c01289e905f6220c4dd846b0afe20644ae8067097e141c3f486cb0a9e0e0a073cd071a22349461b8b5f01ce27a21a5c3ab00490b664f7809d0c4e0b444888341046a074c2a6429d8f36267c4908a0e84ef03ac4c981b512321af457d827684130d3c38041ef8be6341c18e82bd0d7a0c140ae8b4d1aea088c6b041d18fea1c9a0b5cd611aea0b845a683330b8e0cbc0f74135804a1004012816b13d2220c408895d05021e6c283878d02361fcc0ec8557142627c412989ef03061dbc46c81ed154e158409a810282d7009420089eb004a27bc4f48811024e0fcc45c895d11060a043cd85070c761e343f981d90aae06941298a6304520174235835312ee07440e284d513e2051e45c88d9154e18e445685730c7a207a043c88d0f36257435487d506e6068442a8822804b0a044f9804f028e0094140808708ca29c2067c88d118623140d887a6810f22e43cd89f3004a0a041fe80cf04da051c4ae827906e21adc10481d5124a05ac0b684d3097e055c115804b0462021c03882d8841327cc0128281041235b461b8279088e052c6258c5516be146c6838c790496222c5818d591a3a284410e8b5f0a3630dc1338d0718f21064125828113e609e401284470296222c58184791ab2115c15a81471bce31544f4888d0f3627ac3df826d053a2dd44ae81d902361aa40818be90902067c2d886bd1c42088c13bc3051ac209dc0ae420993e222e4140826d053a27cc13c8025088e27ac4ae89bb0b860824336816b0b1508264f8828113e609e40128447117227a4136829d07fa27ac2e1895d11060f241e0889d0b4a1e841e1841703860a4402f879706961f743ea4147918225744f4888302571e6c3fa89970a85009614089f3004a05fc4f7402593d20a0444180fd0256131c104895d0f3607640a383fd11a6107c20e8389097e1afc3fc8379004a21aa1c4cb2d15c60d0c47c8149129d08264ae879b03b2220c55582090a862c2c331412b81fa051c71089e91b2e2d7c28d8c3704ce341c63c8419050227cc13c824b009e262c4f58b750f7e052c4458b0308f2356408d857508ae2fa416a8d110b1a180c09580eb161e288c59b857112ce0ccc6f3815c825731e45af851b186e092c14089f304f2013c4c5814b11162c0c6838d5916ea27a44f587bf02360b5415e85751ada099c20c847908ae220c35484831bf603f40a38e211b2e12046f3812a829727a44f587bf16ea2d7c61f802b13dd051e4f480fd028e23541c44147850227cc0c689e91106257413c88b9028e249408d897b15c6134c2ab81351555051e2418dfb01fa27a4140878713d61efc28b829d16ea27cc0c688831b2e25745af851b186e099c6838c79083209e412583ff1ada35646f3811b0f3625ec3548be903b2155c240826509560b545818d11057a11e4301871f056a1af448089670c0e289c70c83bb072237bc4718d751ac2040c21c87e712322bec68e8d24826b055c21c81b682071aa43cd88b912ba2aac1a18b2d0caa04d40a3814b020608221ffc9eb11061fa450643c393d622742dc428193da27a42a9888d0a0d019e1f382811432189c02f8066872b11044f643919bf6120c38a438d986e2f9c62585b113e2) (q (ReplayFast.packedGroup 6 0xa944fb89f30416001c29489f1054a27dc04a87f9011227a43728d6d0f7e365c5fe8b5f17d20e74111851b0ba627bc4f6870702ba002c63c8b03064e27cc0bf887d1ab2127415082790d6e00fc14d829918962dd456982ed036a05a42ea8179050e37ec26382cf0d7e12f41138ae1139e0f8c1d18403074902564f48a5a811327bc4f6826f054a27dc4f9820b1352379c15987e907ce35b442f82a50ff227a43df800705ce14a45fe8b5f17d20e74111851b0ba627bc4f6870702ba002c63c8b03064e27cc0bf887d0b5235640668b7500320bb40da81690baa060468e8ae915ca35d41708305012a27dc6fd8423098e0b3c14580890731025610f8b4d1b02360c406893d0d460252137c26f13d5022604b8088856727a452d416b82d6281c0d042a5881a27c214ec6bd12ce087a143c9e90b52379c45c89a91202087c4b386bd1b02360c42b895d0d461a62043c9e910fa021c1cb428195ca35d41408de704490a061498598843f379c24182808357001c4f482e710d906963818e150c16087c0d2411b934a046a0d2c1ab034a09520ccc199072627b20f7ce1503dd0a06303831e84731fa44f5889d10fa21c2048cbfd13d227ac3df8b7516be0244574823917d22c1c3fb87f30f51040e4ae8b07004e040a13bc9ef17fa1c1c11c42259aea0b844b386b5144e0d9c0f681d1081d03b66ba82e112ce289c07681a905c6085459081d08447146c23389ee844327bc2bc8692843f386c2aa41ef9c3614220f6ce190449074670c8554837b37bc30841b59a26180a0d5ce210a5906a67108286834b38842e641a18be20ad20c0c457056905e65b185f282e32d8c2fa416b8be217d20a1c14311150576577888a826b2bec6b14059826a01620adc1bd13d9056646c81ec829b0b5c4f6414b8cc227ba0a3ca4b000d05164b184ce826b00ac2b7412b93da190422c83a8824f13d4102407d84f201f453f804a823722144ad855e810f021c4f441138a460a9456d4101880e1bfa073c7e910fa219a067c9e910fa1fa40838846819720c419c40ad8fea23044cb8848812b21f44138a7d1065024661b89ef16be146c5fe8467187e2dd41018058811327bc237870b0b5e13e2043c5470d3500ae01589ee80cf2fa4003806713de288c3218a7a80a327bc5fe805080a702b400283f8803327b44f7870717fa2fa463c85ba800f001c10689e9010e27dc105820f042227c44f9801913de001c04389f713e2082c4f98089072a27a44ae80908033014c45c89f30f3625740ec801910ca1b744f788830a0e155c4a58795030a02544f9879b12ba076400c88650dba1d241f989ef104207bc57f805b0dad02564f589d1019628aa048c79b03b227cc441850714a222e4093863b0aae1e343f981a504a6298c1a98977028d022604489ee8063104424c852f0061022604384eb13ee001c472820b13e60e544f489f1041a25741f389f30d3a022445c863b115a27ac14e88210e6e002431f811305a218c2043c007041a1fd44cb877d13e1019e5af89e913d62dd43df85b080b30c7438380c08063016401840518e0e0512019ca2702f100964fb89b11176265c3f68678800f001c4ef89f0803b2ddc4f5801d0201008614d8b7e80332314398400793d2001c3cd895d03b20252003c9f11ab22d7c28d8c3704ce341c0038c790832092c4f4801913e613d408d8be904ca12ac581847908ae30fc14084f312ba1e6c0ec878d13de1c1c5fe839d0d86344444680cf0f1634745088b27043a0a442fb818502561aa47108d97012235b40128d591a0e25743cd89e9111a006400389f309e613d43c680cf0f16347463c8b5f0a3630dc125811b17d209942558b0314220a040ec89ef0e0e30fc5fe839d164e087431d81a70bee04ac7108d970122285c0a6814902b2008427984f50f1627a409381ab0bb2223443381630f36257426387c511ce06a404b89a30c7a205c33d850b02e210da010cc4b004100964f58b7700a2039c5678aeb0ae235844b38d751bce0092010c4831bf62d7c28d8c3704ce1064125826509562c0c23c8457187e27bc3838bfd073a2c9c57682231ac2052a003c9e9111a1e6c4ae8019050200844f8800713d6006427a84f113d222e44f7805d13de257401383e7078e18ec3ca834715a21fbc3988109110e1f84168897704520b62010cb070a0e07643f987f70452046c2ab80cf0e62112421d89f104a623645538387036d001e4f789f1003213c409a81090f3627a44ae8593111a1aa434e809109ea296445c878b12ee019c148873118ee2d7c28d8c3704962ff423384ab160635641338d07083211e422b8c3f05021c1c1598be9073a1b0c2c68d1d14222c9c10e876f1bf6009c3df8e2107ce137c2738d6d18962bb411183c7010e08a4561866b00be015402e8af305761cfc5758b7500420b4448388f512161e0c247816b03aa11dc019858f0986025c003839b133e20fa0a5cd6d1bce056a09ac9f11a0e27a400c84f505661efc140817312ba1e6c278809114b222e426383e7059e0e642228b7516be0b546888d1d18ee146c61b824b0296222c5818a110e0e2fa45fe80e70ae23564133841908f2115c2c68d6d1896008449d83330ede025c710869d1532164c3c5894b034e1ad409a81d10bca11d209acde706ce04d438e890f121224344bb8ae304321474377899f102e) (ReplayFast.packedGroup 6 0x21f43f4886a803301544af875300aa00644f487ef0d1a1a14432409f89fe04aa00cc9f113be27a402a83e1041627bc00c88b9000e14141f5845d0322065413f853f04020b241fa833680ab27c404f89e900aa17043d187ee803b2ff45bb8be913da30dc13b801d0359015604f88b90206006404f89ef014637ec1f889ed00ba27a44f8813916be2fa443e89df1172001c1798bfd073a347402a80c507961fbc0c2868f0d2208a40738ad10f2a1d2429f8201022a0b2419b80a70c7e27fc04983f50b3a1b842cb811902a604b41c240e79ada2d7c28d800b186e092c5f48265095627b44f889df086231dc581870709fe04ac6ac85dd0d7a01ac0b48125000e14a43848ae51aea2d341998144818b35b400c89ef013e028c00589ed13e2277c218805516be146c61b824b17d209942558c7716061c1c45c8bfd073a13fc0958d591a3a177435e806b02d2049402e83f1000e0dc417980b51bf604e42948de7060a05145a68d7515ca1c2456887950fde14fc1008193030a0b241ab80a7063227fc5b481b8814700640948006813f27a40cd80e7033627b400c800b13e609e44f889df13de078c105825b018a05fc3838d9716be146c61b824b17d209942558c79160601ac0038d59117235b40f9801907e205fc003818b13e2277c17e846f02e60b3431a84c706ee028c049809e83e737ec68e82cb1bce00fc092890117fa05141ce896709fe1af409585dc83c727a4436419b93da27cc4f889df003210c44f7412b8c6617ba087c9f30ed21d1c2c040cb93de01744f284270545006600c89e9047100664f889df000e00646fd89ef08de032c263812b021e27a44f883e1041622e452382cf03e61fe41bc837703c609cc3e480f100b623f431a8585096a0ca4260819a83e737ec003828b07e608120cdc4bd0f6504ae263837107ce0a2a087c0cb12be22e438980191bf6131c16789ef000e27a4087898506e2012416240cb93e2277c4f780191bf604ac0f9846f000e2dc454a8b5f0a36002c61b824b16ea27a44f587bf005612ac1338be903361cf44f68707023a0c9c1658d1d0a52365c6b688b91bce356409289010206002c5ba8b5f13d227ac3df8be90e7a31e416a8c370336146c125802b095627b4383811d1b2e120c6ac85dd0d7a259c06688e31aea032c57241f393d221b4095c0191bf6131c0038371059e0f9c20581e113dd006600c89e913d60f6200cc01913be27c2087c9e910d9032e4f489eb0f7e2dd40058b5f04ee2ba2064c9e916be2fa40058b7513d61efc16a812b13d9006600c804f93d627a408889ef12be21f44f88009000e22e43f781410f361ab43ca868d0d0a0d7411487490f0619ac32688c703e620844cf810e803322e400c81031ab2032c68e8b5f13d227ac3df8b75001630dc5f4819b13da001c2948d6d0a36092c01584ab04ce27bc16a8b0f00aa0b7c19382cb0bba049435e804f16ea27a44f587bf16be002c16a89ef000e27b405a837117d222e4574827718ee1d143ca820b04f213d40bf8b6b00421adc064404f95ca35d45a68333028900666b68b5f0a36002c61b824b16ea27a44f587bf005612ac63c8b0304ce0a9c6ac80cb059634745f482d50bba06044f989ed000e14a400c84f51b2e09dc574828080332d7c28d800b186e092c5ba89e913d61efc01584ab18f22c0c13382a71ab2032c1658d1d05aa17744f689f304f2013c6b68b5f0a36002c61b824b16ea27a44f587bf005612ac63c8b0304ce0a9c6ac80cb0596347416a85dd0302001c294801915ca35d417089ef00aa2d34101404f9b2e013c10f89ee825709dc574405587ce27c445c80071b02360c3828837152a215c19b82c503c2037c02a82d104020d02065c9eb13e222e44f489970856032c4e586b90f26162447a883c819727c43fa800b132e17ac4f989e913d621b427a8b5f0a3630dc1258b750f7e00ac2558c791606099c15382cb1a3a082c6ac80070a5235b44f68be905aa02d42ee818113de0134383817f054209d4625829b02561af400c8ae51aea2ff45a68d1d13d227ac3df8b7513e2002c61b8b5f1bce0c1451380cb065e171c15480eb0df60f1453d401980162dd45af89e913d61efc16a801915d1087e6b688b9000e00fc0ae4203866605120eec95d1612253a0e8cbfd0405070e4f48541156d05766f3806902b9002e005805713dd014e5fe8b5f17ce0e7402989ee8237238c066408793d21d7c08d865f12be22e4004887d13520bd4043817b0d0e1ee20d4c73f038503361b38303019906964f5861f0ace14d207bc60712ce03da0aec901053905166f3848306ce03de51380cd8352074410a82548197379c24181a4812b12b4265400b801605144f4875f117226a44af865f11da22e44f4887d07ca25dc4e5408981ee27a2005c9a913e60a944fb808909ea27a42d4800b019620a2005c9f313de27b415289f70112033404a89f10a4e001c2948b77135222e46f384f51b2e2ff45af8be9073a088c28d85d30e0e05740058c7916060c9c6ac89e91ada312c56a88e102d234740948b490a3237ec0c08901044a2b9457485b512ba1bd451281dc812b27cc15289f7011213d44f88009012903364f982a513ee022427a89eb13e2002404ac9e9135222e443e85a90ec62b8c2ec875a811322e415289f713da27bc4f9817f011227ac14c826c8113)))) (q (q (ReplayFast.packedGroup 6 0x7c4f6878713de015c61b8007143a0b241ee841309aa31dc03584ab16060b2c6ac8d1d0e0e2ff41ce809f0bba060417483f110820d7416182d1025237ec45c864303fa27c409c89e908aa14a42418de7154e128401f81b30d7a0c14303832d1b2e259c51381ed05c6085429d8e150e06238c6ba8ae515d2007407986710a92106a011c8d9026206c200fc02313e227bc005828518f22d7c28d89e913d61efc5ba802b0ba6021c61b84ab160601ac165887d02f6001c174846b16e20f840108d1d032e22e44af84831bce35b46ac802d0822104c2038dfb003e00cc3168adb15d6191425f812509a600f406085dd0d7a0c14303804706e21fe443340479ada31e45af851b0056174c2558b030bba1af45f38dfb000e002c17485290906379c35b8c4b00a62ff45118ae915ca35d45a68a2703da0b8c10a853b1c2a1c0c471832f1b2e171c23982a903762dac0fc861c805b002c4f483e1032e0a14194811110fa05ec03a846b0042001c17480091172257c555844b0c5a28942288a61011212443ae802d115e12ec25387b303ae221c217805f09a623bc4ca8657102a206c2fd403d82ae09e435586af081208aa019c00b082610444f4811113d6021c03a887d001222e44af83e101c629840448491051a1d74130808508e600cc44b842f09a6055c32b822b0a1e12fc552403393d221f44f5807501c602244af81a510d608a440a881706c9007e00584130822257c4f487b7003e0d24530402d800e002c23589e907c2065c174844b08a20a14194887d0042034c3fa850f138a21c42c484b90f661e0a011c9e9138a27c44f7802313d227ac4f68bfd1ab200cc02b853d000e002c21f8443009e234c22a8643009224c449f8aa70b46128403b81b303a600b4243804b11e223740ab839b09a60b443228671147a0562016c1d3001627a40168047007a12fc119815708d2134c0ac86450a82159c127404993e227bc011804f0d6e35b468e8b5f0a3627a44f587bf16ea00ac2e98be9028615944f6870717fa067439e8d590066015c61b811d064e0b545a485e30bba060443e80070a52002c21f8443080e37ec469818308aa190c2418de7009213142438c4b011a0fcc03b8a7b0aee2ba45728d7505c20c14303807d1b2e259c51381ed05c6085429d8e150e06238c3828aeb00da160a024c9e913e227ac29e89ef00ae008c005843f08860024027840711a6001c4f684550c8600b425f804d07e6225c03b804913d6225c1f989e90a7a0024005863f126e094c16881150fbe1e4c1cc805f11de025c4d6842e80932a9c25081b303a6011c024803d05a208cc48b834102ae15cc0e18058809b27c44f780230016101c469820513d227b443e8065000e0f9c02689e913d61dbc39d853d00ae002c00389ed08aa190c25081b3008e012401e82d104660d040ab81a500b101f600383f300ee225c4f4853d13da02d442f807d05062a9c3d987830c7d01f64f4853d00ae0024005800713da115432184a1036601f40e9804b05a2055c48b8341118e05642b981c2811b121c4f4805710fa002c4f6800708aa0194250808d05a201f4102408d93d227ac3b7873b10fa002c20388d313860d0450281a5045221c203ec3e703c223c446e839a80cb2a9c348868f04c501660ac87f3118d00ce00385291a3a27c44f78023009e002c2038dfb16be146c4f489eb0f7e2dd401585d317d2050c4f687070c8615942418de71ada27cc63c819f093a2c0c1768d9718962a5419381690bba16d409286bd15d224044b38ae50c0e00ca027c9ed001604e40cf801e804727bc4f6800b07ba001a00fc9e910d9006e4f686410752055451a400b8016277c4f8401982fe0662005c00b0032001c4f487e905ce2942005c0191172001c011801b0016007c4f6402393e60b9c081401f800e006417388b913d21e344e586b906ea1e4c120400b8016006c4f7817f0532001c00c82eb05ca007c27484e100ba0fc4527843113d2082c43e88b90f1a271443387f30d72008c1298425011a0a44161838f0c5e07ac0f3807d01260e9c242839e804705fc13c847d123e054c184401f863600a4350401b93d6006c00c800713d20b9c372401b93d2006400d89ed1172001c173887d0f1a219c3f986b88037006445c800705ce040c68e8d5913e631e413c89ef0e0e05fc003852916be27a44f587bf16ea00ac28d800b186e092c03585ed09562c0c00c82e71b2e21f400d8d6d1172120c0e8878d10ce01643f980911692177435c81a115ca12746ba82e112ce379c01f83330235006e0d580198032277c4f840198036006402789ef00ca27b400f80230c5e01740038ad10fde08040c28319062e06e2032c95f0ea5013e4f98007003227bc24e801b12be22e44a885130522019200dc04f0802356400380190a5227a400588b913e227ac0278a4713de127463b8d1d01922b944c98b5f16ea1efc0158c370c8e074427f88e10a36092c255811d0bba0f646b68d7505c201ac165818103aa028c1998139003637ec0a240a393d227c4004887d11722d3419284d1090205041608582803727a44f889eb000e006445c83d906e20f9c3b7801b03aa0b3c263848b014618c43ba839900be13241ae809712460ecc29b879f121a217c57987aa809f00644f7800713e6127402740a386e20f9c16784c709160e6402f8ae680ab) (ReplayFast.packedGroup 6 0x184123809d0c5e0a140df403b815a00942c380b913e226ec4fb879b013a0fb402e82850092257401d8155004a0a240c181e5037e018201dc345007617040ec80910362236408b81190cde148201dc95d013a00943cd80b901020c0405c89f709e20a240c181e900761f2c02981bf00fe12fc10d897281030a240d98345010203ea056c0ad13e10096007802500a300142788050805f265c4d9802e811727b41f183ef139e022a054c6350561018e03189ee814f2594271868d0d0a285a031c0630e0e27b405386c7117230441c9821713961a34342869512ee22e44af84d30452219c43982f6814f00144fb88c10b3e27c2031c1970e0e27b46088c0f03ea07e405380a90ff21fd43f489f7001e082c45c828511121f040e680bf017625cc4a084bf097a042c254806307c60d7c1b440ab87c61882054c0a9001e02ac002830e815702a445c800f000e27a40cb870713da11ac17489f1137602ac44e897e815727ac14c805d07e21bdc05540a993e2029c5838005015102ae0b380cb126a018a054c9f7119a261c1b18894814f13cc4ef89f0803701f461b8b750442154402c85ef0e0e006a045c49706dd00360068015169d022656d889880cb05cc58040618086010438b402f8dc61dc2013c905121e2542002c9ef0116011404489eb018613d413d80a713da05fc13489f1005e0dc445c80a9014625744a8820b0e62252c01380ab016a12fc4cf832b0d9e018447b84d302ae012c43c8b570d52276431780050dbe02ba030c08b014e27b401780a309ea0dc406180451172082c17f86cf12ba25444bb81090e6a02244f5817f04d227c410c851d0b22278404b800100f206bc030806508fe090c38d84d70d5102d6045802f014622e44ae8731004e1b3c1a140af857e1994333833509fa0ae40d482b6815726f449984bf11e62b8a054c0a3005e265c51b873513e226cc29240a7805e028c34488b90725028e045825f13dd026e0ab899080cf21e43cd8086805f019c2088413005e27ba049c79b097e1b4c4d0402f89ea022c1058371005e0bec0618b6b07ae0f7c1f3827b04be065c4e4846b050a15a44f68533089e07ac17f80ab027902464f889bb077a14e2033c2fb0116082c13d80c309ea0dc425c83e707be02444f789c9050a122451980668123097c4f7402f8d6e00bc25c408f944a2572046c20913e1022e04489eb001e22744f4817681130224005808b04ae27ba045c9ef0112002c2188616811302244f7825f086227b445c85aa811323fc4f7408792de18ac1b2865b062901c603880a9015e2802041c9f713660cfa03ec045009d01b611d836101c9019e061829505360c444ea4065807607a40a6405b8db604ca02bc87900ad01665ba89eb186e027c47085a101d60a5a02bc79b0a85014e091803b05121f2c07c81f70f6101464f789f300a2002c00382f1013a0fb414286ff03fa21044f6841108260bcc4ff852f035e0dec334808f0c5e0c4a028c9e913d6003c1ec404f809e002c02889f309e6001c00789ef00a60f7416d8411082619fa029c9ed135227a42d4875f001e21f43f481070d0618b2026ca27009901464f4874b001e16a44d480cf049227c2027c08b001d01360f6870303de085412a404989e20f52015c7091ada00aa022c04513dd011e574802d812a2b04572402b8056037c016403d920235642ee8ae915ca03b2018cd970bda17740c086bd006100ce6b68d591b2e17743848181005a00c648080f6805b35b46ac86bd05260b4c575402b9ab20af43848d590d7a0a4c06e8480803f194c04f401d966603fc170401b96ea2f9c329811f16ea27ac57680830295003e00789df13e1003e005800f09e627cc4f782851bce27bc003800b001e27b423582e90a5213cc63b8b5f0a3627cc02b8c3704962fa4132806b09562c0c1658d1d03061c1c22a8643090613c46cb854b09ba13946b6801d0e42287402e8dfb0586221c53d835900362ff41ce809f169205e44808607189601445118ae90c6e1af44b38a2703da095410a853b1c2a1c0c4718d751ab22b9200ec9ef000e002c00789ed08d60ba429484f318ee2d7c28d89f300ae30dc1258be904ca01ac2558b03059634740c1870708aa190c4f889e910fa120c2788d970a9613742728d6d13d62dd439e87bf0012168c04f8077169229ec625806715d218dc0d0890117fa0aa409a8d7505c2259c1b3801d1b02360c2688325003607ec320885303b606e40ea82c10aae04ba00ec8e31ada0c0c0f68255042a14ec70a81bd16ba172a007cb5f0a36007410589f313de015c61b824b189627c463b800b000e083c10882ef0906379c6b681391a3a14a423581010dfe07f41428b711bf612644f68be9001e108402d805100720e840358551110e2ff416f878f02d20d5419b8b49152a29ec46b817914462ba431b86bd060a181c6ac8707000e2d7c5728d75169a289c0f682e3042a14ec70a8703065e238c2e38d9705520bcc5ba401d803e27c4005800705d20fc400e89ef025228742358841050a0b4416482c316e20d5c1ac89f30646065c14c802102a2104c194898b0dee06cc13e8213074e026c25484bb02be22bc4d9810c803b002c00f89ed0f0e001c4f78a1d03fa22e41ee82d1003a002c20989e9000e0ba4348868f126e18fc43281cb006100766b68b5f17d2099428d85d30016)) (q (ReplayFast.packedGroup 6 0x27c10e802a802f11ac007898300ba0fc4298823705920d1a00acbfd044227b45f48016800b00144f980150001005e4f78bfd0e0e007a00ac9ef000a27cc00a828513d9000e1f980bd04a1000605280010f7a27b2000c01713de000403e800b02a605f41078289119e008457184bf0b2a012c118808508020dc41f38401002e2b444ae800b13de0a2433e88cf01aa036406d88790f7a19c4374806105ba06fc16889071216000c317858f075a2d02010c01715a2233c47a86708007023411f800301321aa2000c9ef002e036c06c80d5000227c4005807d0512233c11486710282008c1b882ff035e27fc4c1807f004227ac048809703ba1dbc004890711ea242c2c5866b15c61c6c31e4023802e035406d8a16802f005c3de89ec802f005c3f7401d80fa30dc5fe80eb144601d41c540178126033c063800b13de0bfc03e82890e0e013c0028c771a3a1e6c4ae88b90136379c05881cb01ae30dc0328bfd0d1206145f4824d09562c0c00b89f1019e02c446c85bd0ede2b4400e895d1172055c26988f311ee147200ecd591a3a033c063804f000a31dc4f7870700fa30dc344824d17d22ff40398b750ca6027c03284ab1606177405888d910422d843008d6d0212002c4ae80610fee19ac004818501260a2445c8de700f206fc0f2807b152a0c1400e895d004e2b4427189090d7500766fd8071169a35d40238277096204dc31e86f4802f27ac5bb80b90ca6027c4f888d9002e37ec43c87f70e92008c568879500c20304084897702a6356403c81bf0bba079400e830500e200942ce80a1021e20ac0d18a02804b27bc4f5805d07da1c1c68e807d17fa0c340908ae9005a2c74317802502ce2af41738d068183072c06386dd009e27bc4f5800b05fe22e43ca80cc803b01f45fe801d018201ea00bc01702e606ba060c0d3008d01ee6b68a950d7901ce4f880730a7a033a039c0cf01622364063804f000a03442de800b017227bc17f807d0512257445c80d710f21fdc011879500c21e040f880c500e60ee403d820f0199024e4f7807d0e0e033c063804f000a31dc61b8bfd01261fbc3448be9049a27c404f8653073a2ddc29e8b608127033c063804f0fde27bc03e800b0512001463b8d1d117230dc0328689030a0934255809316062d2406087091a0e14a4061803f02e235642ea404f92d2013a060c0c102d5034e2e0830c819f094c4ae84e2819b27444c18a2a813722e4490899f15c501ee45c895d0f361aa43228ae3013623aa01ecb491bce175403d8181039200f2064c1470a2101a60c08a0700d1031e3fb8b06818b02142f380f4818727b40aa8af8816b21e405a40c19ab2188a043c79b010d02f61ad845e816b0fcc43440af88b22b7a056c3db0809029630c83fb13e1028e4f6828902a6216a03cc28903d22c12028c9bf0099008602880bd00f1004e274847100410036009800d13e501661118058810302044f6405b8936016a00cc1970031019e10580668143256c3ef409d840e053a028c0510015024e255806b0cb9024645c880e811f2ff403e81fe80cb2ff403e8c37058d00be0178064809b00bc026403d805e00f2018c02f006100ce0178032810700bc066407b805e0572038c02f02890046017801080cf00bc4a0405f805e22ba02bc02f0859014e017833c809f27dc37687fd0ab10126270828e808b061c4f6402f808a27c43fa802e808b27cc05180fc8077011402740258b920cc200ac01513e600144fb87f5002a27cc012818d000a27dc4f889b309ee030c54f88c10ab900564f782fb00a627dc278802500ae004c00a823d10f200ec4ae86a68077009402b805313ee012405e84f116d6017c02989f7004a01f402b8049017a01e404b84f107be084435b807f05120f5c01d84bf09662c6411784c502ae273c142818312ba26f4469806103720abc2278435011a01c41b5858e807700941eb83b500be00ec02b805313ee012427880bd07be084435b807b00ce020c029805f11a601f401289f700ae0a242438b1902ae2cb2041c08303ce273c317846107d2073405240838512234c448815a80bf0124012805313ee13c402b80bd07be084435b842d095e2aac26284bd139e023a02bc05313ee13c402b841307ba014c4fb804909e2015c209842d098a26f410784af097a060c547823515561adc012879b10f2257404386a900c2031c04789cf07a222e45718681012619144f588a50b1d015e02989f7009213c402b805f093210b4261802507a20f5c26289cf035e0ed4047832b010611ac16484d88107017c4f889eb0ede020a047c05313ee13c4012879b0512060c4ae851500c222e404e405f85fe009202bc02500a627dc27880490d0227ac02b876f13e1015e02989f709e2009402486810f36060c04882ff08d60f9c5a281af12e6126422582ad038a12fc45c897100ae017c047816d0dd6217c55d409d92e211540338b168123014c4fb84f1004a012434082ff0107014c4fb89f1041a27ac278800500920a7c0d78499137a1cdc02989f709e224fc00089f1041a13ac23583e70142145437f82c906a225c445c82530c761bac0b287f709b619b4247405380a627c2040c289030612842be40538fea00ba024c7f906e227dc460808313e100ee3f4803b13d6227443c88708077009418080b9015a27dc144818300760edc1bd815312ba) (q (ReplayFast.packedGroup 6 0x1443c800f000e27bc000828513da0a240fe850312ba02d402187d50016063c4c180170932083c0a98a8f0c36017c55588b9037e071c229843d097602cc420830b1165002e001800510f21e6c4ae87d50d4e001c4f588670bb221a445c87f30fee227c129855b034e002c0ab8a0b11d618f43b58010801700146cb803b13de001c000828513da1c1c6ac800918ee09340018d0713d6347461b806509562c0c5fe8be916ea194c00f896710f2219c3f987f704a6058c6f3806b08f20af4034890112ba1a9c007879b0a06010c14481fd037e01e40db81eb159e27c4625845308720d9c3b78adb15da015c0648a230986131c2628b61012a04fc6fd8b2300a1000e00389ef00020a1400789ed051207f437f87230186028c17488d30822055c3b989eb000a001c4f7800105d211ac4f888790f3625745838869055e23ac3f987f700062494129815903a628fa004c00700020024209841113de065c014828513da002c0078673000e00044f7827b00520024105819704e2001c4f7800500020a144f6846b12ba02d4221843900c206e41b68020801714c40d78027128d0026003800113de1bfc003800113de0a140078007000227bc13d802913da1e6c43c820b00be12f425d8aab032e09c414d829512ba18ac3ea806102ae0964459814d0116073421e8432800f27bc4f9820b0012001c00584f3032e11ac3e08329001a222405f849912ba1e6c38b804300be2aac01184bb097a18ac4f68157029a022c0e381cd031214c401282c9068d004647b864511e609aa005c009000a21e400389ef10ce1fcc3fb800b0f3608b435c400b93da158c004800512ba1c5c43c88670fee002c63c803b186e00543f78009000e006c002803b186e341c68e887910ce1fa463c806509562c0c354895d0e2e023c20c84791bce24e40778a170292134c38e8acf0065002e3c58b1315e9002600289f3001213cc00589ef0a5200dc009801913da12740bf86b313d62dd400e8b610dca35b468e80111bf611bc0b984c706760a2c20a401d98f2001401d8c3700ca27cc00484f30016006c2558b0300d600644f789ed0d662dd400a816902fe1274294827b1ab2379c6cb84831172007400289f3001213cc005801913de27b435989eb0fd22274437401d9ada00fc0928901005627bc4f9800909e6002c4f686b316ea27ac24e8be900c631e401d8277026e312c00e402b836a175435e89670106238c6ba8d1d008d006e4f9820b00c62ff44f7817504421a9405b8b74803327cc00484f3000a029a009c9f3001213cc002846d13e6002400982e509e6002c4f788b90032082c13d83f7006e27b40208307008a06e40e381cd039e0cec02d81df01e2049a009c2e513e60024279800b13de00dc294820b0176126c45c801b1bf611bc31a8161013a19dc0548157002627b200dc9f3001213cc002800b016e2dd44f58205113a35b468e825d002227cc00484f3000a11b2008c9f3001213cc45c848318f2001401d8c3700ca2ff411084ab160601ac005827b1ab2379c4f7849d002a00fc0184009805627cc10589ef0f8202fc05d800908de18d40088053005e0b3c26387c9117205842bd89ed0852055c009c95f124e134a004cc79000a00ec61b806517fa00ac4f9820b13de1f0405b8b75044212ac581806b0a5227ac05f80bb1ab2018c6f38d971bf6120c45c802d1ada004c01a8009032e0aac24c82e906520f7402f8aab089627b45f384bb0216113403a8653094e29741d4809f02d204944808607003627bc0098861055602ac17480bf017603843e1848d06fe0e04033401b96c20e340da85d50d7a259c02688e31aea3474023400998f2001401d8c3700ca2ff401589f3041627bc3e080b716ea08842558b0300d600240b4802d1ada37ec29489eb1ab2365c625801b1b02360c5488853007200ac4f9820b13de1f04294802d1ada002400d8d811b060ec44ee8a910e0a312c0098dfb016e09ec63c80e901c200f40bf804904ea0f340fd80af038100f6002803b186e01945fe8b75044212ac581806b02d235646cb8be70ca6347401e40398b662d842d08d1d0079006e63c8005007630dc0328bfd13e6082c4f787c1016e2dd411084ab160601ac2418dfb1ab2379c68e8030801300ac4f9803b041627bc3e0801318f230dc5fe80b716ea08844f58063002a27c404f80090ca62f9c02480411896154400d88e116c23184631806d01c20444392806f02261ab201ac02b13e600ec10589ef0f8200b40098d6d1bf62ff405b8b75044214a40318c79186e11ac2318a21007205fc024804104ea0ea46258551006a01644708b61075e264c122806d1482038405580ad027500e64f789f3000a00ec10587c108d631e461b806517fa02dc5ba822109562c0c0358d5900c6365c5f38653013e05a46258d1d007900d62418dfb18f2001401d8c3700ca2ff44f9820b13de1f0405b8b75044212ac581806b1ab2379c68e8030805b001401589f3041627bc3e080b713d615d2015c9f3041627bc00289e9001e002c43e819708d60ba401587870532017417c898b13da08d41468055022222e44f883f3022a226c1f289bb01962452015c005001e27a437289ea804f00d401c8006804b27cc0c689b4804727cc13d820b032e06ec00680bf0932017c25f8879010d00864f6862f0101007e5088c3709fe) (ReplayFast.packedGroup 3 0x27c44ef8005000221e43f84001800a00244f680070002000c22a89ef0306003c020825905d211ac43c895d016a01dc01081d313e2219c45c87f30fee134c0ac82530c8a15140b7810501e5000e0028007000227bc00489ed0306000c00788790f36002c4ae843b00c21aa430d8259002e27ac2ec8867040a1fcc3fb889f1172298c31589f109a6069c47988f70c7a1dbc13586448017257431d4009800e000414289ee8007003c003800113de00ec61b800918ee0a140fe89ed049a000c43c800b002a27c45ba801702a6257462580790d4e0222005c0030f36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a008206400000040000400000000000010009080000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a008206400000040000400000000000010009080000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008206400000040000400000000000010009080000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 79, 84, 87, 100, 154, 174, 202, 205, 206, 213, 219, 229, 231, 235, 250] 0x40008a008206400000040000400000000000010009080000060000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
