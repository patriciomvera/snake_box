import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11b806))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1181c7)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b454831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842c851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x79072)) (.fork (leaf 0x1da2f4568a5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c668cb)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1d6394718c3)) (.fork (leaf 0x104a07) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107147) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e434839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d239434865)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc56831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb355f2bc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f859) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c434831) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec5582b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be36c678cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b859)) (.fork (leaf 0xee1cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c45788f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13583a))) (.fork (.fork (leaf 0x101153) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1822c457891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x109159) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1161a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2dc53897) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d63346588b)) (.fork (leaf 0x10a169) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43d86d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10815f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a472869)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10c147) (leaf 0x5602c)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x121812))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da39462865)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x101147) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43b839) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc578a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xce19431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2cc52835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc56891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb255d2b8)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6a054)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x118629450))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10e195) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043e879) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc48831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6565234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742a81d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x20220438841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842c821) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45282d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b63346588b)) (.fork (leaf 0x104169) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d6394718a3)) (.fork (leaf 0x10817b) (leaf 0x134838))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59833) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xd219c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x10415f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10a131) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x109147) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da394628a5)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa25449815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e31c61847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2b44688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1ac32863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61d439863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1da1b42682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19626c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f851) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c428831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6704e)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea39452865)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x118a2f)) (.fork (leaf 0xd619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc588af) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x2022043f879) (leaf 0x1358ba))) (.fork (.fork (leaf 0x103153) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1822c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d64234)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ba1742681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x20238460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x120810))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd619c32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c434851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459833) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x121892))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea394628a5)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12222408809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae31c61847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1622bc54831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235462855)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x104159) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d18f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c43786d) (leaf 0x12c828))) (.fork (.fork (leaf 0x104147) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xea1541a815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3d85f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x10716d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10e1bd)) (.fork (leaf 0x1021842e859) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x73066)) (.fork (leaf 0x17a2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10317b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1941a825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1171a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x115195) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x109153) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16e2cc53837) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154e3d587a905a914fe3808a3a8a7b1be451f4309861214e643e8b1e8a6b2c543948bb90e4d14c65638ad11659145e59082190a2d148e12e82d884f7368c13d8da48a3705cc27d81ea8a33218455989de8a2f15ac2ab4515905a200a289cb1b070e2df41c14511914228da1c3c3871635027e04f8b168a1f154c590450b86620cb41694465866a1192281c17308e113f658b816704d113de4948bd3124d138656a8922899b26c44d982d4898b10e4250c5810a9d12764b689751659126e2c18b1688d324c4234446d92ce25845964469926a0b62232c33305a5115e58b8581013a097a229c6d313661aaa225c765176a1d7a21acb171642153c02e825e8847047408f82d68843217c50689e0883f2c5c1348b6504c9107604e8b1688370ed41d982d2883310344ac4415871a0e4c16b44139fa23f821a6c34d1c1510461a68e08881f0d347034407869a38121f7c34d1c050c6618c8d1a87cf0c6468c43d78632345a1e0c3191a290ef618c8d12863f0c7c68643bb863e342a1d7c31f1a110eae18f8d0687430c7c6824323864633ba1cdc32319d90e661918cea872f0c8c674437d8646339a1a2c34519190dee1a28c8a86f30d146444377868a321a0ffc1ff18d50cae1958c5a86eb0cac62c4337866e3132190c33718950c7661e831d064230ba1b8c31d18550db658586c286af2c2c31d4309961a0c22179cb0905e50d4e367876280fb01f4169435185ba18c4315434f9c3e21f4710434d9bfe0004700434980ae2c6a19ec08700fd0ca64da89b705a90c9e1ad803106c50c8e67182e919c90c7e6808d0302eb1b6c58b8175163d0c6e6788b5d19e50c6668782ff1a21002e649800b064a0d14664831918fa323464f800b1996329c6584319997231cc5a98c7480170d241a68345191e0c94640833d18e20cac630832906360c7c19183270632002c7ef8fdd17e1002e0058bfe86330c646064327864e305a191c32318490c7e18f8c3486370c6c62243298652314a1a6cca319250d266538cb4863b0c7460c82db18350c7618e8c1c868b320c17c8c84864b07fc19e8c6e83ff0d141a4832506420c7461f8c41187230b46178c29183a07fc60d4349866e313a1a2c32b18b90cf619e83370652314219ec32b18bd0cde623800318910cae62a82dd18ad0ca618d832518850c6e18f831b18650c7e191831f18450c8e193832318290c9e19383291fba3f6c5f7432980162ff2193c31918150c9618d832118610c6e18f831b18410c7e191831f18250c8e19183251fb63f645f6432580162fea191c31918110c8618d831d183d0c6e18f831b18210c7e18f83211fb23f5c5f5432180162fe218fc319180d0c7618d8c0f063a0c7c7ea8fd317cd0c7e0058bf4863b0c64601431b86360c747eb8fd517d10c760058bf68637301418ccb0d1801002e5848bf2801300245cc800a862f00245cb800a862b00245ca800a862300245c9800a861700245c4800a800f00245bb800a800b001459e800685ff001459d800685f3001459c80068007001459b80068003000459a800285d30004599800285bb0004598800285b70004597800285b32c3c5858b2885af2c345848b2685ab2c2c5878b2485a72c245868b2285a32bf400542cf95ee002a165caf300150b26576800a858f2bac00542c595d2002a160ca8f00150afe546800a857b2a2400542bb950a002a14aca8300150a2e4c8800a84ff263c005427d931a002a12ec891000d096e41e800a84b31bbc00342578dda001a129c6eb000d093e370800684971a9400142358d46000a117c669000d08ae33180068453189400142258c36001a101c5e9000507fe2ef800283f7001c2ec800483d3001c2e9800483cb000c2e7800083c3000c2e5800083b7000c2e4800083af000c2e3800083ab00242e2800a837f00242e1800a837b00242e0800a836b00242df800a836300242de800a835f00242dd800a834316cc00441938b5e00220c4c5ad0011061e2d58008830b169400441838b2600220c0c58f001105fe2c6800882fb1624004417b8a3200220bcc517001105de28a800882bf144c004415d8a2200220adc50f001104fe2118008827b1084004413b883e002209cc419001104de194800482530c9c002410f864a0012081c323000903d6190800481e70c7c00240ef863a0012075c31b0009033618c800481970c5c00240c985b60002063c2d90001031616b8000817b0b5400040bb85a6000205cc2d1000102de1678000816b0b2400440b3858e0022058c2c5001102be0c48004815b061c00240ab830a0012054c1830009029e0c08004814b05fc00240a382f60012050c179000902560bb800480fb04fc000407b827a000203cc139000101de09b800080eb02f4002407381760012037c0b9000901b605b800480d702d4002406981660012033c0b100090196057800480c702b400240618156001202fc07d0001017603c800080b701d4000405580de0012024c06d000900ee0358004806301a4002402f80ce0012016c065000900ae031800480530184002402780620002012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1bb600082e708560b7a2c8cad5163e2b6c2818b16801300242c846eb865e2c6a229c2e908a513162628b20838f1e4c1a841c5962a07145ad81c68b6b16d408c40bf85f202fa2abc5571641153e2a78b208ab31564590447188e22c7a374c73116290f6e1ed8b1c8dcf000442646e593fa2c7a371ca05163d1b864ff8b1e8dbf0c5457746dd800a224a36dc9fb163d16a65018b1e862f0c5c2d440e381c62c4236cc80516311b5e4008b188dab242458e46d180020b7a366c90b16391b2e174814087b30f6458e43dd87ba2c721efc3df16390f861f08b1c884b0c2c21246c985fe1bc2363c2dd00fd037606e8b1081bf037c58840e181c22c42072c0e516211b0e16d803288e711cc58f447b88f62c7a23cc479163d11de23b8b1e83170bfc0c5451d862214720e5c1cb16291af60e28b1480e3000c03841c183822c5235cc1c716291aae17486aa84c7098c58b426584ca2c5a130c261162d0b3600382cc84cf099c58b438187022c6a359c72d16291ac63938b148d5f1cbc58a46ad8e522c52354c31715f10e261c48b1a86ff0dfc58d46a780122c0a352c80716311a8e5528b208d432a84590465d953e2c822a8c551164116e616e862a891f1ffc58c4489801216e21ccc489091e2caa19bc399066e335c6678ccd1622049219bc65d194e32ac19b8c928d3f3b0c2e68ec48d3b2c644008bbf1009070e0e18b148d370ce419d82d28d330c1418184e1163d1a5e4a98bd512b11a566a887711aa5139e26a84e714d614fa28dc43305a500b602a802d0a350d4e3b48352849f112c127876d05b11a4e5358a3b17ae28ca32dc65b187519363268fa48d2319347d1465d8cba330a325c64b18cd18f631e8c768d1f297451d468d808201541ae468b84e209bc16b82ed0c320d8a341cf7f1f021a0c2848b1e8d13090c5af82468d0f141427a8b2a8d073dfc5368f808d0339cc1ca8e748cff3b0c49b8ec48cfb11d44bc8687022519ee1ad80f306b919e63be820d05b2001416b46779bca11d46f146759b66365c6c746739622037c5aa80dc8ce325a44b2832f06b519be56d8ad5163e0c0c23d466d905a1ffa335c811100119a60b984788ccf0d8c5a0835e8ccb05c458b466388da2562330c933125e2cb2250c4a11641039e58880e71682038a32fcb1704da099a2f6c5010322133a2cfc6fd0e0a0b5223ac83116310fae2cf8b20870b05642ec4379962a056414d81c2864b0fac49b8b1c86470e1458d431f8e2a1c5c16a431b88ea2c7a18cc2db0bd907fe388870905a905660ac86c11629002e18d865f06320c7c1958cff0646002c64981ff19360de2005cca7064a32c4663800b19c1197e3238d28863734f469d865f1a560c6c696465f865633ec1dd83e70737191c693432b8736197c32e8cc706560c94659465f99ba19746608cb919b6333c5ac8ccc8cbb0cac1bccca7195d0cde18e8c9686570c740ff8c9c863b0de432e865f06560cdc32d831c8cbf192c634465d8c7a31e232dcc3700b230e232ccdf1000e37ca32bce2d000a38ba32ace3b116a38f2329ceff12f23bf2328c6511eea296c7bb4651962a3dd42758f768c9b3e842b78f9e86f73f0418b8fc2868b3f240048fca864b07fc65083450c7a0c9463e41ff86f6193432581fe8c9b18f463d464b98c62c440498c648c8f347458c87191a3d0d3e58d8e211c3e0d3c1838b1e8c8709c4121864181162c4212fc25f162d18f6639809f18e918ee42f890e891b3d4c2468f548c73278c5e789e48763083c595424f8eba093c3af43a787620e9c16b463389d60c9a316ca9d164109a61348b168c5301d403682408c4f28d45e08a3c8aab155459046259636105416b804d0a25188e5908ad513522a72310c9a113460b5230fc72b162918763818b188c37200c58c456f956e15bc590461984da09bc13982d70746181c5954617842a085c16946159566265c552429f90320a7c58a4613819a0b5a308c4d309b22caa307cb2b055e09b4132460d969e09120e4cb1503222c540a881ed0391182e1378151048d15c62b88273048518260b8825e8c0f134c1d283628c0b120c24282d68c07112422382d28c032c6c1c28389168d17fe58e886112ca2acc2fb45fb963a242c5e7890c8bf310541ae45f7920e2c722fac26f04cd17c612f8265014617ae13882d68bd3206458883ff0bcf024406f45e5854620022f1cf5314223d522f0c94512920b622efc415070d17764a2894312920b643bc8b2c8bb7292444f8a348bb309045a5824480b3016458d45d7962e153429d825e850b368c1428da48bab3a644798e9a8ba7028416b45d1913a0b522e7c89d12a9173649f893b05b1172e4d689ab05a90e0e1c18b1a8b93355c6b645c79b4609d46d245c592562e9449245c3921e2c7228bc42f0a2d170643e89fe8b7f1bec35a86aa8b7b3e241888f8a8b770acc08d45b792ee13da2dacb51022916ce74a8eaa8b633c2c1858f0c8b573eac2d545af970e155a2d6cb1b0a020e0a2b9c5731f6916ae2b98fb28b4f282c5048b2c8b4b10a42c1459f8ab22dbc2a7459594022c7a2c9c8611639164656788331605163e58d84f90709163658d85010709162e2b682190aa916263c886aa8b072c842c0851689e31dac3b78b2c89a30c4426844879ea6121c7aa44d189a211fc278851c8af72c5439c87450e5515ce7d783151f61) (ReplayFast.packedGroup 6 0x4cc59546d9891e2eec36c47df962a13740ab87df032e070a3efcb1509ba055c17387dd03851c2e385870705a91f760ca82d28df71bfc37d82d48fb717cc18c442b885a10ac169444593722c8422289af163d05be0b786ca8fb305240c686ca8faf0d745bd83608fab2c743188ac50fa118ce19386330fa7296c58a47d1963a21843c647cf90aa1b9a3e6c8110e02202a3e5c2d30c2e05023e4ca0d141e0b6221fc43f08721f1e55a865c8f8b15b42b7865c8f871c045258a3e8a3710c428d45e796220a6c2f342b5855a0ad459547c1904a203c30d47bf964215b410f85548b17162c59047bd8446088416947bb96220a6c04280de8f7311d4247443785ce0b4c0a58437044205b436547b78886110416947b383822d9c0e147af83da07c416b47ad81220f6a3d3c2ef09ca0d6a3d2cb15053605240e147a396422acc4cf865c8f4300e40cd86c28f3f024458e479d934a269c16a47979166254a200c96908022c723c7c96912ca2c4426e804306b91e3658e89650bed1cae58c86f510221a92394c17108e11c9e7ab863c8e4b3cb47a447219e5a3d0a207cf1f1de6103a38ecec91db91c6e74f8eb88e333a7c75947179cf23a321a7c34f1cc51c567268e628cb3393473446558cb21952384cda91b7d1c166d48dc48e0716746c946fd9afa364a37bcd7d1b3114362868d6c86fb0df46a446799a62352232dc37d1a85194e6988d428ca319447ac872b1e811946326872b1e891936328864d0e523c82328c6531e5d1936326840f0e4e3bd2326c6470e4a3b7a323c63f0e423b2a31fc3ef0e3a3ad21f7c3ef0e363a821f7c3af0e323a3a1d7c3770e2e39ea1bbc34f0e2a39921a7c34f06ee0ebc1f78e14869f0d3c72743778c1e0ddc3848dd68c1f16fc3828dc08b7f16843818daa8b43167437e8d948b3b167437b8d7e8b3b143432d8d6e8b132dbc2b38b170ac2183a286c3bd0c8e35621dec37d077a351219ec2dd0026106c19e437d87420df4699419d963206440ce866b162900ce007800d05b6014c285803289df1ddc102867889471c1c4cd82e90da61adc2c4441785d2269c3d485be8587262c31f41a38586068a1fcc41707f10efe20b83be8627105c18944138a1a13ba1fbc5a109450dc62d083f6861f168418742f58b3a0bd218ec31d197a0dc43288cd487430c741d08413197d16f62de864c8e631cc432647358b7a1cd23c5c7310e691e267a88f648f0f3d3c7b247859ea23d8a3c1cf4f1ec51e067938f3a8ef33c9c79c47759dd218ba3b9cebf1dad1dae7608ed48ecf3afc76a47659d2a3ab23adce971d551d5e7378e848ea739c474247519ce23a1a3a5c4071cb1195e32b8e58869b372c1a647499b9a0d32388cdcd0e211d1e6cf8db48e8b36846db47419aea362239fcd771b15002e0058d648e73002c6b1431d8e720c7464c4739992a32b21a2cfb906890f9e7db834487773ee47de439b9f6e3ef2195c32b1a990dd61958d4a80170cac0058d4e866f0dd469a432b8e720e6c1f383bb066e0cac67e473986ea34e239bc3751a6d0d167dd83448ae73eb42b9464d9f3a193239acf9b0c991a467cc86908e673e5c34845bd9ee616f2398cf710b79192e7b7864a8e5f3db4325463d9ed618f2396cf690c791cae79586538e523c72317cefb0c5d104677c84108b633bdc2d886531e0916c62d88f128e531c9c3948ef10ca63c02394c5b11e1d1c9e76d87259d8e1c86758871d9d3a1c6e74587199cee1c5e7308715869e392a203ce1b080d195e70e840687af38641eb43c19c2e0f0232ace13075d0d3e1f786550cae38441a78e228caf195c71846558caa38fa1a6cddf06991c466f0834c875737741d546779bb60eaa1cbcdd9072d19666ea837687df1c241f786591ba619dc6f346598cb237d2384cdbd0e0b369c381cd910dfb35ec37bcd6b0cb73554323cd41077b0df469743a199a60dc21bec6510c8e0ef41d08cf519a20df2323c6471a41194665d8413992a32a2190cc2906410dee6138320868b104c1a2837b1f8d0d161a28fce8827104c328837b1f8919461a28fcc8b7b16f47c386511ef916f62de8f908c97192c7c286511ef5192e2de8f8e8c7b18f47c186511ef118f62de8f8c8c5f18bc3298f088c5f16c478b44118822194c78344118b623c52207c40f0ca63c0a207c5b11e21101e203840f069e38aa207c6571c71101e32a8e4687af0f5c203834f1c51101e32b8e3687af195472243c187820f5c1a78e2687af195c71a43c18caa390a1d7c3af07820d3c71243c18cae38ca1d7c6551c810d361a683af0cee37ba1d7c6591bf90eae20883ab0cee37b21d5c6591bf50e5e20783970cee37aa1cbc6591bf10dde20383770cee37a21bbc6591bed0dd61ba83d7066e33e41d743758c8e34921b8c37107820eac1cb8cf686e3191c691432186ee18f4325837506420dc432d4619808a2c4221fc43f133a2c7a309ceef1dda184c77684011ddd184e4b48b1c881b103458d42df84e218620d5c00106c60c9c30982de835306a40d580ab0bf117764a385dc8be317c458b414185d206640b681408c570b74317862a8c772c744a0863a8cdb2c6433646f3947614262848b1a8de30ba4216814b028101fe16e80c1013a01fa360cb1514961b04397460d84de0544306860a8ddf0b9458e88631566242230ac615164117d658b81670be9))) (q (ReplayFast.packedGroup 6 0xffc46341bd85ae108c48c89590802242209dc13b032a052433286ca82772c6437a869d0c362a6c4898b190d3a2c5c37a861b00f601e405888bd047e060c137892111ee00740018b190dea06f409d88fb073e2c6a09dc13b07960aa430c82ab112a0fe43b485cd07e90f2e1d683ca92430b5c48fc0eb021e1802489c6650d961b0439d89129233103458d804d070604f41cf8b2a921b254c3cb890c87970d741e5835e8ccb2c6438086d70cca2a6c58f8a6b12271f0c487c8b3121b22c42a944ad80f601dc46f8177854608fa09dc3ad07fe00fc1ae40b5909e165c2cc85290a8214cc2a384af095a129c05a84dd0d96051458a890b0d962c5458c813b102220641218b11030618441ff83e511d219ca09dcb15163204ec09e81771656060c45e86f50c3504ee47d81590275242e58c80b116321b6423a865e81631e5458b865f04da02c4121490990320374483c03f162114d609e8177165504fe1598b1682772c5426a8a5b16321a7437a853515362a5430d861913be22f41788183106204ec30840b589ba2c5458c807711be090411f818301460a7c05a89050c2204fc09c83e505ae1bd430d8b1708ea0944089804d1635241658c89018dea145247dc697081a2c6c46ec3830c02013446e48f7965604f409c83e505ae2c6c475c383009923a601f82d691cf2c643ca88e590221a72471c40112ca0f6a470c163162d237e03b8ab516321e5446d8aa7132e2c7c33248dd81d60b5a46dcad511ad23664cb88ce91af2c7c46ac8a9162d234e0ac86b891a3204440a86bc82cb05940ca86ca82a7054c242845c919f2b5455348cd8086138c1ad420d9642120435042059aa2354c102820d05ad232e17784d506b502960e180a50d791f4e26e87d2919308fc0538242918f0bac1b148c58242048c59548c3828a059436548c1962a1afc52586ac8f7f2c8446084490f7e180a460cb210ada155c2ac821d08351efe20d87be860f0c1c58d43a18742049245ec47504cd20c61ac8b8106c1196e2b683da8a1b1a0c69f8b111062329c32d85c9109614323fbc37b0fed1cc61bd87308eeb184c3ba440f90a6184c207472786f61c9a396c37b0e59193634188530c260c843ff864d1e9116c630985b08e6f1a0c39b46558ffe19521e0c7ff078116fe34183210b7e37121ebc7ff07ad1d2e3ff874a86eb1a0c1ba43378d060cda1bec3210d060df2195c68306550fbe19087ff0d060fbc75943778d061ffc1908376869f0c8434187ff069d1c0e34183210e05168634183210b4118fe19087ff0d0618fa1d7c3210d061ffc1d78e8c91770c84341865a8c1f1a0c190860e91730c8434185bf1b7d22de34183210a190ef6341832107790e86341832107410c7634183210639167634183210b3a36623a0c00b0e811cfe005873e8f170dec3c545bd86f616f239ac37b0e69192e1bd864a8e5f0dec397478190a61e023bcc8530ef1104630984108c5f184c775862e915f214c79148ad90a63c92454c1710d95229e58f88a582e6099a44fc5c71b61226e5208a47165922660728b3f01c5225e36a8bcd0d99225658a86e9175e187a449c0390fad224623a8b170432107a447cda305263692388c3071255195e1c9803f06c10eae3ff861310a60dec58b8d8f0b8e1bf46d687051b920eac38883d70cae39543ab8e6b0b663a043b38e930eea3a9c3bc8ebb0f063b443c58ee50ae610444288f250b563cd43998f4b1ebe1cba446c6f31476222e5358b1e9113056435f8246910f1e7439c82d4910b3d7c7b085e31e7e3d1a441cf531eaa285450b849c91030c8434183bd0d2a172243fc99f0d4521ee1ae8879871e0e445954873963609c4137862510e31054180838890df024404985f690d7228c434c96512a9219e58880e116960392432c08b04e2091a2f3cb1100860ffc2f348378aea20da42ecb1b0d023a0242dc5730e6616ac42845dd9422125c58f42c185821772427c09116211ce6559885713bd002e341873910b634fc42c884f0015216e1ba800a90b307d469548539e32111478d468399e20564679437b8d062c6a190c3210c320dea428cfbf0689213e19b832a909b13e4267484b8d2a34b2424c4f908e1211e0ab81c2908b286c50c82d887f70fec2018b2a824b333c0928ccc9083014c4204843933e2a9a420c0370d8520fe18186d0907b15742ad483b8b02156a41cc76905b120de048881e906b3d1c7ad431d994e0c72418c37b008a0c82415ce7d01bf3944733402f81c600bc06f41f59aa207d46a9482988d2171427b886d0c920b62413cb1f06362df423c48219e623d1a1f3c08b05121a221cdc39b07cd207e0ab823e903b15ac2ad45e19d861784762481b8b8608bc2fb4809933e21845248252900f19844954805813602fa240cad50b0e2c7a23fc48108fd08ae495822b124504c621180e08257333c666812b02620b5a401c6ab05a9200675d8ed08103020436347ff9c1a0bc470747fd85ba0b4a182c3050da11fee35682250d5d167e2cf8a348ff33cd47a58f5e864b0c9416b47f78f161cbc2b98733073616ac1f3447f88fe2caa3facd811b2d094e4ef825313cd1fbe2b685508fdb135c2f647eb8c9e16e2178c86305e22c723f4c4dd00860d6a3f3c26316c209923f2c8110dea202a3f1c2c516591f8658a867b0f5e1af209ac7ab0df61f6c2a94133826a) (q (ReplayFast.packedGroup 6 0x2c741ff83e0897307840eb863316310fce5888b1d109e04f2189c1950292125a0c1c0570b5906062008954827b0ffc1f183df10c60bbc46b4139881a21ca05acb1716360cbc265818081632c7c3718bb50dc1024e58c85990a5215042a380b10972024c09e8a9b0f2a2a6454a8553162e2c441098b1d10d62c6c1978415058217640c1826d016a12bc25386110d9622a409c8175163e17041c440b5963a2c6c1978213082a02d416b803f06be0a9c431840107e50b060a7815913c2279443187d30ccd060658d86cb115205d40b18b1f0b521b8420a8a7d10fa180209ecb11030212e40588b1d05d214a42a3813d10d60b5434e87d502ee241c2ff413d830214a42a382c1062604f42008959081a14d458d8b190db22c5c34e88e7105a05dc06880d7124d14d616b88e711bd04f618985470a8202c40c08093163a04f4431853506260b0425788e711be199616b803f123114d658e82c10d96238416b803f11aa2c7c49084d5123104f618985470a8214a40c082c10b2e166409e84af0d96239c47085d905ae060c01f8b170a6a20c209ec13d098e0c9c47388bd05ad04f636588e105ae00fc4738b1710621764136813d075a1e92128cb1b0d96239c58b85d904a2047c3324927809a16d2490cab3132e235a48cc2a7163522f61098b168f4b060c595453584da14d2189c5470a6615040588181163a03ac09b8ab3062612bc253847b132e125e46d8aa685832c540ca87a48303024c0588b1d0a8214cc2a3814f092e10044b2860716222c7455982c1062605145888b190db201dc0c0460782922c5224bcb1d156601dc46c8b1b12b210344aa88b5163e209c09b80a90c490c4e37580b485832c6436c815900ee129c52d89e5132e051423880eb03031a7445e82d70462047c48440a38286010c20a835e8127024c54d8a93152e210a049c8dd0dd602c458e8b190a82151c0c0807700f6235458f8093080225944b3896116220b0458f807701622c642cb85990a52151c3ca85d9162e060c051826d1636105458d8313007e0b5c07a80eb0c0e02d459584a70c6d0c4e58e883110c60c4a160c6d9105e208c2d340938a8e150458c818100ee01ec46a8b1f02ea12e40588b1d0a5225544ac8b1b12321eac3ca8a950aa61bec58b886b0406058c0b684970c36112c3ae8819102e1da453b823f16220b0404986cc92332c640588547030201dc29488e70d3a206411f8b1101262c7455989370d99241e0498b1091d72c5426e84ac91bb2c540ca8b110f4b010c26e87a4910f211400182d690ef1f5c01f868a8c6f04e41c44497952a2c643f988231412282c18989c10d5212720c0c181092e15042a381810d96239c25780b1163a165c2cc85290802259458885d9016a060c58b88df04da0b5c01f835d027a0eb459544979636256420685410a8e1b2c47384bb11be105446e4181830212e405885330a8e2b5458e8b19028a24dc5598aa70aa621ac31b84a710ee21ac58880b505ae125a43bc5c31636218c20a835f06c62d0458846379242125c4ac840d16361054475463390221bec36b449788022c4401f87cf046208b433943718f2a2ae45534181963e02c458e85290a8214cc2a3818110c6218448c86cb095e12ec238847901d6125c16b8b1b082a249c5884181963a2acc31b8907028a2c7449b8b1d12ca2c442008ab3002e1b54049887702b204dc0c0845505ae277c01f87d30c660d74179813d06e20bda43bc4790636129c07582d7007e0d7402480dd10ed18de58e8ab3163e2c6436584bb0c3a11c423c88e701d6125c50a8a1705ae000c42289490b861b545888637110d249e01f835e92332c7c2a08533028a242c23880eb05ae244c2008b110cae2c6a489c959081a1892485c4f91635241e58e83f3926e170a1b8c37107e512e60588b1d0a8214cc2a388b10971237e58b85290a8e084c58848d793c22ebc4f34313963a2acc58c8a09141624dc18985c30daa13745888b150126239c37a888782ee186c411882f08d917e64738b1486272c7449b85c31622100405a83128973215c0f081e50f3a0ba437384b900f612ec15444b9897201dc0ac887502922c542fc8455104e2c6a2fcc1e103ca292c44344b990ea235a256c04303850c4e47482a7865e17e2109c14504de1762108c03f10cd04ee0a7823e825b02a418d40b581ea043c33340b1827612ec4278b190b2e166429485410a66151c2a280b1027612e405a884f0a52151c4838b1107fe2c64153812d09e62c6a096c3ff003a006c211801711ce0fe40968b1b009a140427c839306ba01c434b8771081a08441c3831304250a9e58a83f90f2a19cc153869c816302c458883ff095a2ad448588df028a1b2a485c2d711be03ac09b88d9063512b625682d701ea0f6c47dcab3163613e447bc8d9163d232e43a86e690ef08b43e740b18f2a12b458b82d707d20f9458d84f3165602c4136807704810c4e1898308825b2c44096829701b904ee05a884f0b2e166429485410a66151c09d86ea8557269415542a990ea0aa23e7cb1704ce2d441314665809a19f2256c1450d96028c12043f982920fd614d823e827704ec58a819502921b2c46f823f05362c421e5c3ff0fd10aae44e87ce855321dc23841bd87fe232a09dcb190e0204ec3ca866a827704ec58c88191622232412184ad0306242c0de810f11f6) (ReplayFast.packedGroup 6 0x2546588808b01cd20662a1852f0a4e2c644a8895b1032190c58b497b9e521c947b087350ae621442d587330c963d6c7ae85e31e7e1c824bccecd12df22bc77085b092b7008400c861b08ea17c44abc09b162d0a7e036829e92a31c0458c47e78042006458b85eb01361f9a4a7ca151ea925363f38b16920701b403a824280d301a4037824290731db441c4805804200642f58804853f2c6403a806704860a7c49648ff91fe240c4ef425984b20b624a5c021003e00642f588d4919f027c46743f19d860fc4762412b8042007c0958b10910b3ca47988f4d0f121e2c2b988510b561ccc442872e92932c5c2938543004200642f585d91621251e55f86a8928b0ffc1ec49438c42250642b86e686ef34ac58a8d3f0d2a0dda38ec71d081d24ee458831e925b186c489c47504c9174645185d0890b2c7c242816b104d226644c8b1091fb29ac0ff8a3291c3043c16b48df847e01ac12248dd9b2e36b21d0cb11194e0e823fcc8ad0ff1236e55a89e6850b0ca445886e684f70a1413d8b2a91ab108c40245eb84de17aa3c6c8790f19234e588804305360372467c0bf117b09c458b487d88e203bc23c48778d76277a439ca6114e2198240ac8b112a91f561d982e5065a20fa3d2cb190aa6123a1ccc12102460e6421145cf92ca21ac2e782d48d7325dc34b461595aa1852346c40d0d2d163e181858e8c8b124c59545398546145628a8b18860f0c1c29c460786be2de41ae4541962225943cf431389aa0a9a117c4d510ed00c6018804901b904f6103820b165502a606080c305a5028e1fe8b2a8127267c2a285330a8214a404980a3162208bc09e8607062602a2319c401098f19ec26340a9963e056403b8b1b065e209c0548b910b26105416b803f0c660bc432b8401122518ce19789df096228940c0835c8c0f2f741898607163229ac3e188b31162154c46744c78d1a0b5a16fc40112b109464568f34827b2c4405180930a8a14a42a0854704a22a6416f84cb0279094658c869d0c8a05dc14f8091120e2c7426386d9101e205c41784cb11aa2c7c5048a0b0b4e198c236827f0bf504f658c86f50c660c4c46a8b1f1412282c35c861b104620bc09e849d14ae1aa412889670f4904f64ac866302791ae63ca87f302ee203c40b8091163a12743318a770d4d19164088815098f2c540ca88ea845f2c4404985290a8a08bc2638313029e05240ac8b1514b2277c28c87d48a6b204c52a86a8898f22f42a2852901262c441748535163208bc2a285410a52024c588887d0a8e131c55a8ab30f3e05dc34e44c783ae2a9c35c82f10d3a131c4738b15032a236a263c4c702ed14d616a88a310e502d648380b4845f22f42a285330a8214a458c8093162221f405182e90a8e2a4c54b88d311460b5429a8b1b00ee265c58f882709f202a42c9847105ae0c1c00188450c8a249411785b891a715142948093162221ce43989548a6b265c29a8b1e917b15142948093162221cc2e7487d90c621ce4b2879f0551218e2e789551146154a3eac2f1064d1f4e04885fe8f4b2c7419382eb05ad1e362698611118a0ff42048424827b100458e813c8dd72de41ef46e1908a1f2458f868b82e2209a332cb1f09f611c22e0cb1f09f611e22c9c49514222c7a29ac69d11aa065458a88e702ee131c0488592898f0244483878c87e704445aa8112858f027c491416f833205ba154c40112ca0f7a0a6c15913b9028e4cf80a2829710641c340b5813e16e2051cb110b82028c05a82f102962c540a788d6816b028c33285c1016a024c16f8b190b2e166429485410a66151c2a2814d00f6131c25d861d11ce17641638a990aa60aa458b42c7954e1b6436b82d110460fcc0bb8b1710c6024448388d710de1b541638496829b2c64370414b829605344f042df962a0654160c29b11d50aa615481390161028e2e080b501262c642cb85990a5215042a3854505be15142948093064e170405180770b820ba405a8093163214a429985470a8a14d4345814f11ae215c430855305aa1b6423a825f013e16e447e8955116a2c6c20a82c081472c540a5814d13c2218426e80a308021bac3f442df91ba239c2ec86b90d160b7c370c6cb11aa05d458f88db119e1b8443a855285bf01ec25784c705be2d041af841516351ae658c832711ba239c4b285cf0aa62a9c46d861d0dae21844378176864f2c741f08b4d07b90b7e36584af06c60c9c16f8b168d172c6429485410a8e18cc47088bd1022051436b861d0d9519962e085290a82151c1788665117a2c5c0b1868b0d9606542fc46658d2e0bc44ac840112a622d42e086b911ae135417686648d732c540ca804309ba19ec16b868d0d72234c0a589e08d17050c0a388d7162918ce3ca88bc8b83024c294854506272acc189449784da09cc200896508da0c4426a8b2b0d160ea443b40b5812614a42a28497156602d224bcb1106272c741ff813d81220f7a05acb190a82151c05a879509720c4c58a40b583c2075c0498b190b2e166429985470a8a14a42a08497012614a42a085470a8a2a6458880b501220fe409e8b14816b2c5c1098b1b163a21ac1978415058202d224bc313162a1b6437d86d70b82125c58c86d908ea01dc1188266892f132c24b45c187e621ac588829f08ea08fc1218077162e197c1398b1b10f20cbc16040a392aa22d40518b1a8a6b)))) (q (q (ReplayFast.packedGroup 6 0x281452584ad16291e7e559879e95bf17742394adb8e0a0e5a56cc1750eb92b5e5028a3495a72c8455a89ae959f2dfc1ac4acd89ca070a2bac14f0ae92386524899f146901ce09b80af05ad0126039804911c12a064308a808287050c3654ac995922c7c7d38ae31f512b267d385871f511cfe5438d730e7d27e66ce8674852705d42c389f9104d060e0c18b1a85070a0c58b428f85260a3c16b4a879ace086c6b4489f962e363c6cd889e8437086c58b48519af21d042e38747069a1d2c3ab85b30ece1cdc1958d731b0a366c6d88dc70cee22bc7358e811d263a9c75d8ed1132618bc3c1878b0ae621442d587330e5e3d7c7a585b112de292c76681f51d6e35c47518a93150e3a42561c2a30c352af602083930c0d2ade02082a6956309447a54aad963e283443680b08fbb11b42e146938e1a1a4a0cbc1970fb92a9638486549547190c550c2d7007e0c4a54fc32f10f22cac2798388953b0bbc1b14a978e321c72549cd790b8e360446e4a9182ae0a6c4324a8f992632e409283bc8dcf1b9c16a4a8d96361404197837e9517053c0a043a18742324a544cd831b2e29ba543cdc31cfa0e5c06f4a85915e39aa541c7910f260b52144c415051221e2540cb1d12ca170a53fc90701221b522d4c8b10f8516562ca8bd30b5129f60ac815713bd29ee58a803d0056070253ccb190f2a1a721d3ce73074e39d253ac3971b5a370a1f0c06f05ad01b61ed806d07c11bc60b886f0872f22b41cb4655915a195233bc8ad0ced1d264568748869b22b41a6434f915a0d3a1d7c8ad075d04c658880a502611fe62b786a28ebf1c34416875e8fef0ffc58e451b8a36159626a84ce862f159418b475b9ca239b442e87511d261d6c75387671d762014768878313261fe43fb485d9cda2172355c9a30d5515d62ba823e94e715bc55a823e8bbb164c2ee82d689871554261850e91eb23d45ee8a6894df171c6d645ef8bba17ba12cc7fb04b21aba536c567062d23d647c88f513b929a647c88f513bd1b9658f86db17ba1b92230cf3d08c23cfa532c5e31eb5297e55988d894bb1ba452acb9b0d5d294640788171659221e4f28384907310044b287e88bdf164c443406980d2254206dcb15126a24c423488390bde225206cc0d901b60d6a517c4f908f928ae2a988d8853f0a7c4a5c08b129521264248b1e868f289c1a58347023a022c06e4a27963610542c64665963e05cc33249e584e609b459547c18136045a063ca2714d62c443e089a90176031c58c89e5116623f44aa84010fd21f0c58a49e59632289c56a89a907662c74000855315662a9a3e0ca27114226a43e089e4944f2c442a6853b163e28e451380c5163614b405d80c716321c3451584150c02199c502899f145d04b658f816b0259293e459887a949b0a8c3524a39962e09bc0b587ce94572c5c045894b14561e5414f4a2f89f22232515cb17013609c4448848e944f0ecc510cb1d10d1287e40688230d49286e5218a61147d2866588811d12a1028e20280a290d322844344a07940e2c7a509c509095228ea503c5070a0528162758a4b162922b66e882a31b9d0cae456832b1406351a195c32b1abd280e6a88d5316d634fa500c9dd17ba277a4ffc215087a22a24fecb6d047927ee4cf87c48553259420082a901ea0f6a4facb15102223024f7c4d505ce0d6a281cb1f0b02140a4f4c8a1132a27965358a49147d1fbe590841b0fdd1f560cb87d48a2f2c441ff80430ce50cf6054833c83e7145c59041ef83e607bc59549db933e154c55349d98026003c58f87b70b0205c418d49d785ae17ac04780bf80d2240c4be80be939f28f45de8a32939b356c34a81f493973b444c9825083eb34b433c8b151ab635740fa8d3f0ca5272658e89690d99271e4b789bd8cfe3b324ddcb150ed21aec35740ab848a237c05584149373024411f49b788d20b64436892a90f725dc4a947e39b460a3c6d2459f9496167a3a2c7451b36363a3c0c8b314690b4616887e28593277c16489e28ef3184443d47758eea1e02317c62f0f010f063178778872f0e5c1e0437586ea357a456c32b1ac11e0645687808b6322b479b44078b623b2477143d787ae1ffc2038e5a93370f5c72b48af87ae39522d8c5b1115d104677384108a13142444545878b0e2c5a151c2a31621262e00a898a91fb07840eb88b311f9235601088d481cb2c4408f80a901c9250e31887ea914f07944a14897963a15d43d6420d8b0208320b2c14302c921fe58b8ad50902229a420c87f16411f5606188408f831c3458c47a18f822c6219ac3350f4119a658f85810cd10cf6006833c86730ce44cd444188821f52322cf531eaa1234322416f887a05ba3cdc89716391b6636c8b1886af241c1ab42f385e20bca33cc7370cf11e663cd8799136b22cc45882d493672b543514949865e184418b8948936310f416949af8f2a19724d6cb210c0615424d5cab31641267656a8b1e933710ec41f49939dca10424c8c5870d45263e32784f6931b2c4401c80e486532c8445983290c59262e3db883e9313267c55986a28d571adc355494383c221d44a1494990f20d8a40cc6190d5920163ba87788c83206458a89490a86149c5ad890300d22c5c4028640930b178c58f4983877a22dc2e481f51a7d260626e88790c0d0fc61f8867f1639045e08b8b47023525f603080650485) (q (ReplayFast.packedGroup 6 0x2d9e462886696c7371c33b4b619ea617747aa4af1885218145784b5d863e188451d4b5b9ab62bd21b3c36706b52d6651b8bdf146507fe31081ff14752d5e502899f1475231e1c688c696ab264c766825112de18f25a9c4e515e12d3e3208414969b262c1694b479cfa2be25a2c08b08290d9e1b38358968706041ad43a3874627925a0c6530b912cfe10e821f05a52cf6206836f12b210043b44b3b87fa1da2328ce990ca12ce61208b5b04852c962e48d828e5b172437e46918e5a16ae34885aa9137226c51d4afb9ca6399a131cad904c52ba673e8af91d452a1e6a88d53040a0be43bb4a6d9d6e25e24e6cdc3072d1b1e2e48d831b2d020e04186c6938317ac124490b80820e4c1af48ad8e5e216a415ca0514750a7614e8a6c8ed30d8c5a183608c1f183c32a473f9382170a38bc8611566206a382cf5315d23d520aec15d121516a63b486bb0d6505760ae85011635014602880c306690dde158811484f700e4019415d96321c3458f89e9162e2c9410c8b11095212fc3338b1906ee20e458d8373071a1a041b784ff1cbe0f2c74c87e9080a0ff40ae8e491db2049433f8eaf07421cdc195873f15ee34fc6a389cd15ea361c3a28f3d163e329c25e850904f636e41a6874b0eae16cc3b385a916663e543828475105a0fcc6c7889f1972027c04d8dc70a1a071c1028677151222bc6e18e6b072e3a044158af315f23a9c7518ebb1d6e3b44766899312de18bc2d88f4b0f120e6c38e87190e2e1c5432a87090e0634b457d8b008e0b1c344aa8815150e123a2d4cb11095212fc3338b1906ee20e458d837306de1fa420283fd0e1a2c9414d89590b5225dc23a83f301361c1445684148b530a6c0ae84b7097a123c4ac8955102a2c6c2068977116613fc1b9855313ca2cc442888c5055e0b3408982010b512c1e5168954950f22cc54148ad819e182a382c29b06de0dcc20a85b501ae182a2d4c09b08290dde58b837704322c921bbcb19162a0ddc58f88110a121a743c98791075f26d458042a18542101453643779c920e8439b832b0e7e2bdc69f8d47139a2bd46c387451a56194c58a86950b92360c4fc87490e962c4476c81250cfe3abc58c8f3d194e35e42d4882d162e363c65c85c715121c143078db91b920e5c32a83af160e2a1c64988ad06ed2c1e33b899b1ca2196473f885d1cda2be457987511d523a943b28ebb0ed63adc7688ecd132625bc31785b11e961e2425e8b111b72171c65c8b150d2a34ac7248ed9024a19fc7578d3f16322c7c65385091636397c34083ef0e3a0e6c7ca8ad5160d16a658b8b19162a0e8439b8d3f1a8e273457a8d2b0ca61a542e48d831af21bdc724832b0e7e2bdc6c3874513f21d243a5867f1d5e2c942e38dad1b9219dc4578db91b860e5c728885d1cda2bcc3a887650ece1b642e38d79162212a425f86671c923b6433f870d1e7a12f4284861b1636397c415868107260e3457c85eb1d523aec76889930c5e2ce474c8ea31d6e3b344b785b11e961e246dc8b1f132a16a458088b30aa6363c7ca86fd07361c2438e865516521c6259cc2a3109e15b4121495f92ca22844af4b378c9e071a59ac82d0cda2f1430d434f869e1a0438b4b3393522b541b84b318af22cbe2b0855696531c5438b4b2783d211a432485b6964b2c7c30ac61516412c8e588866701ce04a421149af96422ae44d74b13914228fa067c0d1019e0d6a141cda305063692587c82f0d4d2c3658c870111031e5436b463f8c7e19fc38e439b9e7a3ccc4408f4707352c2e0a786ca96132c5437c8a4b13750d4e20f82c6849f0d4c16c85fd049d2c1e4d48b01156616a445989da87373d841cd4b0590da1712581cb190e021b5a580c9950f852bfe17489b495fb086c36b4afb894626d2532cd3f14c920ae72f8b1b1c921a044154a6591762992564c9e5048d29962e4884b0c8d261e4c386a682c709b4134414382c6050a3bbc7770efa0b624c1c14913fd25ee24085810d450a3e6d1828f1b4922160a486ca8e6728b432e46c3806a1b0a1cdc64b0e6a1ccc2b985ab0735220658f8f3d1e8e2992429c7330b55214627f88788fff2c842ae85790aad1d6e2ae856316551a0e5648e89150e2142328ce8915921d6a323ca871926260a207cac912f50c867448c93150e22b420787ff06421a0c3238edc8c7b2b2444243ab9d122b241d5450d99262a1c2864613950e324c440437b9d122a1c64988ad06f61a0c42986130ffe0c84328863c8c9b3a245438c93115a193238bce890e2d16fe6498a870b7d1d9674487648b673a242d9437d99260df21f7ce8919262a1c45683ee869f324c543834e8e07324c54387028b43324c54385a08c7f3a245438c93115a18fa45dcc931175183e6498a870c1d22e66498a87117122de6498a87116d0ef664983bc863b324c18e45c9950e17222ceca87192616723a0ca870e81002e543800b1aea362a2b9cac90ae516ae56485aa95f33a247484af7950e35ca57aca871ae12bce7448e9295e3055c2b5845c8d87011c3614559964215645b885508d9f2c7c3678a0f0b292bbe04d8112875f2a1c7448c931cbe0eba42dcac90e6a216a382ca87192635e42d087050b7e2bb62e38d8c95d7086458b4ae98bba0be4422475f8bfa1df43af4ae582b22b92573c2f10ccd2b964f08bdf029929ce3cf8a7295c3292c3808a34895b) (ReplayFast.packedGroup 6 0xfc438e46f384361e542a746f184421bc2208cecd082118f64cd8e6a838b00f40e2431792ca2cf203fc22300fd0a9615283168bbf1c2c40145898ace2e8a0aec1951305033e0ae80ce8b07029416b450d90722c42233c86f15910eae5c6855086e70c7432942679d022bda0ffceaf0e3106265bc8ea2819f21a458c8b151622010c284868316362ddc2828b7d09ea033c559899f172e1c3450986f312d20ff45ac8a47148222d445988b10cce276c1b78373158e062453c8959101a12720c4cb170b020a6c4f282191472177c045809b0b12090a067cd2d066e0cac0058ca7074219e434185071a7e194c57a8d870e8a2c64284870d1cbe2d6445a868109ea141458a8b1116ee3e5476c80431c9219fc7b380cf162e363c44f858104321d2c3ab8db916c622bc7358e810eca14340ff8cb9024a0eac0c480c30c8e119c22f846b02e21c0c2c184a11ea63cfc4e68f2904cd14362828b7709ea143410c829b1cbe1a047248a930e9227347288e67168e2e8431e894386ce3a6231ecf290ed620147ca8ea31d7a3b444c982510c7a13ae4b78ecd17210d9e2b68091048507fe284870d16b222c44598a83137e250c20081ff09d60d9a5d1c561118904ce667813319992e5e28483670e1a2d5a597c577165d033e25e80ce969b3ca43904b3d94be218a4e3c71b138d2cee026807095ff35e46c086f714dd272e75e8ed0841335441048d5291733af44e540cf819e2c6428488a10eeb1c345ac45fb9af216845528aed117103ee11188a6819f2c643868b1b1c9234b419b832b0016329c1d086790d06141c69f865315ea361c3a2889f0e962c5458886811b1e033c58c867f024a17ec6dc8b3516c6397c65c88af0eae191c73587031d0227343b28e511cce2d1c5d0876b166a03040618b170b023b642848f6716b222d445988b1167a2a0c247847501f61edc23581711e7e1dd207dcaff01f6097c2a1822116992bfe45888b50f6e3b645cb83f31e7e027c3ba81c715fd17ee58a8683019e2c64284818888c3026c1f943ab962e086428687ce83132d6445988b1150622d458b85811622010c14d8219143228e420a876906be25a45028b5d0c620d444ac89170bf5033e58c870d1c922c5c2e38d2d066e0cac6bc8d851b1e366c6d883ab1b722d8c457800b0e8a1d2c3418b1516220e8433c867f1db22c6c72f85070d0239ac69f87571d02194c3b28af5152627347288e67168e2e843b581890a122d6445a8b1709ea2ddc286829b04321d2479488050b023d9c06180c108c22d6445a85290a8a2d5c4c580cf07f202a2230c7cf1f2a05c4230450d85122cec4f243ab962a34b419b832b001635e46c28745162e171c6c78d9b1b620864284868316b222d4588829b074219e458d85070e9234fc794865315ea36046cb8b110a122c6c5bb868109ea141c72f8b591db2179c74c8b170432160445a829b0086392433f8f670312049451c8a19082a1da41af896907fa21b45ab89e51e7e3e543e789bf08be32e47a9850d1d5e0eaa1d4c2af04030804166428993ca0ea41d1428785120a1c43c4af3804222b604d85f0914f2c5c15984568e93139448588ac88c31edc3a488a708c22d4a578cf530bde3d52456c1570ad6237c57847779aa21ddc6a94775915a0b4a3a4c2d308823abc74c8ebb1d463b4475b89931d9a1dd44b788a70b621d22453cf2905a611047578e991d763a8c45348ad888220fc7578e990a8a3aec7518f951da23adc4c98ecd0eea25bc2d8863d0e933d2c2438f5f0f1222b2133c41b04cd0cf6009801506790a160f081e505090f5e3a483d6869b0d341eb474b8e921d2a2b9c34d0e950eee2b983ba8ecb2bcc3b24ba195e63aa257bcaf31d4d0dd61ba8af686570cac57b46779b9219da57acd5d15e92a7e54f8b1a8f1b13643c64b35966a2c622d4c5a916291c5e38b8b1c96632cc45904b939636103402b8382931700444c548d5803e235213dc0c304f516562ca8b1e942728145094165887a05921b6c15906d92a265c98b1680e701d4039470395122c5a025c03d023e07c402580708cab1c0c32a468390d21a0a1bbc8c506ee2caa493c11f124d2e7e04e82d2973b087c042823e9737021403f4235963e165411a863897330bf43684b5585461b5a041c09701052c3e0c7818d05a522e645c8654914f3b4475b8b548ca3229c18f42679d5e1942032c25f00ca099a40acadd161d1a0e58d8b1f132a2c4458a8b1f16321c34436804306ce25a44ac8955116a0d7c1b983ff1d32205476c8e5f0d0239244468b171b1e36e44bb8cb9063a22cc2068f3d163e19fc7b385e317123e545cb8eaf0d052e5e459870d1506128c24789b508ea071c04f83f2972b36b456d4b939b1e2a221d1c3a30bd52e467578eb68dbb11a43e486dd05b12e262a98a5e8b7f0b6400285ea872f16fc1cb4b87949221844ef4b858f921b8a306c60d0ada275a5c0c97712bd207e2b5881e964f172437b45fb92d20ffc2fd470983f62c9a381c7030b8e1c224dfc97712b11cfe4df873e90db28144ca8a1290bf22c445346dd90da217c36e41f583ea2bd257cce7f15f126be2228429135d2de67288b6a96ef010c20284e906cd2dd6524899514752db65b6865496e70acc0884b718b623d2a5b6c72d0e112ca67248b1b1cbe1a045944b6b9cce2d1a537cb1714dd2b3658a80431599))) (q (q (ReplayFast.packedGroup 6 0x3d343c4840f0e3a1c645948aa50dfa363a0d0c50100122c44142816f099e066402881a1016e0b4c1a0c21f046f2e6c58b41a196221404004828508020a841f580570c022a340d086a70af22c5a0b7cb110a020d045c9835508020a841f5849b00ae125c2d6858d08120c1c05b892b11e60bcc17b830f061215dc26f87a1052e02a4339821d02de08dc2a844c3929e3d4a142cb1100a2002402b85010fd60d04267819912aa1064261837f05ba0a123f5c501172625623d0c3410a9206842d646a796220d0c1c88b668a932c441aa84d316cd137e2be85770c21130e52582f1145a26d435a89df0ade156458b41f383e62c42186c30905e60bd4186444f819603cc19140bf811602fa21ac29703ed09264b388ef0b4e235a0f9cb1703e60aca11ac4010c8614ec55041f3865e25dc34b89590802259c4b0895303e62e3c57582a108722c7c2178445162e08d44bb86971c9207cc6dc8b170b8e0e8439b832b0016363c3a3857312b210044a98aeb0d0219fc757842f08722c7c2f18f291e7a111476c80091f2a0bc416e80850e0212ac52588b1116626d43e08e5f0d6a35e43ab88ff13be361474c856f1b3616cc6d8876716c6201445787831cd63a0457b8ebb1da2264c1288f4b1ebe216c3258f5b1e8e3cc44b78ecd1d6e3a8c4018e51139a2a4c19a8d2b0536010c3058643054d08d630182db0072292c38084ab116228a43e0835d0cf60e4c1c8838f0bd61e842bc857f0a42126c5958385000e152431c41f3865e1c0458b821912ee015c004895312b21a5c20084c31076113c0f9801900360e4c01f8aa106ba137c11a8b1f140e16040b984c5016e10d428f41f380122c5c10c84c312ee1a5c26c82a116622564200896112a6015c28085eb0d4e17ac26c82a104322cc428081f30ad62a2c5bd82e70afe133c51288b11166066c3e082d3070a02143448249054620643eb46a78fce1fac58f857f09361c24353896712c20bc42db892311de0c1c1918879000e28a4516854911ad211618383228b8b248c2e28937119d15262a485a690770f4c1e485508fd7155c1f585f107a602ec02e851f85e60edc17a83b8898725dc34b89590802254c58b821905e2140426180030032006c00e8393007e2a841ae84df046a2c7c3348a0710ea0c1c04f8929126a20ea261cb170432140442289770d2e25644a9805700120bc4261844f8046008422744c3916222cc3e08a2d144a1c244b08b17043217ac28f85eb0b2e166420082190ad60e142ec815702aa0b5c320864309860a8c14b85790d5a21e430c87d68a3f1e8428f849b070a17644f189df059228243e488ef131e17142a58307053605443f54845963e19a45cb87e69077211441d423580062c5c10c82f10e121f2441d898f0b6e027c11a8875962e16040b9825e907723bc23486bb13b91fae3218a268f432c5c2fa85f105ae026a124c34310f20a5c06e8249024e1e823f3cb170b0222923e0c81115061b5a3d0c15505ad17b66c088dd1399136626e85ec8543136415046a78c9e25dc11a8a0914161f242a5ca4b136a28a435a87fb14a2152641986a6866b19e434a8b5a846b292c4da8a291166172c11a41f783ee0b32004c009017a2c4458b80570a9611242a480a917360cd4301479785460372354c2b300ae0cd4197850105da146c211809d022d0e2e06580f30715067608e87c080132c440ce8009027e015c58b82190d521f9c08e809b129616042408113126e2c7c206892b10ea1e5c5c446a98a020cbc24b850100120cbc09f86a90bae2c5c10c832f0f4216042928b1f14be1e543f5840d12191fae02b850103060dfc20a80b7042602a23d0c501065e04fc58b82190bea10545c987a1121a297a3d0cb1f02e6097c07e86248d532c5c10c805105e209bc2fa887f09fa1604292809d163e146c4908bdd15660dc41c28a4b13bd175e02b842305ae045401f84190802219a29dc26f1745125e06580f30c01067609f85470a6615143f385f501260674588444f8196289a142c0b705a5067658b832f0a022e6c028841505a602dc30040098e020a14296853b0a9a0f2405d8545065e140458b819d0f420a14296853b0a9a00220cecb1f0cd205cc08186b912ee2c444ac8401092e25640818501089e24340ce84ce892f0bcc17a83b9076e017402f805b129a175c2f58475158600ba004c009162106762008b170f7217940ce86a8850b0bc438084970a6614a42a387a1162e2c440048a07060e0a1452785530cd9125e58b8501065e125c4cf82f114962acc4ef86b50fd62acc43d8a4f116228aa3f5ca07060e0a1443d8a4f12ee26fc4da85530fd6193c478892880131c04178800905da2072004c0091241207658b886910f62ccc52789bf1162154c20087b90bca1aa62fa8aa2801328245058a4b156600244b8897f0b4e294423686a88013254c3318a290011125e380856b16f6133c0cd851b0f42087c58b881d107615fc2408b1f10f62ccc4bb89bf13522c44514890d054202140048aa70bca2aac24b86888a370b9c28d8ba583320b4a5d1c1550bb12e5e08185ea96f31a845f2865c96ef36b433b4b6b940a265451e4227844e08cc28748478742211a59ec90305ad2b265888ca7151d260e7408764908f19e45ad42c1962a0b02401cb1b1cbe1a045b543bb8536211a1a2c3bb06891d26211811a8e07) (ReplayFast.packedGroup 6 0x3aec768899304a23d2c7af885b0c963d6c7a38f3112de3b3475b8ea3100639446dc89cc84b325dc4ca89b50d6a18e45068a09141609643e4854b15ba2942155cb2115662c5c159805712ca185458f817310c214043c4830706060c04155855305aa106410682dd07e61704079809f013607ac31585ef015a053421189ff0a351e2658b8b1f164219942c8897b0d421eac3ce47498bd60e744f246e9860a126c49546db90ea27cc4fb82c68d530644353c7af03d5175e3ea82d28b7f13dc2068b93151a10541838925093617d22a4c8110d7e1aba093c6bb141e18e204ccb17043202644a6857f0af22cac15a829702c6049c0e782cc8a3b16fc1c242878ade17620b4c169050d146e05481148a3315fc205848889a319a458b4177854605da264c8250cc1126652886e888fb23e4492442588d22c1416c440f91860ee618082d6871721e4308836280130cbc00440bf8bd602fc16b437795aa18b21a0c215151509de52c86b5134e1462004c009162102f608182768013002430a80bc85eb02742dd42ad96422434311428d809e0e0a05ecb1700122c8458f8173056601441468445017a0ab404e8ab30c2e25ec12f428d80a22c5c159800916422c7c2808ab3051a0bd409c830d90fe08ba17ac00905732c8448687a2855b02f44d842919496267c4ef4163855a058a146cb210436185c35080b70b2109de065847282ef27f40bb422f93122c820fccb2b13ca0a5c12141f3963e05cc23b41df88ea29320e8c38f06b905fe13b887882fb1e5452f41478566015c28080a90282051c4da8953081a2e4c230837e82df2c7c79f8487106904664bb86d712a61e444da40f383362e92004c32f01e610bc58882e700a22cfc00480a902dd00260f980f305ce2c440288b3f085e0bb42b58057001205fc07982e71622014459f81190a5e05f411b417f8a1e05f402e84c882fb0b9c5888051167e10bc169816f95162c5a0b4c291051a0b5a08cc50101e610bc5bd84cf0336146c004856b043e154402e805f0aae0bb40f9805716220a8408c8b1105421404079842f16f6133c004856b0336146c10f85510aae126c02e805f05da07cc206840b0b5a05a4204840b00ae15dc07b839109a207440fc874882d305bc200817d085e2c44150816882fb2c5c15986a9045e13f20b7cb1f0a022dec206840b099e066c28d855100be0b7402b895d160e28a44da8169108a1b4c36d411987e6046415c82b103be0744091842302aa05bc1bb8879093214720b7c17d02fe062a0b4c33f0d4e1ffc58b40f7918a2cac158811681e70cbc28081f300ae03cc1c58b1102de0f2405d82f305ea0ee400482f7061e03dc1db805f00ba14bc2a184c881ef140402b838b017605a458882a100ae14041db821f00be017426f83f302320ae4158812308460ddc43c861101ed05a61848a8c81ef122c23e40f381e603dc0f9816f079202ec02b8501061a0cfc1b4834081e714040f9816f079203dc5c7859701e6150c76c8cb9063a1cdc195800b16220494653837d084a361c3a28db90d0219fc7578e9901763ca402b80091f2a1c04258841912ca10043c783231c920d7469580cb0ae6186430982f31cbe1d5c4fa8d8315fe0bd42d98d9d0cea27341dc876716c639444cd83b7100a200c42e805d1d462e8445c840e81e7102c58880bb01e60cfc1a1836905e60bd41dc83b700be1a9c4338169084503de0b783c90176015c28080f7061a03dc58882a103e63b64205840d19720c7439b832b00160494653837d084a361c3a28db90d0219fc757816f07923a6405d8f2900ae00247ca850108721c0426c8d2b0c26360c6ce867516c60f5c2d68e49115e1d4c2d98767100a1634200832301960bcc72f82f51cd60ee474083b715ee087c02e8ebb09be3b444c98251081e017c2a4835c8b1b10344ac430d892e0c342c6440f9c923ca430c803f13ea0a3c6bc8aff139a39444018ea31d6e3b344b78f311e9a1e24207871d0e322ca455286fd1b1a0acc2c081730bd609aa2d6c9651142257207bcb110542102c0b783c9017603cc19f834305e60bd41dc83b7043e017c02e86a710ce108c07b828d09f9137e21c8b2e89932c5c4a685bb023e17aa134cb17056621d20b7c16f099209a223ec1f90a39109619a885916b509a60b781f316222c5c10c8b9b056601445c780570a0209a42068b9306fe118405b847c84d3140424b8b170566086458880510b2e2e3c2cc805712b21a5c2008341016e1f2c1698077028a109423085ad081203f412f82690af209b42f5803f0ef111f63e5814505a511861b4846108291096159819d0bad0d062808497162e0acc10c8b110b2e166402b8a8d064610241a18391072627941a080fd0be213f42bc841510f2022c14b867286832c5c1598b11033a2c5c15982190b2e166402b85010646289c19f86a70af217d2142c28703ee21e20b4c57702d2124423e41a1824610920b7c16f16220144301834082df0cbc5888ed903e636e40928ca700123ca465c831d0e6e0cac00580571f2a1404757867f0d02136469583350c26361c6c187451b3a19d45b183d7050a259472488af0ea605bc38084cf0332397c24b8e6b1d021d943b38805034202a400080b705ca18045468e990726103457b828f12a63aec4598ed10f82264c6bc8aff04a2273472888031d463adc766896f1e62)) (q (ReplayFast.packedGroup 6 0x2643c988110231036606c881101b615742b1819b0eb6231430d84cb0f262c5c3c882b300ae199c37989b51686254c1db867d06fe16d412a846101a607da06dc0d9162e1e4c3c8879500ae135433380f10332064410d842f0a1e15442bf85790b2e231406d83690da203cc0a382f481b7126c58b82b300ae14041bf85b507e60c1c23080a9013e0bfc000892501b62a0a0cdcb170b3215fc3794083962e0acc02b854b086a007c04140d980ae135433381990336086c217856b0a962c5c21a82b30a76020e04184610da1026626a8667071a0e4c1c780f1043610bc2b5854b04ee0a8c5a580d90c362c5c23a85eb0a76105404c897701e60c1419a85c5013e126c2f842778ad6086c13b411182220e740cc86b900ae259409c821b005a14041518811083215ac142837f018a2c5c054834682230e740cc86b900ae1874280839f06fe0314054811108ea186a1cfc40d0b590e764b2813907361e443c985d112a90e6e01681390d72015c4b2821b085e14042b5839b12ca10621cdc28503062c5c159853b07e6108c04d82d710c60e7402a839f0a1e15442bf857904aa165c0fc8b2b16960b321a3c53b124e02fa041c08305a50a161428182866b1b4418286991246126c2878aea81072cfc054808285630e0c142c0cd06fd04e6380866b050a26545168b1f02710a1636b82850b2e1664016856b00120a8c588886909aa0ac4575430d92da169a15cc9e5162d0ac633381690bb21a240aa8b4485570dfc08882a1818a02a2142c02d0ad610bc2808285054200b4217850105462c442b28ab3154e126c2b5842f0a022bac2ad80c701e62e7452f845509a10a861508564850b0a1436b42a195662a9c24d86a515d611d42ad80c701e6107452f8875163d0446088837f00ba03140794285805a10bc280856505423b646bc8cb9063a1cdc1958d85005a10bc3f68d2b066a36046ce8675162236e45b18ca7024a184c57f89cd13361d043a283d705463e542b58009033606644348e4901e21a0426a8e510ea6199c42e876507260e341478aeb0fde09647578e991b1a19fc3b38af70dfa3aec5528ed10cb2264c5a3862f1d463adc766896f0b620a1458f8f3d0bc61e0c7a58b29152e0e6a142c56b085e155c1c7854b09be15f44628b2b07ce0ac4142841485431b5c58882a3005a15ac0048aeb0d7209de58b82598a7613543338393071a02fa124cb11076e0fca0f9c9b50a1a25520e7c997163d06fe590865d0d46086c43f402d962201440168b211566185458f8b1702e60acc0df8445087a10ec4bd861704920b4a0dfc02d16422acc58b8615163e05cc58881cf00a2002428081bf03e60e4c5c9825907262e4c34b42598cae25a44ac41f383e62c8452c827710d60aaa0f9c25904da09c4139826f0bd6105443e83010cce16140f980730f1909665908b1705660c32124c41d04bd089e2a9865c839f00b44bb82b8837f2c8410d86170d420c0c2c841639496265409340f78b661d9a016c02d162103c626983910ccd00b62a58259005a2c5c206805705660fcc0c1809b086900b612c8b170566014402b8009005a2e3c22384490c060a84054809d0d2e25642dd83f304ea1004090812308160e2a016cb1704b200b400480f10b2e1a5c4ac840101ee24dc4a58435094903de2cb8599162e0acc10c8057044e027c1f9827508120e2c0df826d02c603dc4a6816d015214bc37440f1877e096458b82b30432015c0048501054203c404f887507e609d4204840b0a060a5c090826d059a058c4a684fd039e05d424d84cf14521b941838347108903c612c8b17054200b402b80090a02089c49b894b0d2e25642df88ed162e24dc4a5892f0542086402b85010812102c124840b08122c5c15982190722105414485f509fa15e40788b2b052e0a12124c8450cce248c27084d315ba2cc45958007132a09222dfc4350705152e2cb82a0886b2c5c15982190869129625884a484eb2c5c10c857904e9140e43c8611094b16b433343bf84b22c5c159821900ae14041db83f3013612942cc859712a62e4c1c88415051217d42bc83be894b2c5c15982190a020a844a98b93086b0e441c9838d082a17ac2fa85790afe0efe43c88c508690ede2068952844f2c5c1598057044e13dc08e809b081a044a09ccb170566086428087e70272254a13ac27304c9089e58b82190a0216fa0feca6314a100b602880570a022c7c21c8b170432140c33482b30b0205cc453830706020c0c0fe80cd162e08643f383030bd603cc01641fd90ea1f9c2fa80f305a61f2c5c9809f0bd609d41398231084607ac0ac86f51252248c001877103fa24d423486e10d92127c3a784a50db2186c1df8a991212089c1ff83b682d30e341c981688a3715b404883ff08360f8a12cc51b04b20b74301805084b31c04004897712b220e44a9851b08722c7c384896104b1146e1d0800912ee256441c8d2b066a1a042a585c103ae079459b898f171223b447785d5162e363c7ca8a93162e146c15945c18a9600244bb895910721c044bb89590e1225844a98259949609622a5c6b9001225dc4ac84010cae2bac2808b1f162e140c2c08173060217ac3e7451b9e523b6433f8eaf0d7239241d087370656002c19a8d870e8a227c3a58677115e1d4c2d98767100a178c5758977132a397c46b8e6b0db63a0479e8af70f06) (ReplayFast.packedGroup 6 0x19ca058c0b9162a0eb417280b10db2005c008800101722c542a285290a8e2c642cb8599171e1e543d585530df62c5c435861b06660a8c42786d11192090c588828907fe146c1b080eb007e275a058c0b9162a0eb41728017002a151458c8b8f16361a6c41f8305074a2c7c0588823105e2acc46c8a0b14121fcc331896d07750eb617285450a522c441ff87ac874b005c00a869b107e267202ac0550ba50a26137827105120e941d682d6846f2c6c51c80d785ae10541808600817302e42a28547162208dc06b85290a8e024c04583f8846f10d40cb8236886b151c58880b90a8a10d4588827b163510d616982368867137400c801b156d0c9e24b8327123d107604883f905a907160e282d687eb0a6c4dc426b82e60acc13543e1811a226206bcb1b01ae2c745888b190f2a02e42a382bf05aa024c046833d873a1a7206bc54716220cf41f08b1f16321e542a2869d11ce0a8c43484dd00861c342478475162e0fd4060808100fe115c04e816b022e035c15343f5962e02e42998547032e0b54475809300ee026c12f43e196320af63ca82bc867b2c643ca83178e1a19b216ac69b0bad025e0b386a88103025c04042bf883a0cf215ecab511b10a0646a827905022caa14ac79505aa1e7435b85de84070114339417d8d1a0dfa05cc0b9163a213c05c8b1d0a8a14a40be82e5163905f61ed817987fe2c4205cc5290a66151c2cb8599171e0c5c17880b701720b941708ab302f2267c18b82e716320bc41728b1100861e5455984dd016e00045538ad1158e29e41518813101a10c415e896907c22c6440882a302fa14cc5c78795162e19945598aa7122a246c0e3870b12a6080c1fa8b1a8407278446d81590d6e0a5415f81c305aa12ec101843308e10f8621a86ee82f311f42fb890707c212640bc890716720ae20bcc9071672137458c835d10c605e215ccb1107fa180458d84f3057112660218b1087c30cfc1f0447d89ba25a44b2878f16220d0c14d83e1011624640a8824504de2c5a1f0cb110536232459c88d300620f8221ec823105e198221ac9070ce510ce0ba8760857b17dc2e187b114d20af44f044318cc21f721faca09142a2c7c27c847a862f2e3c2a28b190a520fd42a3831716210fd62a28b1f06722c6a18bcb17002e005418b817d163613742328b9912160f9e14d85eb017e05442ec43dd802e005418b8b1b163e1a6c41f417996360c5c47d847b0c0205e43a48b16877f0a8c42788c91622275c1ff86568777169c1d1ca570335020e0418b20873f2564479892a873b0a8c408851716290e6e5f18a34872f29ac51d4377888a0da64e78bc106690d4e58e86eb07b90d1e1518afc86830e8439b8d4716b62a2219aca4b14690bd604e8b72855b021406942ab9972049445d42a196360e045c18386850f2c5427886f5050a294452a4285962a1bd42788498840b081434a8b1484ef086c3ca8b3884b32c841bb423587762c520fbcd79162e363c2e383ee83e72c44048829b0a2d06766538b11197204942fd419b92ce251a0b7c3a10e6e351c5ad86530b922bfc6bc85a1072e2bb456d41479436127209cc64b02de2d347ae4115832e13742674009865e0022041c5810a1d00260418b21001202664088b0c805b1814180847a8013020c01680090a0204e402b813f022a1114218842708662e2c58f8b11162e2c840548099033a2b5433384150c5a1a8c0aa826f04360a1a08ac0830c2a045204ccb2115aa21ac4b2868d10c60dfc1f98b7901320c1c04f847d0b7104565888b1f005a2c5c1a08139027e015c004850110d213540288667028e020c5908501081a0edc08a414786fe0fcc1818b9e82731c040418977005a04e421382ad163d04e60418977055a04e404186b900122c445908977005a1354333887b0a0204561b481148273020c35c800916222c844bb802d09aa199c43d8501163e04e41b581158b22045209cc6b909aa2c44333838d07262c5c2f58b2112ee256433880390a0204e426a8667071a0e4c2f584750f72186c10d82a304b21a245468b5f010a0c0c3e5413986fe0c1c181861710fe0d4a08acb21121a28b431641118a7602fa069c15707e9026659084cd06ed020e5888139005a002404187910f26026409c80830f261e442e7409989aa1c044da81f3168618644fa408381a6026409c821b005a10bc00485010ad62c5c15983410a76020c0698b17005a04e410d856b0a7610bc1a082b300ae14044b2839b08320dfc1508110810713540288667099e020c1c68393082a14bc4564111822a0a1421140d9829e1762069c13901b2034c04c8139043600b421780090a0215ac58b853b0d7213543338b4f099d034e09c80d301b320443c987010231034e04c8139043600b421780090a0215ac35c80f104ee13542a582a3052e1c0433384cf0c360e4c1c68599162e11d41d188790fce15e458f881d0a1d026609c809901b2034c3c88793162e0acc02b8501022226d41db411183320aaa06dcb290e31034e06c8009022200b426a86670272086c2b58b170566096429d8415033a034c06a835a81b30444004802d09aa064430e813912ee254c4ac86710c3203643c887931369036626a8667071a0e4c10d856b162e08d42f582a3070a289435640998222002401684d50cce0e3c078861d027210bc28080d90222002401681390c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c842d7854e86e30dc458c407f876a01fa150c32d05410afe38382be810303040404481842e2e6a19dc33b0fa90c961928ec288fb26cc5904471803a006410241e382ea078c3b040c992820c7a03eca1f1631009e064802700f9115e3498b1e88a7267c569441f8f662c521edc56f07b50e961d28b1c839f126c2c081cf154d0f7658c87010f810efe4f68922819b299406643bb890208345f0862c844f089c590426196360e1c5a4838880d72c7c23d8b6508ed0186035806104c1062e13781ed03150c9676283f106490eb658e82ef112d0e9617283da873f0b9419c439b89ba181a122c21913ca09120bec17d163d0dfe1c6836106b222d41988a0506a609d21b8c61b178a123a1a9c39b146d0c9e525804316290b1e4cf8ae0810f2c5437a89ba80ff021c03f42b989aa2a72154c09f083d0a8618186ec853f21dc29189e684eb2c7c3db817d8602281a0a5c08f167104d6524862682372d6c34a81f4819b34fc58a8d2b0d2a2d0205cc7011629029e49c893d1659024e58f85810d1501de4ca839680d3215446540358a52151c58c80350f2a2c5c5888069001e005c04983bb023501a658c8035162e1e543d487ab163602e458a86f50a8a14a42998547171e2e6c34d806901520a7c000855300ee025405385d10be60a8409a82a30c3629642bd40a79636151c2998529163200d43ca80b9162a1bd458b8069053e2e3c2a280a917361a6c03b8095009a006c1c9803f014e2c6c25380cc814f029c3008419016e100432b411b8c52252a034cb1b0a8e2c6401a87950a8a2c5c5cd869b01722c5437a85290a662e3c03484bb094e0a7c08d85470a6614a458c80b9162a1bd401a8795162e0a7c58d85450d1a218c2a082a90d72249c04a411b84f60b4c03b8095009a0e4c01f80cd8cce052c1ae40699636151c58c80350f2a151458b8b9b0d361ea43d580b9162a1bd42948533171e0a7c13a8b1716360134034868d0d72249a034cb8f0a8a151c58c80350f2a2c5c5cd817d16361a6c05c8b150dea14a429980cd0a7201a405a801b0726090405384010831033658c80350f2a02e458a8b171636151c2a28b9b0d362a6437a85290a660334151895b0c3611d415c811f124e0e4c206884502350ae604a84b100cd033601a8b1b0a8e2c643ca8545162e2e6c34d85290a662e3c0668b17163609ec01c84af00ce02d400c801b124e0a9c20682de819b0b4c03b80b5124e1034066895884eb025419385cf02f9052e05b8401029505f658d869b092e019c5cc84af04f60b4a066c401048102d658b8095003e02fa033cb1b092e0e34333403596362c6405c8b150dea151429485330a8e2e3c58882c7006a0b74473806701261a6c0668b1b163202e458a86f51622047c00d82c7006a0b742a385330a52239c0f287a500ce024c34d8b1708ea179434e866d0a8a165c2cc8b8f082a00fc05a80a902fa013408f8b17120e03442dc809f04ca044c13a826d0d1a10243bc417d84862424136827307fe0ff415c8b1d0c2202dc1ee8666816b039c05a8116819b0254011835305a6014c06684bb04f5033624b837100462c6c346817d019a029a1b8c41504f612bc333435396362e6424b82e309f22c7452f8b1e86832c6c27c830306fd0b1e58c80b9162a1bd45888b1b0a8a14a42998547171e0b6c25c869d0bca2c5c0338b9b01260b4c34d8077012a013415082c705ca0efa163cb1d0036105452f858f163d0a8658d804d162221ac451868d163a0604048803107b602dc150407785c22e6201acb1901722c5437a8b110a5214cc2a3803500ce22f403b4035858e133401a8a5f16390b1e1638b1680cf008400f8019162e252c05f81df00cd0bf61f7871d064219fc74d42c781262c442a285330a8e2e6c58f8a3916361a6c27c8237082a180418180a905a6132c361402d963e00b416b4095962e17ac16b85d9012a1f3a15fc7a908a50a26390872684832c4401f811f01c106ae1a089cc82470a8c591411b858e046a058cecf12dd01d6151884f047d00d6588807501722c542948547163200d454c80910162090447240b1917a151c5888035057e15142cb8599171e024c58b826d04de09cc14480b105ca0e9458d40b188ca2c441ff80a905a6263401c8123084618441758364806b01d458d8547162214a458c80e50bb222f458b8093162202441ff85290a8a151c58c85970b322e3c03f80b107b60b9401a826f0482039655a8795154d02c61978ab306e22a9c2ec826f051202c419783ff0976129c13d82d305ca00040d5855310d502c630080a7060e10341cf40a78c020e0c026805305ae0bf4169403580fe0f7c1ed82d301ea0b5c01a80e480ef255c58c87950e56244a03ac5330a8e029c1d680b10a8a14a4588809106a60ffc1ed80f51622108c1ff80910a8a151c58b8075173602a44c682d280eb14cc2a3809300ee01d43e74353962202441d685450a520d4a053c095014e1f3a033c01900ce17c21d6c0b1075a2c645888b1b0f521eac29985470776173c58880c301220ffc182803904f6263411684af023a1f3c04a82a6886b28e431243bb962e1514299854717360b4c049807704e21f3a1d6c69d05462c442a283ad0776021c03f8b16877702c4169884f06090eb605c8b150db211d429485330a8e2c6404980770dea1b5c408897d04bd0c1658883ff0072) (q (ReplayFast.packedGroup 6 0x160410c87ca9073194c39645c98be6172241bcd8d0e5920d627d86a890672c5c6c785c71057365c5bb48258e1a123a18ec31d16b62bd45018372903b1fcc6a38af50f1234b41b94819962a34ac34a8846902b19e4592884a8eff1d043bf480d96b2132c2568a3e86fb1fcc1be480b9d062bda404ce8317411d9674187648e57266c39547ff933639b23f7c8af0e551fae4578e6c8cef36bc33b47b39b5e27321bac3751b091dee1ba8d8680170dd4005432b8656361239bc32b1b0d1bde195800a89b3136437b46fd89b21bf233cc4d91b050e861d08678863b0c7433c4119966e0462294c529163512862508b208857004c21541998dea208c407880a82c306640b04195832a1eca335c01f0ef5096612c8b208c572924315445d85461172248c215092114d64cf853e8a072b0429a41db83b6140a229c4531641026604c8b188aab155459045b9842a19aa1a6c00f0b7107d6653811b07420d340fa881112010d361d08737065636e41a6411b9b720e8439b832b0fd6046c1a64069913a01a21a6c7ef0699172658a88110b911dfe3a2877e869b0d343ff8b628eff1dfc1a647ff9b0e227a3f8cb171b1e1fc23f9c31d0e6d15ce6dc85730fe60cac3fcc3a10e6d1fde17686668fe7363c58b800b0fe3171c3a347ef8016361c3a247ed8ac209123f5ccb9024a0df2074c42301d117062e08b14884f2c7c21387488fbb26d451f47db83de1af23ecc89305a51b4e52e8b14882f1b4c20b4339818e0ce21fcc2190a750fd6048856d05eb08741fc42ad80ae0bd2006c015001a2cfc156403d87ea0a6c0a882d7084600f2347ca450d1d1f56236849d12b91b2e38d89bc85130a242d5404785ae108c02385b4889311d436c4161828a058422486ca8b072c5417584dd0b051ab602280430d591eb63d68b208a1b3a6c38d850c8efb35446a984710efa1c123e9cb210ad610a410c80828f9715b43e3c555006a10e42ad471595f2397c38a44898816141424446218c422c721d6cb1d07fe0eb23e1cb1d0c422cfa1d2c7f707491f0658f8303140d17062e086b28f67112444247b18536182a2b8c0910ae1138658a81e103ae29642f984e08f5b10e434547a79cbe2c6c34087568c132c5c2c086088f4305442d0462187fe188201ec03d01d11e7605480e88f1334fc34a870a8eff227c5b145558aaa2e3c28744a18f7a128201bc03708351dee00c802113ad033606686fc8ec32a0c3f245d58baa1c3439386db157914de22284d10a6e1a8a3adc70d0ea729ac51f44b3916a281425986268ea31c344f440a7814e3b0a3a4cb1f0602120c035472b8ea2397c73546538742194a393ca6b0e1a20aa387ca6f13991c2e6a38b5a8da3111451a8a3f0872222a2e5c9b50b96175a199c3330da11c1e048824306ce1fe212cc99704b1098e4a682628dff241c3e9420f841e1dc458a46fb9b3636c2379c8a102691a6652486988ddf2acc40446ed9aa2354c3bd877f16591bae30184b88c1f35e42e3860e8dd30b943f444f192ce2584278453f949614fa372cab3121a210a370ca4916250e5e50283968db722d41978b58829b05640a68be113c51b3e17583d88d330c9c50286988d932c5c0b9887504be1344316447d88fa2c82361cae511ae279c502841e8d6f281426e8a3a8d6329ac1d74699959e18aa345cb210b02126233ac2730d0d19ae0b687d885c70b8c5cc45e58bca2c7a323c4ff0c8d19a622284ab15ad0a3658d84150a0e0a342944665882a0c0419146478afe12222e2c38d0b8918ae502832706b5188658e80910ada0e9230eca61148228ea30ccb210f520962309cb210f56188a1bfc2eb06fd18464508a4906a517ee56e883314ce261a2bec57d1641029e0538ec48bcb29ac36741cd814207322efcb1502ae2b322ebc70d0aeb29ac519445d9022213c2ba415582aa11722a7c3ff00861e9a18cc8b3063112460a788a8891710e42a743998732122c24888c48507354c6a88da31b4a0a0c3f884ee8bab13741978abc8ba7228447045c98d7e13822e2c2eb06c117065dd86b08b7f086c18bcb19062d16e60a78017167e15ac46f45af8042008c58d832f082a0c042d6c4f90c0111be79e846f1e7d140e0eb85d10a05169e2fe876d0895168610c85d88b231c041a9458f90d2397c7248a848b0f241c2dc439793520e5a2c2c6210f8515f64cf87c68acb1a7c00183248ac72c540c882c08a9f1374197884c8a8f1374021867a8a833cf44f88f3e8a672c842b48429010514be58f858108521212294c87105ad148e5028995147d146e00484b91629018e031894c88fb2b5423e8bc70c5914360ff8ece8a071bfc3ed43ab96420eac2aa44fd8e1a01da276c6f900ed138658a86fb0d5910ae2158b0a83d70acc02b81ea877716041dd43e19622108c1f082d689bf0a6c41b40cd8742033226cc6130c8e2c52269cb1101522862268c58715c62c7a267c9c905e20d6a266cb1d03d207ec23486d48977171c58b437586ea354419583371a5a34ac5b48d52833f2c64387819e88c32c5452d84ec886310c458e438b865e0e2a064c93b01910eee1dd8b2086d70dac23040af963e2c5c0b587cf015e209a0d5c8b7035501a64cc806880eb204403a40f1865e03c225cc32f09b1100e26e8b6a854b100c15244af94ee2052253c4dd16ad12965408b1c8937110c11088a88933) (ReplayFast.packedGroup 6 0x2544474459d8b3a0e822e4cf670e5d095e12b88288b770dec7af864a877f27ac1df412b8e5a04ac4224365871e0ff41b245b19e522082097cb61025e19122d5c4450669167e4da859e8b3b2164385458586f60d120b6c31d10b205b225ccf310971101e766840689f71c847ae44e18b621e1226cc5b11e9909461288784897309447a6449b9d7a3b4a248cebb0ee510ee3a08746886f1bdc3a2442d9f261e2a215cf930e690fb67c98852875f3e543c5437f9f2a1cd21bdcf9510a509f64a9827d12a9002e1bd8375066e351c3298af51b0227e45b18a8504ce3aec768899304a23d2c6cb8a751ca2399c5a38ea31d6e3b344b78f311e8e3d8432585ab00161d143a587ef0b661d9c40287870b7a0d121bec4d110b901b60368b1c86a3196c58e430d83ae1722007c00f08550ab60f5859c854b165c152427591e22c62132c265162d092621d8b1e843b182458b4161843a058211cc1eb09b1065610e819483df10b424841ed919e2c6a0f5c3a10cf1063e14d8157031b022c10c856b138105b61be8b5a826329ac3868a3a823316cc3b540f387a2020a052c0a501e622843868b590eb20dc2079c0a50ea2029435c80f316360cec07d8b1705662c6c02b80a501e62c7c0b984fb16421e5455a8813106a026c34683f281e7029458a88110d7e138445087010da61d0c39e85850f261f32052c8f1014a046458e813100862c6c3868b170566015c0c780f3132a128c535872711fa14fc2e5879306a22d5404f841f07e6106420082390ce503ce58d8057162e0acc098870d08a60dc43a7875916b222c44598a830d5626d416e80f281f7015c58b82b3163e03cc58b817301f503ce13a80f282330ffc098804316361c3458b84530566015c0c7807f06fe03cc4ca80770946227439388fd0d32172c1728793161e046436b40f3962e2c7c07981730b02141c0c682210d4d04c63868b15149615243a1873d14762d644d088b30ec103ce58f87b70f820b4a052c45300a2029458f84fb087203cc0c88b1b00ae2c5c0b98581056605f43e087bd0d4d03ce58b8b151022029458f843900a213ec0b98b1b00121f0437a8b1d00fe03cc16981eb09361dc436040a5962e0af459080a516360ebc25c85970b32064402b850102e607ac098870d11e207b458e8ac5001207bc0ac88eb05460acc2c0817303222bf42d786a6814b029458b411990220a8c1ff839d011a1f82052cb1b00ae0af459083af09ba010c0c882b3023216642cb8131163a2b1400480a514621abc328879306a2027c12440a5855a0a8c46880a511d6128c0ac816d03dd0ab615e8b2116360ebc08c85990b2e04c458e899514d6128c0cd869d06e21e4c411882f0e9e26d42ca830d12a507be159805700a213740218191065e14041b880670f5e108c2dd809b022619f44a98419144a10dc338416d92ee2cdc3f241318566015c0288043065e14041ff83cb0b8a0e6c37482e507220e3c0b688d70d5207bc04683ed050104661d782bd16422c6c26e804303220cbc28086eb05ba030403f8b1d001219441568119137e019c1518130855b0af459083af16361bac06082dd055a103425187e5936a254a098c40102611abe4bb8a3112a50ebe58a88110d7e292c38086af094629ac39e83af0f261f9221bc2f1086e28023f8c00b0fe123ce65382aa854b136c15248d78a02064446b816d03d51ba603f83ff08ca1ba4169417f82fe1052478c70d166923be36d835c8bb726842ed48e18986226459648039ca6200a1d3c02300420e9a46fc01900360e9a409cb1f16421a8421f84d110f91f0e58e821d08361f0a281c96b0a05063e0c7827a8337204c523819a8ca324ec32846eb80a21baa25cc43909711a9e03286a684f309e416648dd964e229a46dc7151d45211e6a3884691af01fc16a48a99b1e22a458b4097812e0b5a419cb251065202674d82668ad32d1c404406d85de15a403648cf8c7a22da3ffce510ffd22a659288a891972c94593482b963e08ac5c2480b9b0220aa3ffc7ff101521fe58b85eb10fd095658b801915e5093612a824d022516d62b0813c807700ac01d85b483e3142427c81f0839b05440e648bd962e363c2e38b6c917315ac08848b78d02099a457c5c70bd922b634a8b251b722c5c6c788a99b2e229e2e38a748a1b14344b747c78f8e2c5a213cb1f09f2109a452c5b5162d10962d384248cb7024432d40478186011a037c021003e00641518811017e2c42031c06f00c504ae0958204914722d41db41f18e1a28ca038c8b50301013e0f8804f00e1227653586da8fd739443f5475d80b21d723e3cb11024a329c65c8db9162a1a5469586cb8caa363a32cce530cb11436365850c88ef2c7c2398b8d08ed15de2bb85610f8d22667a98a171ea9225e3408b1a910b0e843c48d2c829709c40a5481d9a7e2072405c80b1cbe399a2ddc09d00ae108c06085ba90d713544354877968e2e5406f47f7871a1fda43ac3fd027921c643c835e90d70e34176835e849f20b437a824e90bb27cc56f43a187422d6c57a8a030ca5216e2bc857f10f1215620a884f807e1f5a424c5c7106d211e5ad88590639211639688590df910ee21d8303109120fe58f84f900d51d7602b875c8c13088430445c9962a29642e4476388361f2a2a4c54916291c7e58c86f50c361c7c3b14265855e09e404d82648f97))) (q (q (ReplayFast.packedGroup 6 0x166433e88c505020abc14c88d6873f2c540b28b1f119e1f2c590421d843a02a2036c06d057b2c740f940f396322044581406d962a059415e8b21163e2c6c58e84411632029407982751e7e39240fa8db9197234fc41b8b15113e2d8c3f788590fd63a6c3ff881100fe1c341ff8a4b0d7e397c2a487fb01be1dc43b288970e0a0e7c794806d0a210e7e74d868115d2126c58c8b1510222c2438686bf14961fec34f83c10f060ebc1a2837b0f162ac4177c41117210af658e81f316321e542be8b15163a0bbc1ff835081e72c7458d832f073e2c541e582e500860e6c58c83ff01e60af459082a5086601fc19d81970f7a157c1e885990cfa0a642c1808d0a2d0f461728b21162a0cec3de855f00fe180c0cb8391071e0a94021832f022a26b427f8851079a0f4445348d789ba0a9c0bf820091a31f1c41c439f81e605960b28b1909461e4c358416596322392079cb1b163e2c741cf832f07fe234459085810872235c2cc859701e62c7458d88d111ae2c6437a88110d7e2372079cb15008613741e5839b071e0e4403f833b05aa1ef40b2855501e60a9c1e6828091bb2c842cb8599163e10e42c0839f065e12c42658a4b04f61ab43de86070abe02bc43c82650829235e58f8b21087216041f548d1963a233e58c8795163e1f2c2be48a785020a642c1485595f61a0457445b187da16c239cc9a50e71109637a882d0849184e4bc872d0c25157e2af8b2086372c7c2c08429090a2154439412d963e05ac096831b015a07023b7c0c705ce262a304c2670c111ace516887a877305ac1dc4493962a294c3b786b2891b01140de8f2883a33d4c7aa848d0c8a124c05181d0913b087416946eb808613943fb82ed0dd5224e3cc858590521612079c3c701e5144658f858108521814297887301261054284850b05a6144444944eb963a19fc76c884709d521666c78b1710b2229a401ced90eae07b42d988011005225e08f88968e573b6439580f7100a1e0c1d7834506f61e2c55889931002226e0f68e5e912f00fc1c98b3a910b18c426748778b5e1892304c76515d21822439c4850059182624d86088e6b1a9c69f88bb0e69002e543800a909732e440e8d3f05561cd639a884b0d8d21764b286311221216640e8d3f162a34ac34a83730d8d214e33f89ca90930c0c16a484584ca21e23bdc59d0ef520de326877a8f67200442246af9196229c41b87b28c330e9c46f828e8c271abc75b4591949626542c886130c3222c42cf468b9002126c33f868a908f264c42344af92ea12ba423c62f0fc11f0612884b90f8117b657485ed01bd182640289930c111f3679485e30f991e6e2b48491106a201474d87830cfe1e6a422c99301be18bc5748eb712f21f8241cc65911b51dce33f87728c132ac4128842d0f161822419c15d0ec50ef657d8e5e85071fe40b68737113e363c1de873510660a0c5bb482f926624bc439889a8b931e1c2e4882e906b15a457487650936200a345ce9b15d1162e10c85810b160ed4345482f8d221cc41a245bb904216ea414cf5b0c951d967578764902b232c33b4813861a2e52401c80513261f323f2cab10f151f865b88787075e0d141bd85b18f1616c42e4479b90020ebc4c9879b068908e66bc82388f9b2ac412887c18f321e2c2c245bb9eb616ea3cdcab10f160dea2cec7f90b3a1a9a326c81d0fe6211a190c3211e661932215cf6108550dfe7b0837e8b933d842e4464b9ec2192a3cccf5f06fd16f67af85bc8f173d7c2e447859e663d1a392cf310e491a467b38690875f3d9c1d7442d9ece10b2398cf670e6112464c184908ecb1d9424845b38b6612423b3c9830ecd1dae4c1876a8ee71d943b541eb83d627e23b0cb2513f11c5638a8ea48e9f2d1c752434f869e2c6a11cc74f0471135e26b8b14899f1e6c267468b8d162c823a0c9950e810d8e1b18aa0861b211406641e183c20c323a7c16d10291d2e5548ac7154d054e0a982d68e8f065c245447f84ca11fa2d5c56d0432020c3e585aa876335446a9820907611a8e5908aa9158e1a8a131c91304c51b565208a610fb911ce239813707b1133e26786d48e8b3d4c7aa8b6109260994032887908be118c300416d82da1a9a354c8231659135e26b845b03851a864cf86f28b631aa42d8462d96421a8431647439642267c316474194921d6a0c5c167031502c638c80b08d432f84350473d84ce225a39ac1eb1b2d04e638e8f3316e204e22afc55f0af21552345c7b70d151cbe3548f2889372e4424d418b82a2062a390c0091a5904ae6bc8b171b1e171c0958aa4851b006400d828c8e073cfc55846f796360c0c19683228ccb2c6c33282d681af035c58d40418726010402743179632243c18b436389aa0cbc176838d06c5115e21484568b4b169459046d39a7e1b4a375c07106b11ba63868a4314c2144233bcb77109219da369cb151a561a5441c46c190063a8a357c8771d4504e679f87871e8e3d84215834502720fb226ccf3309b114f6525853c84732c5c38788dd109608e2355c2510f0e178c79f46a9890e2612353c7f9110919f602189808cf31dec44f40b181623cc47a38f6108560d141f6864b1eb613ec3818b60866b267c19a44b389660d62338ccb9024a08e2177c2f105de1afc55a82908cb7267c2be8799066911f659089a908f918261f6834489db292c27645cb90ce) (ReplayFast.packedGroup 6 0x21643f5805500c215a43b589f5008a239c0c78e9915d2214c177862f0f061f1c76c8b2917223abc38c89790e3a2dc411240f381e61e443c989b507a108963c28892831f0cbc1ff83c906b612c40c7420f963202943868b151496204435f87fb163609d42a48771112e1c144fa8045161239240fa8db91a7e32e441b889f16c61fbc42c8ed91e7e2c7474d87ff1d5e1a7c2d98801132618bc3c1820f044a3adc4bc87e116e20cbc3cc81bd068a3ca42dd422584ea2342107cb1910221c3444041a7808627bc3f4819709ad063611a8b19014a34fc6dc86551aa211c410281a7034a06320a1c33b09ba010c19783b507fe0ecc1e5841b0736065c1e383c3071e0e441408143054d063e58f82190f5901b650c810704a9015658b818f00aa0e740368b1b041b2c64386837110460f5402184af14d61c3427e8ac5094626540cd8b590db6281441788851369063e0c784d5041a010c10784cb046a059402a420f963201b402a847d031e10bc599856b0ab1083602a81ff82ca2c520c7c06d00aa19fc58c80a504ea32e440e8125073a3a640fa8e491a7e36e47948b1b0d02036e6c786791db22d8c72f8ca70fde2a1439a82670ed61c3c40280df15d23abc79485e31db219fc4e5899304a22c640528ca71b1e05946968b15132a2b1423e8b3304ea049465c870d1a7e36e40708eb71e7a25e42c085af09721e641a2837b10521c9438e8719165219541028a87084208643da895a80c332e469f8db910b208ea02acb1900da015403081f516361a0472f87571e7e0e747248e991632029472f8db904ea32e440e8d3f0cf22d8c54282670cfe1dac6c78125194e1cd438780df15d2272c275406180da2c6c58f8b1900aa0e743ca8ab9041a17e403082a109ca26bc24280da82472c640528d3f024a32e46dc81ab08e2063c10240db963226bc386879500fa2ae40cd899f108618743a58ad10cc210c423682f110ae2754366862714761e044838631116a26d414a82e90e9a0a4c05481230d490186036839d1d322c6c02a8b19014a09d433f85f91a7e329c386879500fa2ae465c81250d023cfc0fa8e491b723ca4079819b133e210c72f8d2d0c3a1d2c5688d8f05061d5c54285310cc211b439a82670ed618ec366870f0c6a037c3bb8ae90caa272c59483c10e36104455881ff080e20842e484fb1db21c7202acb1f163613e4197827501b60cec0308b210872160402a84270542121425087bd0846166426585550de2157416a80a9013a020408b82d7079e0c6a02acb19014a01b458d827500c2329c76c8b1f01b634fc65c8837024a19fc3408f3f073a3a640fa8e491b723ca41078eaf1e7e2c6c58c80a504ea01845908ed91e5234fc724806d073a3a643408125197220741cc81f51b7220dc44f8b630fde19fc65382ab115a1fac3b58805163e397c06f8ae91396264c55887870b5e160421c80db09ba010c27c832f1d6e25e4410837f068a0dec414829b02ba152c1f582190902166416a884903a209e4124860104ca0152107cd2d041e07ac5b187ef0ffe04644028e5f01be2ba475780e1994e3b6413a8cb90cfe36e4400899315621e1c75b897910420dfc1a2837b1052192c3be84fb0e3a1c6459486ca80c3036c0218b1904ea1c340368b1b163e1e5455c820d087e089421382a1090a108c0308427090a108c58f82a1067613e419780350e8e1ef404e80c1107a020408b82d706360adc1e740618e66123c5aa818108ea0c4c33980e100c205c405442259632029469f8275194e1c343ca807d00da2c7c55c80db19722074092867f16361a0479f839d1d3207d47248db91e52267c421819b0e962b4472f85af1b1e19e43ab8ed90e6a2d8c3878a850ffe037c3b58ae9100a272c4c98ab10f0e239c69682250986220c3314225844a19545c88b2912f220844148f5b0b7a0d1414484c58e3a07fa1e7c2af112e082c05142258dda2a1c4b0863a81b72c640528d3f04ea32e441b806d0cfe2c6c3408f3f163e0e7474c81f51c9236e444f885916c61ffc3f781190bf23b6411d87c715d2272c4c9862f044a121c75787831d6e25e45b88799068a0dec41487850e3a036a112c39d1d32392458c81f51b72029413a8cb91a7e20dc58a889f16c61fbc036867f163621643ff81190d0217e411d8ae913963b644c9862f10221c3479f8f291182292c2a48ab1044a2e443b8878712f2225c410870511250a6614c8878873336e441b889f16c61ffc4568ca7117509e644b8f5303a22d841cc82af04f108ee3e38658841f34b458c80a51a7e329c0928b210b0236e457581ab0aaa13146a88d53041208ec2b08599041e028c2c488d2873f19cc48384ce873b01b458c83ff16360e74386839f14d6144427e899516b21a6447e88b1079d14461ce839f07ab13b458a43cf87aa2a0c5aa8516873f3abc58c80a51a7e0e7413a8cb90a222c641cf87930f2226d41e78b1f0e1a16ac59045119a5a0dcc1cf87930f2226d41e78b1f043614cc6dc881d0cf22d8c7248e5f150a1c345ac8a7114c207d43f7806d03363ca458d8f3f0d020dc4411873b1aa622a406f8ed90faa22643cd43d196321c345ac8b151496152439d8370873f03cc1cf43cf91ce0e7e58a81f2873b2c6c197839f00860e6c1c8838f00da0f2c1ea83cf07a60b941ff8b1906760e7453c8b2100fe0a943de89ad0abe)) (q (ReplayFast.packedGroup 6 0xcbc10c819b10ed016e5888b1b065e018414d815d04322c6c27c8581087200d419d805f018e14b4169805b173a090c13884dd109a069444b823680bf2c6c19d80350b02017c0ae821909f210e42ad84810aee159c16988490672066c111833f0c01088e43482218a8e10cc26e804305ae21141ae406180c22c420fec931126607f210bc8b5060e1802108c2190436096458f83bb02e62c4410b82151636092402882d2841f154c59040d9842a0362106c11f042102fe2f5829b0f4202fa0d3c995034d07f60fe824e83ff136c14e41c5853606440e481c483eb006400f8021017d045e525811683d72c7420d862083c315c41fd41df8b8a0bac1c684b281eb03d41a841d18c921c242db8b1d0b9a02442b682eb1289071e590862d0cba2abc29841b78ffe099c30c8b94835b1b741ca8b1a83572aec4998a7e824f1f24093851d0c71069e37a8a4b0ea5066e58b818f8b0228e209acb170b8e363c6bc87f30656227c09a4073846617ac03986ce831b1eac35840a5814a2c420b2c29b01722d520a1ce490d0215cc3ab4135863a202a091cb710f0e10b42d88344823735e43f9832b103a227c69f8b151a561a541b98814822f2c5414d8a05064e107a08ac3ff1632047c4848b0281cb0e843fa86c71af2039432940f3904a2c62073c125151e32e411c81ab01cb029469f400d8ad60032052c0a5163102be0db824480bb2ac402e4061962e039458c805500c2228409a89a3015d039658c806100aa228438680e506a622fc4aa40e59d3603cc653811516363b6458f85811e7e2c64052805500c2039413a811b1a7e32e440e812511421c343748db916b2140c2ed8e5f0a1229c43a483711b1e19e423a88230eaa1cd45b180a71d5e1c3c3d380f703da200442389791d6e21540738d2d03b60f7208acb19014a018413a8055194e046c69f80f31d3632e440e812511421c343748db91e5218445ac85031e7e29c41b889551b1e19e441189630e6a2d8c0538eaf11c21c3c39540f380c21a8402a40e79b1e049458c80a51a7e36e432a820504320952072c44508ad018658c870d00c1038615b864680c30dc402a80610ea22c6206dc6810ad102ce3408766815f25944308ac512aa1a5c2e881c7122e217203ec59909fe1462030c05514422c7c58d805500c20cec419406194922c645df8b1503c2152439d86e113420f7202ec7991042161202acb1900ba018402a8b1680c32c843ca862280ab017458d80e516321c341b88eaf00aa2c6c0308b19014a09d40578b1d0cfe017459980db1db2392474c807d1a5a0cbc021886b194e048c65c812509ba363c059865911b63adc4bc81f51b7234fc41b81eb16c61fbc3ff811910a6264c317870d0946178c42f8ac509c22ca438c871d09b21e641a2837b10521e1479e858101c222cc4da8a8305ba071c3188b55099e069c48b82de81cb039458c805d14d62c6c386805507fe265427e86db16b223f431588b1078e2a0c19e40e5841a2c72070cb1900ba015458d8061015e2c740cd8ac5132a208c59980db085e1374197804314d61c343ad895312aa2d0c520849d08021e3c22c845b087a0c54070822104460d1c232839e81c3155c2cb85990532203206dc0551636018458c80a504ea02bc58e867f1d3234fc65c881d024a017434081f51c9236e479480da815f0cec1da83b3054a180c3de814309fe03ca03ec16500b901860ff805d9632114c58b806100ba07cc74c405d80fa02bc02e8f3f1d5e19fc58c80a51a7e09d465382ab03ea2c6c3408e5f0eae32e441b881d024a3b647248db901ee038476c8399115a1eca070cd2d03d62d8c54282671002211c4bc8eb715d2037c2e38a751096363a03ec0af1632066c02e870d0f2a267c072874b00fa1874568846d093a2562057c061057901760308043163e2c640528d3f04ea32e441b812500aa3b6479f8b1b0d0207d47248db909f210e426e80f3163a3a64653805d015e34b40f58b630fde3abc33f80e101ee397c2d78f290e5e2a14091873d01be200457489931d6e18bc4bc878316e21e641a2837b10521e1438e8719165202cc6c740e19c922c640fa8db9014a015458d827500c22c7c27c843901e62c7465381251a7e32e441b80af1a5a07ac5b187ef00ba3a6476c8f3f0d021c3433f8e5f0b5e2a1439e876b100a3abc0708ae901be06ac23882050bd6026c4488370816734b40c640af80ba015458d8061163e13e421c84dd065e010c2c080b30a5e109c21185a50b2e132c2cc85430de20a6c05780bb018a242c1b2806b08fe21ca059ceaf1e7e3b647948b1b0d02392458c81f51b72029469f8275197220dc40e889f16c61fbc02a812500c22c7c27c843901e62c7474c8399194e0aac45687eb0cfe1dac402832f0b02397c06f8ae910a60bbc558878700ba13740218eb712f220841bf834506f620a414d82190a96039c2cc827903a202cc103874481cf137419780430b02122c0d6805f04f102be16a80a900b6039a02fc2b70911017602a8b1b163209d40308b1f09f210e419785810e1a1e542a280c70a9a045402f805d00b616bc0578423022e077c07340f386760cbc1da83b3054a04543de85990285018658a8b1901e62c64052870d162a292c40886bf0ff62c6c13a85490ee2225c3828f3f0d0239240fa8db91a7e32e441b889f16c61fbc584820f0bc2) (ReplayFast.packedGroup 6 0x2baa01bcb1100c215b404880c705ea0a6c01b817900920e94021803b0069031e58c806100162c442b68037012205e402483df162a0b1c45988b115d6154c08a805b012b232459e405b80162c5416388b31162154c588816480772c64030800b162202442b68b1704321ec4464803a806f2c640058b11006e0a6c01dcb15058e22cc458855302c900de0bc8b11012219cc0308b11012215b401d82f5006d00ee0058b11064e0114030856d0a9a024411f815916322c542e082c70e0214d445988b10e761e9201ac0a901d100ae58c803500c2002c588802b163a0eb42a684df058e2c5201ac02b163a2c4403088a1075a0ed406388b50a9e2c543808b1b15d60ffc45888b30aa615ac58b86d707f201bc22e84150fb100ae0158b1a805b160410c856b02020252015c0e110d236e40308035116a2c6476c832d027603d402d802b163e00b44cf81f0805b39240058b110ae635e465c87f306560494653816d113e2d8c3f78681162e171c6c787f514ea1fac72f80df0ad21dcc58f8581090e10a479f8749005a081444b803b015207bc757867f1002264c317878303a634fc0668aa516521c5475b897916e21e2c39883450d223d6c3c282fd058e34b209dc02b163e01845888019020103860158b1f01ea016c0308b11027600ac58f805b08522c64030856b00162c44284870d162e0fe42c080d500f20bb42418b5301c104ee06a80d10203008458c856b162e08642c08a91017201e207ac0610ad62c441fc8b1681a3035406b405b80562c7c58c806100162c4420688a30d1a0b7c486876f02ca016c068850906de1f5c02180e18a6a2c52068c02b16220c6c58b405b869a134a015cb1900c215ac58889a910d2038458d802b00b622d445988b115d6154c0b28b170222139c3fb405b801626a42eb8b188057002c58889a901c22c6c4348035112e00ac1c9811f007e2c6438080610ad623f42eb88b511622bac3eb805b0aa60b7c0b2840d114a02a4068813a81c321a458c800b135200d4030856b16222c5414d8157008613942ef81c10bae2c5c45a8b1b04320fe443285a10fee06a440f82d701a20b7c206803a81ab006400e862481a713ec2e44069935215d202dc00b1622031c15082e7163e0e5c333404981ea0f7a005cb171636002c5884047881a2e4c024811280172c64386800b006b0c5c43d400b80b62c7c56a8061163208644cb8035001615b4023840d0816102434688a312b210042a580d3121a2d52023c00b00fe01842b68219008e01a41fa829b083a183419d869b0836111c171406980c22c5402d8b1f1632002c20b8047006a038456a8219132e1ac40eb81e50f5628ac5aa8a730e0e01a42f540d38e0e15c41368779129200fc17585ea80d309cc136800b02b208b458c805b163e2c5420b8061012212bc10c87510d621eac2a583ff05d60694185838a808f00d402d8b1f16320184005807f012215b410c801900360074026811f008e180c0698019003a006c023805b163e0184005807f012215b410c80c708361074174806881a7156c126838516720afc034cb1516321ac43d58114801736e4030805b163e2c646bc85c71b1e2b540348f29132e3cf458e8e990cfe0cbc52f8aad00161034372400b80160e4c0c18eaf01a9002e01a805b163e3cf40348f291b72018458c8d791972171c6c78b1d14be1eac3d485cf0d02397c724867f1d32265c56a8aad065e034c223851b1a7e20743fa8a7501be2ba4757800a81a700d4070805b163e018458c8b1d14be1eac3d485cf065e08640698b1900b62c7c58e8a5f0f561ea42e7854b065e08644cb85250a5a1584240885f1712063453589b50fba0b6c58a81810a460c9c169829b032e06540e6822081a7034c05f818d162903563d587a90b9e1a047248e5f197234fc40e85ed00171eac3d485cf0d02392472f812519723b642f18eb701a625e44108f5b031a2c546968ca70015034e3d487ab031a26d458a81810a8d01e610c80bf012a040458a407384320e4c1c680be80d301842b583f9163200d4386821900b62c7c257807300f21bfc03486970d1a034c4b680e1162a105c52c80d5047e1a240ac814f08b609b40d287ab10c6154c2e782db163a106c47141a5962a265c58c8a5f0e961b5c58e8a510622124c0f0820281ab2c5458c82a316aa186c2a981db0be615ea03cc0610ad60fe410c84d5065e152c3fb80790032252c54881110c522c5414b845b0202216c3334079865e13543fb8363082a0b5c20083ff05be199c44b8b1d081a0bc422d803b156621bc06a823e80e71ae44bb853905be190c1b1405f9a5634fc653816e80b72c6c197805b163a2c441ff8b1b00c21f2c1da80c7163208642b6841d162a1bd4048858108720404525807300c2086402d8b1d0f962a5458883ff16360ed4063856d083a2c540cd84f9082a017c3008697060e0d8c0d240738d3a2d540bb83670ce60c1401f82d300e605c403c840f145d040658c806f12b5016e58c8b1b00b62c5437a858104320cbc111825504e2256c3e782a302e228642698101020a0d02111c21916322c6c02d8b150dea066c588832f09f2017c20a869712a60b7c1b182171566292c0d2848f16aa11d410ec415065e13e406b860110ee090418180fd0439069616f8697082a2a6c54c80d70c02000c32b871105e208ac14f405f881a)))) (q (q (ReplayFast.packedGroup 6 0x5ae2e98b2082af002c1d5414f8016126209dc2771641020e0058082825b002c41d41018f3e2c8207ac90d164103a600587be81c319bc59040d3958e2c82066c7ab164102fe4cf8b20817b2abc59040ab80161542050c00b0a1d00ee3d48b20806f0e4c2f882b7055e21e2015c0090ac5009e45988b1044d002e050802b0076002c01b8b1d004e1ad474c8f2900c202ac4da8b190f5614d436c8b03194e1c8c6958a6b0eb23cfc05f40ad866e1c2c3fa8ed91d5e19fc32986128157002c4cf8369004f002c5888b15053600ec0ac899f0156142405688b50016267c01d8159162a2c4414d80ab017a00ec0ac8b1500c22c4414d80ab0a122c6c01b8b1d019e0bc455980a1162e086443280430e26129c0e0815f004e14140cd84c712d20ff42028466804f00dc58e8ab3004e23da05ec4ad16321c3444640ad962228f45198713095902ae01b8b1d1566267c0138aa701422c440308b150076134405588b5015a0bc405e8b1f16360a6c0ac8b170432219411b819b01aa195c48588970816102420284e30b6a221a05ec037163a2acc01388d8815b00dc58e8ab3004e236405588b5006e2c740158ab3133e009c5538b1100c22c5414d803b02b22c5c10c886509a22c7c056825301a601845888b15053600dc58e802b1566267c0138aa7163602b412989e7017a100401d8159162e086443284d10a56033400180e108d229fa070cb11162a0342069c23f14fe08dc0018468817b2c44030803b02b22c5c10c886509a200dc58e8ab3103621bc2e1823f04ba14ac16c8003019902b658f80ab163622d401b8b1d1566267c0138aa701422c440308b15053600ec0ac8b17043221942688043140a12b45118a1d038202b44b4881b10de13bc3d88415017a29ec1c1858c817b199433382d700b2078c05e40ad963e2c44030829b0076056410c8865098e06a4056816b070a14ac23c40ab806e2c74005802b1566267c0138aa701422c440308b15053600ec0ac8b17043221940218f2901561c4c51a8a05022e270c0e08d3f1eaa01a458d8f3f0d02034c005871300760564588899f146a01a458f8b1b13a62814030829b162e08644328037163a2acc011830101c22c440218061053600ec0ac8037163a2acc221852b047e2e74437850b0c65038603581030d3225a42e1891512b9034e74c8e5f1c922c5c2e38d791a5a0cdc195889f1b1e081438587f516ee2a141338b1b02862c7476c86530e5a2e5406f877315d22014429878313262ac43c58731068a1a447ad88211b72031a055c00b1622267c58a829b0076056425686268143002c350402780c200ec0158037163a092c01389650dde17fc38b836d04521b141618356804f00ec125821b00162c4458a804300c20a6c0ac802b006e2c74559899f162e219458c87ab136a009c08b8a35147a1c4c18f80c90ca214240e58857060e2c7c3d786c302e6164c23b40279636002c58c8b110076092c3d589b503022c5c58a804300c20a6c0ac80370056267c386862700d22d6450284ad1386274c34c8b1f0a1207042c08027060e032c18186e705e60b6c17b82fb07ee068c0cf8171088611e40bd80ad093e06bc0d881b50fd9009e58b800b16321c3401d824b0f5626d40348b1f0b022d642848b11162a0a6c0ac899f0c4e12b45028b1b0302086c02180a1004e03043dd4027963e142c013872881432c7c2c08b11162a010c030829b007605640e0886506ba131c055852b025900ee01d800b006e2c74015899f15662e1c74c8f2900c22c4458b82191632034c58c8b170076002c01b8b1d0056267c5598b110536010c05088b50e1a189c2eb8b5916361a6458f850906620bc42c089e10ce6241c04580850a161edc0b88479099a17ba069cb151a56292c14882c70e0214d439c863905e22c6c45a88b3111a276c2a086570aa627ac58f8ca7017e2c5c3dc887f02e60084180837c817f3b6458d86811cbe39246dc8d79066e0cac44f8b63150a099c58b85c71b1e0e843fa8a7501be2ba4429899315622c440a18773078234fc34a83170ca6031c65c8821024a18fc06940a196322c5c01b8b1d0056267c0508a050c72038403082190016267c588801b003e008c05f85250a561c34098888d019a2c6a070c03b006e2c74015899f15662e1c0508a0513be0bc43b480e1163502860158037163a2acc4cf8b11170e010c01d835b05e20a441ae867b00c22c5c10c8b1b072601cc2f5852501c22c4414d8151038202843e740e19622105404580d180860a6c33940cd963e177441383b908f5031e58d86811cbe392458b85c714ea037c5748d79117a2ca44e3405b9d5e19fc536403b806e2c744b48b1900761eac3d489b512a900ee01b8b1d133e2acc553899d006e2c744b4803b12b201c4206800b006e2c740158b19162e2acc0e7899f154e08640cd869d0e1a03cc30e847504b60954068888d019e291c17885c313c209fc168403b801600dc58e802b16322acc4cf8aa712d2292c29a863905760b1458c8b0312b2205c407849c806f2c4401b81f3162a01840058b11012215b40ac8b19058e2c5c45988b102ee154c581403787fe002c01581f3162a292c01b8ab300c215b44cf8b11170e0a4439c863905e22c6416387010a6a2c5c58d88b51166223410c865713b627ac58f805b007619ac06b403b80c22c44048856d1192) (q (ReplayFast.packedGroup 6 0x3d4c322845f08c618da023c05d034611bc2d6402b824a32e4156802b16ee073201dc219117100d632082d6804f29441d186a90c35007e6538001162a007c01d80cd136a069c00f8b1f004e03d44ba803b019a26d413e895504362c440008b150e0202fc52586a30a7a1b545288975081a100458b8b150e022c6c30d88230e761274236861f12d60b2c58e80450406077c197895b0869007e04687a300022c5404c81ff1622024458d80270c462c7c27c801f0332059458b8e5f006a1a5469583370f1235e4195889f1a7e194c0f7863d086e0f5c3d387011db23a6c44d862d09a2034c05f865d017a011c45081470d2d011e724868107fe037c574849b060a19cc4c987650b5e00fc3178eaf0bd602d4023823d0c2e3ca4226845501c1011e0008b1501322c44048804700022c54380866d1971011e58d8e5f1a56007c69f8695006a35e419b832b0f12227c32981ef162e363c311889b1e7e059476c8e490d020ffc06f8ae90d163adc4c98ab10d560494339860f007e2ca4058403580022c546958337003e1e2404c8d79162e363c2e387f50da62e52013c001162a007c38081cb116622c4107819901322c4458d816b0d02292c03b8f3f017e14fc5388e5f02863924013861d1d3635e4695833706561e2444f86951a7e3b641138b171b1e02f42e387f516ee2a14133866d1972049402f80a701be04646538ae90c1e126c59489930a1a18bc0b6402780022c5438080bf039626ac013402b997204940b7401f9636015c58b801f00022c54380802b0436123c58a80bf0eb214fa015c13f003e2c440008b1501321c0458d8055027e2c440008b1501322c6c015840d11461a5c4a980f512b205943118401163e141c0b98035008e1a242c382a8806b2c6c283832909a217d403280348057000458a801f0055015605f816b0396292c29f8591005622d445988b1111a2c7c20682df044e083c36489590ade04040b2809f12fa232411f84150cca0c8c32b830705e224a40a6828b057606640e34047963609c41378035882a213c332402b8e0202fc0e58a4b0b2222d445988b1111a2c7c158820f051a06343a1401f96222c6c0008b150012007c015821b0076033407a89b50692060409f8b17081a25dc1f9809d163a024458d8501065e2a340288b9305620e4c20a818d0bea0504169884105ca03141ed402b80022c5458d8009163a024428081ff0c462c7c1ff8743162e13442248173042201540c68114803f2c6c0008b1500122c7404c801f0d6625dc07a8b1702ca1f142df866a803f2c6c0008b1500123a6c1f88e5f0056050c75780f7065e1a047248099111e008400f85011af234ac76c8cb900ae04fc18e8b171b1e04d404d894b0fea2a1401a8977008d00d66dc8267194e2b2407a8a75100204ac31189930d822ca479f862f0a1a1c6409c402b914221ec1a48697081a047409f811312ad000658882bd0086000414d8035007603344da895508022c5c07a8b1b056619cc05f89ab045e06fc48e82310192045c0158a3480ab2c7458f82eb060211ca01ac7a3057900060f98001006a2c5c0468db916361a0474c8e491cbe01542e38d3f1af20dd444f8d8f163a16743fa8b77150a099c386803b019a26d40348f3f02863b6453a80df15d21dcc42989930c5e016c091408d8f462c7201ac0010e1a05aa000c229006a22844348b1d0d2e09f44aa840112d62c5c588829b081a228438680bf0e821b8450d8b1f14e2057405f8b11011a008400f80190e1a2c6c33983e1008a030405486a30d3600041a08b2d00b2208c18c820f01e500d6114803504522c44045804305361e8c01d80cd136a06043394035963a2c4402a808f16360cbc010801f00860a6c1ff83cb05ca2c5c09d81ff0296085401a413b84e2023c09d83cd129508a60f98b1d0c2a07cc58e8b1110d22c6c1978b1f0f46086c01d80cd01ea26d420681810a8e10d4268822e844b010c26e82a710ea0b5a0dbc70105362c52056cd79066e0cac44f867f1d5e3b6458b85c71b1e194c056870b03de1cb40da87f5150a06dc400421f9db22c5c2e38d8f0cfe3abc6bc83370656227c5b18a8504ce20040da805b15d2037c53a83a10fe902264b489be8103010c14d8b1d002202441ff83f50f3900f610f8081018202242b68049007906c63c281cf03621cbc27d864a83232c5414d8191008613743ed41eb8c9a0e620edc38d0dd5005e030865b16410046008801703d506c60ed81b1085506a60ed81a90859088e15180e2844325a44b2835916fe0d6a016c02d162d002e304800b1069031e02a80c68427172c58841c5838a2c52095c0a5025504be0978b1081ab006c06a420d841a2c42059c0b31635080e2c0899083ff15b44fd8b2083e3165c0ff407d856e01f20b6c12300161f820a2c21900162cc204cc0991641050605281450282084c2b7816c83df35e440a41e58efe1e9a0c4c18900b5075e3c18267035220041a289930fca075a0f1cd3f117608e20f0c78303521e2c0edc1d70689015602a8b1083af0fb4005837a80d301a4590405d801601720e7c00b11250736005880283970cd459041b58016211a0d8c00b06fd06be00585aa8353002c1d741a58016162a0d1c00b0f81067e00587cc832f002c2d24195858e2c820c6c87f164105ee00587d282ef002c2aa414d829a2c820b6c5371641) (ReplayFast.packedGroup 6 0x33c170810300a6011c02988a1162a010c00f829b0e1a1424724821916a2027416989d9029221b44ca81c306ba01ec20283fd00be1f3c32f8674808f019445080590e1a1424724801f0432100420283fd008e1c342848b1d1d32007c4ca84fd0c3a291c034817508d61d742ca843d0e7d01a628482190f9e09cc136868700bd011e58f84f50a0a011c131406586ba28144368b5d13b21ff202acdb914e9011e021827304da279405184e906b9001e4f280d8800b007c00a88a10a9628945168b1b071a004c0128b1d000e005458d88a1071a004c0128e99163a001402a80250026005458d8b1d11420e3474c8021004610344ac84010f1e0d8c6958f2916c2011a02ac389019603bc3338f5309ba13546958f29008d001e58a854709ba1e3c0ed804307fa199c4ac82f10196103424b84f9096e12f427f84c1163e051454f82c106f2001c53e863905922afc504849c808f011c79e85ae808f3b6458d8e5f1142050c33f83a71c92007c03080090d2a1a9c6bc8d3f06ea227c32981ef150a099c08c88051d5e20044c9825111960192002cb1b11420e34254866702063d4c3fb8f29003e01842a584f309fe12f425b8145026613e479e8b1f163a00245148e5f0286392474c80051af2011c12781fb03d20742023ced91636002469f867f1cbe0e9c2e38cb9103a07ac6dc81191b1e20143fa878314ea037c57488531326016c02e40158026009458e801516360e340238b150042008c4a9840d034e2c7c27c8528808f1e3c4aa4015802a004c3ba8b1b008e0c044454047876e2c6c1c6838880272c6c45a832f0026005628487748027007c58d8025163a0cbc45a867f1d32397c00988b516360cbc3868a6b16b1004e0388055002600544348e490286254c76c8977197202a4757870d01ee011c3688377064e1eec58a4047963e0c0419788b5074e01ac3a484951e523d544028db9008d01561988b1f0f6e023428540259636007c030856d01220ffc012806900aa03bc09b810302520f8c1da88690e1a01e458a8601116a0cbc285837709da023202ac025003e2c6c1ff8061012215b410c8869071a0bac03b80f110620cbc2a58039118e12ac258805501d205142bf81f903aa1e3203bc01f00c22c6c1ff802500d221a41c6870d00f22c54047801f116a0cc4196807f05a601dc570408f8b8a231c01c8a050c02007c1ff856d01220bac18080eb163e0f8c20d80770261023658f858102e221f203cc2eb071a02442b683f500861da41ac88b50662138c334841b00aa0f8a034c02516360ffc03c8025003e2c6c1ff8061012215b445a88a10b8a231c034803900860d540ad8b150e02284c222805507c6106c03b8451132a2c7c0d28505030a118420985a30b3501e6284886900d22d640f980b880ef11144ca809280ab02442b6821907ca0fa41e280ab0142061c0c281f8804b007c58d83ff012215b402483b3076a0bac1ec810f026e03ac012840d11461a5c1b0876900722c5416989d90c0201a42764025803e0ffc03080910ada0bac1ec80eb026e043c02483b50766009400f8b1b07fe02442b682eb07b203ac09b810f00920ed41d98055116a22841b088c700d200e450282d30e1a01dc4ec40558a12007c58d83ff012215b402483b5076601e4284801f00c215b458d82190e1a015420e84f9162a069c58f407980d21dd2012c381071222d401282d305ea276458a81a680d312a425f88c680ab292451b402d805a2c7c535870d16361d4436d801f00c217ac65c821900aa3abc0168b1f132a2c6c3a8870d14d6397c0a18ed90d02392479e801f00c2086414d860d07ce1adc01d8b1d1d3215842b38f290cfe03dc40280370566015c02f807d001214040e48191012e108c2048aee80ab2c542768a4b00fa152c034856d07fe0d9c02a838505460a5c2bc885b0d5a1de41ae88310812068425584b1078602aa034cb1f162a34ac18e84ed0d2a3abc3a88e5f02863b643408e490bc63cf400f80611af22c7474c867f001203dc69f811b06e62a1446582671002264c317878300cb01846bc8db9117a031c5948b710e321c740d8405f9b723cf4030853f1a5a087a01bc7511c9236e40308d7919721fcc195889f0bc61e0c58e867f1e523a64757812516c62a1413388011326017402d8ae901be329c0f1402d8e1a007c03080351e52160402a8b1d003e0864016809b05ae066a016c01f0b02018410c85eb04d634fc6bc8cb90fe60cac092802d12aa329c44f8b1b12ca1a0472f81431c9219fc01b8eaf1db236e449681e316c60a8c31e80b301be0d9c40285691d322004574899300b6094425c805d0346073c79f807d0a960cbc39281a70e3a2c54696871907ce1e3c5948561071e0ec40ce4035843215ac0cb817b0a7600d202ac56d00f1011e33f8eaf00c235e43f9832b113e2d8c54282671002264c1288b59035229ac381878a806f2554200801f0b02018410c889909862d84045895b05460b3c1b388650ce62c740ac804512a625840218975050900b67578e5f16363b6400f858100c217ac6bc8cb90fe60cac2e38219116a228472481430d0236e4016801f0bd6086415987e6805b207444f8d8f14721f3c016807916c61fd416b83251e5215842b3856d150a29d404d894b04aa099401b8b1d1d3222dc3b380df056e20044028ae91326016c25c86ab008e))) (q (q (ReplayFast.packedGroup 6 0xecc59f89551a56329c1d083370e6e35e46dc81e51cbe227c5b18e9b0d2a039c0f685b315923b6427e8f3f163e22f40cd86c109363adc0da850d12f22ca47618ec50aca25ac49e86bb050d00c658b8219010500a658c82bd1a56329c1d083370e6e01846bc8b1b1b72079472f889f16c63a6c5888b150d2a002c07381ed0b662b2452584fd1db23cfc45088bd077a1b0459486810d1600ca005c2bd1a560cdc1d0873700c235e444f8b19163636e45b181e5162a292c27e8b1d0ada2c440488e5f1db23cfc34a87011d3614e457588c902f2002c75786b912ee39244a98b171b1e1a0454288b50b8e03941338a750b66037c574868b1d6e06d44bc8ec3064a0f0c32b400b963a0af458a8b190e02292c27e8b1f008e2c4458e806101220af458a8b190e0214e457581790ada01241ef80950062237c11f835108b63ca44818a4b09fa2c7c0ab83670a2a34ac19b83a10e6e35e444f8db916c6079472f8ed91e7e1a5474d88b511422c5c6c78e490b8e09b40728909007e2a1453a80290c0e037c28981850016064c0974047835e2c5a009cb111142184458f8013008e254a009cb11000a029410c8b110bd60d9c0098ac2808f10344bb8926805711144ca802a807b2c741fa841b007a0b4a019c50d036900ae0418b1e804b2c74048856d0f862322011c01f000a17ac10c8023002a2c6c01687091702022402180250e1a20b42f28a6b0db61adc1ae81ad0bfa2b643e74025843217ac01282d70116018c469402582ce1f3a011c015000a00b400f84d1011200942b5802b0116008c068402b803e005403080250ad6217c4ca85670ade00ac002802d12ee1c242bc857f09a22c6c2f5821905ae0bfc01980530066056417f89951702022414d80430f62021402385b9022e1ebc0c5850b1422279c17888cd0ed20e3c43c82b5059a0482029cb151496109435a80090a7e167c327898f077e279c47689588047007c045885f132a001401685fb12ee1c2458d85eb04322c543808163084a0024347802311121ad4151859f0c360e8c264898e808f25dc38489b7084a011a019c9770e120bfc4db899500460a6c021815100a60bfc4ca8a4b00661092029c037008f29ac3af81c10e1a1ada01bc151132a045c019c6391422062a011c9b7132a17ec58a87010045009600a8005005a007c4bb870909a22c6c03085eb04320f9c1c28025003e018410c800507ce2c54016806f1209009616b8995004900ae00f8005005a25dc38484d1163601842f58219088a14841f385d9070a2c54380802505ae01bc58a8445089a292c3fd8126804b2c5438085fb05fe0fe44db8023884a0024525868f0a7e1fec31c8817101e27b44034015800a00b400f80610bd6086458e8367036e14e2009c4750fcd00161d38021003e171c58d8e5f004a2c7474c867f002600544508e49071a15cc0028eaf004600ac58a8d2d0086076c7948b610e1a00cc0128b1d002a228458d802b162a007c69680430cfe3a6472f81431d5e03dc002838d00260e9c044835d140a13f479f88a11c9201846dc821e80671064200876906ba125c4368f3f006d00ae38080231d5e001400a88a11c9215cc58d838d116222cc0098025163a19fc74c8e5f074e008400f80610b8e35e434a802b000a13b2015cb1f1e7e1604180802b163e007c79f86950cfe050c75780f71c920e9c03081db085234ac0be8d3f015900ae7948b611496014c69f804706ea0b8408189d900b214244468b5d088a0b7441382d302ea00e40158d3f0d2a2c7433f8e991142050c75780f71c920e9c00f8061105a02b438f8d2a8057106405480330802227c1ae8ca7005606cc695405996362c7c180838d0c01011e4508e490ae6007c0308d791a7e0dd402c801f00c235e469f83751142050c07b80890ed234ac19b8789113e011c32981ee80b31064200889f0ed2329c695802a80a72c6c58f8301071a141c30040479142392403240379b1e01846bc8cb9024a0c7409a87f5039a329c56488128047001400f80230b022c7c276801f0046160479e8b1f004a2c7433f8e991636397c00a88a102863abc07b8005071a004c1d38b150086076c7948995008e1c9c1ae80891db2201401b4047803e008c2c08b1f002a228458d8995000a0e34009826101961c9c3334023800a2c6c00a88a1071a004c010802300be009458e800516360054450838d0026011c5be80cb163e199c3418a050e02265444640479d5e001458d801511420e347248013004a2c7433f8e991cbe0e9c00f80610b8e35e41c382611a7e0dd40238053021632e440e889f1b1e1fd45bb8a8504ce200434a867f02863abc07b8e49074e00840308ed9132618bc5b084ed1e7e02b40f08d2b1562076c7944053963600541c680131cbe00940028387008e13b458d8015071a004c1308e5f004a00141c380470a122c7474c801f163e13d4282870d00b222c4459802104322d845258b5d00a61c04086882d0eba05d412f405385ba32e4029840507fa279413140539e7e2c7c69f867f1142050c75780f7071a39241d3806100a6040c24187691e52046c032ca8504ce20041e081e115623b644c9405f871214a40658b1f0cce265439340539e7e014c34a838d1c920e9c4ec82d305c21da469580ac808f1c342848b1d0cfe3a6445081431d5e03dc1c688b111660e9c00f8b150086) (ReplayFast.packedGroup 6 0x102425289370341015e1d087210d4d015646a8937094901366dc8d2b19720c7458a869500c235e456486ae80970bc44854035962a1ebc0e2402b865e152c27984b7028a21e4051835c801f1fdc01d400b8f0e06c2003c4d91e52178c3558725039d001658d801f00c22c5c2e38d791b1e10ec10c804b16221a040318d3f000e1c341ba8b1f1e7e227c01a8f2900162d8435387f516ee0f5c3d38005005a015c13785391285002e0078393003e018c0038b1f006a01846bc8d3f06ea227c72f8f3f1db21a0458b85c70432363c005804d1d5e19fc35388690fea39240a1802b16ee15b45428e99005e0152007c00f1621013603180071e7e2c7c3868d3f003e1bcc026801d0036001c58f870d00162c4429c811f01aa04240448212809b2c4472f81431c920e4c01f80611af20dd444f8ed90d022c5c2e38d8f1972047c02680d50c9a1fd45bb8a85005e01940308b170b8e35e41ba889f1b1e19343fa8b77150a002c33f8eaf0d022c441ff8e9900ab099c40081b500aa0622032c35d10ce284c06180fd0182041437b889c80c7001c58f8063003e2c5c10c800b16220014134800f051a106407e89690419018e00f8b170432001c58f818e80af3b640058eaf0cfe03dc2c7880503ad00ae0058b11007e00744ca89a300562c7c02b895312b226d44b482dd06c20f2405d851e80af103406a400580962c4400282d68097007c0258007163d012e58b858104322c4458b8019005a012c58a808b0e02002c08e825512b6041c044822280a708f45b7824680970004588402f9d5e00ba01bca0b157624cc56582570dbd001e029806100ae3b646dc80071a7e35e41ba8d8f162e171c37d87f116c60f5c3d380530432002c33f8eaf0bc6265458c870d1cbe2c6c5358b11150a13b45ac8693162a22d414d86810d4e1d9c00980df0ad220044c9862f006e2c6c3408b11162a34b472f800b006a012a01bcf29033e068c01b8f3c80af2c643868a6b16ea3922025c54f1e7a3a6410f40378336016c5748e990ada0ffc2ea807913ad001e58d8b19014a014c58b8b1100c6265434985d7026222d450280370ad60fe400380190059001e58887f700160b5c0034037962e2c444ca85d70d2604c450288b500ae002c08b84ed064e056458a829b006e000420a866700960b5c22781dd03ce1af2031c053162e002c58889950d26175c09888b5140a018c3868b17014a08640058b110ad61fdc1fc853903ea044420a803f01120d72031c11709da056458a803716220c9c502800b01120d7420a800080a71854005404f926e252c20a404989762a9201acb191622002c0038035162d011e20a83430696055201ac0611622001401a4007800e003e45a8953163622d4197870d16b22c6c038840d001d001e386801f0ad62c6c434804d112e0e4c030803f003a006c00c87d708020ff4202808912b210641c3862507060c1c0af80470092135427f835f05ce2c5c00380a88093142458f840107fe265444689d513a227142e189150dc5011e4938b16802f00fc58d804d07260cbc00b840d070612a4434835c802f047c01f8b1b065e007c2a5804d0726007400d801912be195c1ae87d7086612a425584b1162a005c380809107920f4c484801f15fa02aa00bc3830c02102420580b7162e0bcc0a2820d05ee1de4082830f052e08741844003963622d401f88a10726005c206835d00062c740058a2d145212a425584b1096a007c10b827b0f86053c2688b170b0220aa013cb1b007e0cbc1db8017803a006c00c8b1b0c4a014c0318b1e801f01341c98509070600fc0298471065e29845388017023e00fc029832f00160e4c65387f90cfe397c757870d065a0cc40318f3f163e225c46f8471014a013c0e981d90eb235e458a8d2b041a0cac0ca889f12a636e40548b3f0c3625dc5b1877f01ce003c4848817101e3ca4048888300c9005e69f86a70ef6005c023800b0e1a225c01f811f037606e406e895504fa088401382f10355011e69686530ec200fc029800b194e19fc72f8eaf1db2018c79f8471003e01844a988691b7225dc724814303e62d8c073819d150a3a6405987ff00d1005e01f8053001634fc3bd870d0d4e19fc72f8eaf1db2018c79f8471162a34ac00b81950ca635e46dc889f119619dc35781e50c7a02cc4a9886912ee3924024823b008d01a659488391002271c0da40659d320732023cb2901b61c54400804680c729ac1c98b01162a100c386874111dd014e0268393003a006c00c88b511420e0c1ae8625140a12a427e8b1e805b0014016400180420064045811d00020184040805300bf00b458b4059880219ca029c08911a5012669f87c6808f016c0da40338642073a018c5690d1500be3b384910cfe2022014ce9b1d5e16ca009cb171b1e22ba005c00b003e2c62005cb1d057a2c5458c8b17043205e40058b110122292c27e8b1f0e0204940cd80291632397c15e8b150d2a34ac6538b111b1e039419b83a10e6e01846bc889f162e171c5bb8e9b1b7229d40f6863d086e0f5c3d3800b16363b6452584fd1e7e1c0458e8cb9159222f41de86c10eca126c0da850d16520d3c0098d3e80532c4429c80e3005e108c002400b963a15b458c82bd162a292c27e8b1f1622030406187b700620af458a8b190e022c74757802916b229c4530827d14960184588800b0186)) (q (ReplayFast.packedGroup 6 0x2c640008b1500122c741ff806101220cbc3868051000614e40128415030604240064003802601647248b11000a001c58c8001162a002458e8e5f01be0ffc03086811af234ac19b832b0d2a15cc7578ed919722b2418e8ca70ec207bc3f5800b0062264c3178003000a001c58c8001162a002458e805907fe3a6c280832f149634ac3868051024a009c0d38b1f0082035c59487e302c200f402a400d81f2038a000c005000e2c6402c80510022000458d850109ba002401a804c80171fbc3f5802e800f2c4458c800700162c6c0068b15001e03b437a8b1d07fe02444168b170c36242400a400f80162c6c0068b150dea001c4168b17163a186c00a803f0bd10036002833b0021002e003897712b2001c006800b08021bd441680050b7e186c00b85af05462c5c0cd858100da0b5a006c00712ee2c7c005890512b2258441686f50b4e12bc4bb870903fa13dc342844b006e13c2005cb1b000e2c5458b8977000a012c4ac40079b7234fc01180591c92004c0308d7906ea227c5b187eb0ae61fbc76c8b1b1cbe1a0406f8569005200b40f98e9915d2126c4c9862f000e2ca40058d2d0d2a22f2005cd3f00b2392400980611af20dd465c889f16c61fac58d86811cbe037c2b485730fde00a401681f31db23a64574849b132618bc0038b29033a08240218005163213740118ca7024a0004102804d009212f427f830d00563632003c05916361a040098e491cbe037c74c8ae9163a19fc00284dd065e3b64286800b001a01840028b1d0cfe3a6414d805909ba0cbc76c8b1700360ff400e8eaf0e321c7400780068037016402180610536001426e832f0a8e10cc1ae803b00350036006890b0066001c262400d8bc613840308005163201640008043053613741978ed91d5e1c6438e84d9000e06c42b5842f001a1fdc3ef81531e79002e76c805916361a040098e491cbe037c574850d1e7e002a019c04300c20a6c002800d0fbd00760028b1d009601f4030829b0a96007444b820b0ade02ba016c01300b2392472f80df16361a040308ed9162a34ac34a819d16521d3c24d89930c5e292c37c805719722c5469580590d2a01840ce8b290026392472f80df16361a043a78ca71db219fc0198cb9162a34ac02c869500c2067459480131c92397c06f8b1b0d021d3c6538ed900ba016c0168f3f16322c6c02c8441162a001421c804500b20ffc002832f04f600e426584b515d604b41ad4045967e0cbc75785af07fe02442b6867f0df2292c6958ca7024a005c0298065008a013c3b68063057206b417c8605008d018e33f869500b22c6c3408e5f1c92018476c806280cb01640308695000a2c6c19786811cbe329c0928e491db206f4031c0070e3a07da016cb1b00b200142d783ff00c219fc58a86951a561a0472f8cb9024a39246bc8ed916e21e1c0d8871d1632005c1478eaf07de3634016405d80b2018433f869516361a0472f81251c923b6458f8f3d0bc61e0c02e8ed900b501765b881b10e3a3abc0fb40339d321434005867f0d2a016458d86811cbe049472480611af23b6479f85e309c22c5c2e38d8f0c7e1364757803280172dc400584c480af2c7474d804116322c741ff81a70007000c58b802c80833b6400980591c92397c06f8b1b0d021d3c28683ff012215b458a8005065e2c7c79f85af16e21e1c58c8eaf00162bac02987190e3a3b0c76283f10d3e24fc3b68af1009e123402e403d8ec63632014c773005100460308b1d00220ffc01e401380c235e400980411a5a2c5c2e38db914ea2c446538670809b2c6c19780668083004c0268b19000a01040f98b1d00122c6a020c013197234fc40e88ad004723cc588401380c236e40118d7900822c6c58c8db9000a01846bc85e7163a015c00940419032004a011cb1b1b7225dc00280611af203fc0768b1101862c642df8b170026254c3538a2d103209a4020802301f500160028b1880b32c6402c8751163d01665758869163a018400284390ada01640a7817716360cbc27c8b1107fe2284265802704f6106c46180d70c8101662c08b1680ab01846bc86fd1b722a92027cb150b82013c44a4053962a1bd417f85a9010e108c0228796809f056403a401b9632012c030829b04320e341c980730c1a15bc00d8063094a1ec4027401b800a012c00d806100fa137419782191622152c021829b00c619cc1fe8055071a199c17880cb0206170c2fb8053048e2794279806680ab0014025806300c2086414d860b003a000416b405382b229f447a8445107d012e03e832f00c225a44b2878f03e210cc588838d072201cc0b48043053615842c4805910f2022c157820105ad006e588800500fa1374197854b0086006c00e804b00a605a413685eb1492199c1ae80cb014613cc300401b800a0cec03e8061043200b400d8561028a09cc30180851671014e030821900c61ec419784dd009600745c7829b0086152c03e8b3900a6149c0a4848105aa015417882e10b860b5c49b88d480ab2e64032805505ad0196197866710e20ccc157836a80c70cbc26e804b0536010c2a5807d120e022c43787d105e203c43338871118a10540bf83a88097018410c856104e601cc59c890710de1f44573401d80fa137419780610432006c2b082731672241c43787d10095006e44b820b040e0e4c00e801b0032152c09e82250146) (ReplayFast.packedGroup 1 0x1c8ab12e6254a000cb19003e2c6c5888001162a00140038b1900a200243e180030032008402f8b1d0ada2c64482806f162d000e5888005000e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x400082008844000004080001400000000000000044020000420000080000000, 0x400080008848000000000000400000000000000040000000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400082008844000004080001400000000000000044020000420000080000000, 0x400080008848000000000000400000000000000040000000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008844000004080001400000000000000044020000420000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400082008844000004080001400000000000000044020000420000080000000 (by simp)
  refine peel_all [31, 53, 58, 77, 86, 90, 154, 156, 175, 182, 206, 210, 215, 219, 229, 235, 250] 0x400082008844000004080001400000000000000044020000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008848000000000000400000000000000040000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400080008848000000000000400000000000000040000000000000000000000 (by simp)
  refine peel_all [90, 154, 207, 210, 215, 219, 235, 250] 0x400080008848000000000000400000000000000040000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
