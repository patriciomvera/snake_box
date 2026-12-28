import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0x120890))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x13225449885) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a0cc0a813)) (.fork (leaf 0x1da2b45282d) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc33857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23c4748c9)) (.fork (leaf 0x110a1f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1f43684d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3785f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1021f43085d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021e434839) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b46686d)) (.fork (leaf 0x13224444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbc571238)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 54] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1131c7)) (.fork (leaf 0x1d21e434829) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225c43817) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf21dc1c837)) (.fork (leaf 0x1e230458891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf21dc3a839) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b452885) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3105209411821441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21d432835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c22844f899) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021fc3c841) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d62b45588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a23445885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc1d7c23c)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x19231442845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa2043e85d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xc214424811) (leaf 0x15229c14827)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1101e9)) (.fork (leaf 0x18a29442883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb3d60234)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3346588d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17626c4981b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23846c859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf3)) (.fork (leaf 0x1d22c454829) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23bc7586f)) (.fork (leaf 0x19226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10218428821) (leaf 0xbed7623a)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xf61ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644b895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe2043f877) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc216428849)) (.fork (leaf 0x1762d4598a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18e23c44887) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xb9d6c2d6)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c6388f)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x10f1fb)) (.fork (leaf 0x1141a1) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10e21441803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd212414809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1a625c4a893) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc4d82302)) (leaf 0x1822f4588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 2 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x19a32462885)) (.fork (leaf 0xde19c31827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1aa2644a885) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10218420821)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e238468891)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12781e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a464869)) (.fork (leaf 0x12a23442883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1a2334658c5)) (.fork (leaf 0x10216d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4748d9)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1d638c35863)) (.fork (leaf 0x16a2cc52835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1f21e434859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xc3)) (.fork (leaf 0x15229c52829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15226448889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbdd742e6)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xda1ac3184b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1141df)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc34859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d432835) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822844c821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021f430841) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17e2dc53897) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x9211404805)) (.fork (leaf 0x1d62ec5582b) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc768e9)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34466))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc3d8023c)) (leaf 0x1822fc5e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ca31442845)) (.fork (leaf 0xf21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x16e27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10c151) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x106a0b) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63bc758e3)) (.fork (leaf 0x18a2944a885) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb55632c4)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3e879) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x19a31446885)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x112a23)) (.fork (leaf 0x1b22844c895) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c236468861)) (.fork (leaf 0x1fe2043f83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f21e43a869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e29c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x14e25c47887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xbad6e238)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1e43b867) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14624c42883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc758730c)) (leaf 0x400608bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 3 1 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc33863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x16a25449885) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10f1dd)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x16e25c1b817)) (.fork (leaf 0x1da2f45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2384688c9)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23c474869)) (.fork (leaf 0x11a22442883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17e2f45d83b) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1da1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc74879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c71863)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ca38c32863)) (.fork (leaf 0x17a2d459835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f22043c859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1921a424845) (leaf 0x60040)) (.fork (leaf 0x10d1a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19226444885) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xbcd722e2)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1d2364648c5)) (.fork (leaf 0xde1b435863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b817) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1021e420839)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021e43b869) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3105208c11021441004) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb7567236)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c22844c891) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c718c7)) (.fork (leaf 0x1021f43c861) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1201c02803)) (.fork (leaf 0x1762ac5182b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11d633270))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xc2d7e23c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 2 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 5 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x1ca33462885)) (.fork (leaf 0xf21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2644b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xf21a41c829)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c49853)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14a25446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xb45612c0)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1fc3784f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x19231444885)) (.fork (leaf 0x1ea2f45a895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x7e07c)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15623c4688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xbfd7823a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 4 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b22844c897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c237468861)) (.fork (leaf 0x1fe2043f86f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762d459833) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x1f22043c875) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e23c43883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11c808)) (leaf 0x3783f05e8ba1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x105175) (leaf 0x12681c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c42883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea654a)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc6585308)) (leaf 0x1822f450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 3 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1aa32462885)) (.fork (leaf 0xee19c31827) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1fa2043e875) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1c628c31823)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xfe1dc33837) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3745e87d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23a454869)) (.fork (leaf 0x14a25442883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11a804)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ba334658c5)) (.fork (leaf 0x10716d) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d46c879)) (.fork (leaf 0x17627c4d893) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1021fc3c877)) (.fork (leaf 0x1ea2d459835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x6604c)) (.fork (leaf 0x1d22a452829) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1922a44c889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1c220430859) (leaf 0x11d88a)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644b895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda19426845)) (.fork (leaf 0x16e2d459893) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f21e43b859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12e23c44887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xb8d6a2d2)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10e1a1) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23c4748e7)) (.fork (leaf 0x12621c42883) (leaf 0x108609264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3a05406805)) (.fork (leaf 0x10d1ab) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1a22844888f) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc458123c)) (leaf 0x1822fc588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 5 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x19231c43847)) (.fork (leaf 0xd219424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e2644b887) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc3a869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a2b452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18a25442805) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xb65652c8)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021fc3e841) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1c236450899)) (.fork (leaf 0x1ea2d452835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x15a2ac5182b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15626c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11e80c)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 1 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1b63346584b)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1b22844c889) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1021e430859)) (.fork (leaf 0x1762dc59833) (leaf 0x16fed85ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c64899)) (.fork (leaf 0x1f21e43a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd214424845) (leaf 0x42004)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13222443885) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xbbd70238)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14621441803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x119882)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x19e23c2780f)) (.fork (leaf 0x17a2b45282d) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a62cc49883) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc8589310)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219c31827) (leaf 0xc958b240))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1a624c29813)) (.fork (leaf 0x17a2b44682d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1e234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1c62ac51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23c4748a9)) (.fork (leaf 0x114a27) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb155b2b4)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19a32c4584b)) (.fork (leaf 0x1da1f43682d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca38c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x130830))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1021fc3085f)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1f22043c869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19216424845) (leaf 0x5b036)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b45686d)) (.fork (leaf 0x15226444885) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xbc5712e0)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(conC h 9 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1d2344648c5)) (.fork (leaf 0x1d21a424829) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e230458831) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba35469895)) (.fork (leaf 0x1f21e43b875) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ca2d452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1d638c658ab)) (.fork (leaf 0x3105209411021441004) (leaf 0x110619268))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11b886)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d42a835) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844c891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1021fc30841) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1822f4588ad)) (.fork (leaf 0x17e2dc59897) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d62b45582b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a23445885) (leaf 0x138840))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc257d23c)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 5 2 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1aa33462885)) (.fork (leaf 0xf21a433849) (leaf 0xccd92242))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c49887) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x820e418829)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1b635c69853)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x18a29444885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x1de1fc37867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13225444885)) (.fork (leaf 0x17a2d452835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23644c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x7c078)) (.fork (leaf 0x1d22a444829) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xbf57723a)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1b633c668cb)) (.fork (leaf 0xd618c2582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c237c50861)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf21a42c849)) (.fork (leaf 0x1762d459893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x12e23c43883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xba56d2d8)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1de37c6788f)) (.fork (leaf 0x102175) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x110a1f)) (.fork (leaf 0x1c629c528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12622c42883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10117b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e22c0780b)) (.fork (leaf 0x17a2b45582d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1a625449883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc5d84306)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 2 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x19a32462845)) (.fork (leaf 0xee19c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13225442815) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1c228430821)) (.fork (leaf 0x1622bc5588f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1e238468851)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x15229451885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1f23a4648a9)) (.fork (leaf 0x14a23442883) (leaf 0x10c611420))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb355f2bc)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ba344668cb)) (.fork (leaf 0x10616d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d474879)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1021f43c875)) (.fork (leaf 0x1ea2d459895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e434839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19214424809) (leaf 0x64048)) (.fork (leaf 0x1d22a453829) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b46686d)) (.fork (leaf 0x19226448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11d80a)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xda1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c43817) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1151df)) (.fork (leaf 0x1fe2043f87b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xa213424845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1f21e43b869) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229c51887) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11e22443883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb85692d0)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021e430841) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x10614b) (leaf 0x11221404805)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1622844888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc3d802fe)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x19e32463847)) (.fork (leaf 0xf21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1111f5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e2304588ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2a452885) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14a25442805) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb5d642c6)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1e43a865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1021fc3e861) (leaf 0x105603404))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1b23244c889)) (.fork (leaf 0x16a2944a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23644c859)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc157b2f4)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 66 [74, 82, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 4 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1181f7)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c234450861)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d42c839) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3185309611021c41006) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c22043085f) (leaf 0xbb56f238)) (leaf 0x1121bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1e43b857) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1c62ac538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12621441803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x119802)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1021f43d85d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15e23c1780f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc7d8830e)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 112] (by decide)),(inc h 3 2 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16a2644a885) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1151dd)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc21741081d)) (.fork (leaf 0x1da2b44682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e234464851)) (.fork (leaf 0x1ee1e43b857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1e23a4648a9)) (.fork (leaf 0x18a22442883) (leaf 0x10be10266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb255d2b8)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1b632c4584b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235464899)) (.fork (leaf 0x1f22043c839) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x43)) (.fork (leaf 0x1161a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13222442809) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xbd5732e4)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 59 [60, 43, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 32 0 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1a232444849)) (.fork (leaf 0xf61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x10d1df)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131b1) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea35469895)) (.fork (leaf 0x1f22043c877) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x10e1a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb7d68236)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c230450899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f43c841) (leaf 0x107607262))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1ee2dc59897) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x114a27)) (.fork (leaf 0x19a24446885) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc357f2fc)) (leaf 0x1822fc5e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 100 [104, 68, 36] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x19a31442845)) (.fork (leaf 0xd219c24829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c49817) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x106151) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1e2304588af) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1b634c49853)) (.fork (leaf 0x101177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2a452885) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x12a23442805) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb4d622c2)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1a23346284d)) (.fork (leaf 0x1de1fc3782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10113f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x104e02262))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x15a29446885)) (.fork (leaf 0x17a2d44a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x7f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc7386f)) (.fork (leaf 0x19623c4688b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xc057923a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x123896))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1101f7)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c237450861)) (.fork (leaf 0x1fe2043f85f) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2cc51893) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d434859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212423845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e29c51887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18e23c43883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x11c888)) (leaf 0x3783005e8ba1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1e2344678cd)) (.fork (leaf 0x108175) (leaf 0x12689c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23c4748e5)) (.fork (leaf 0x11621441803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12223c0880f)) (.fork (leaf 0x1622b45282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a626c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc6d8630a)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 94 [93, 96, 90, 86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ca32462885)) (.fork (leaf 0xce18c23827) (leaf 0x121812))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a885) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1fa2043e86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x720dc14827)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1131d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15a29451885) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x18a25442883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11a884)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a46c879)) (.fork (leaf 0x17626c4988b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17a2d452895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23846c899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x73)) (.fork (leaf 0x1622a444829) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xbe57523a)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xde1ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x19231c24847)) (.fork (leaf 0x16e2d459833) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1f21e43b839) (leaf 0x129822))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16e2a453887) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14e23c44887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xb956b2d4)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1942a835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1101a1) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14621c42883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11e21c07807)) (.fork (leaf 0x1622b45582d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc748b1)) (.fork (leaf 0x340580a012223044010) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc4581300)) (leaf 0x1822fc50841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 2 5 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xf21a424829) (leaf 0x122814))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ae2644b887) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf21d41c835)) (.fork (leaf 0x1e2304588a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc3a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x105145) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3105209411822042804) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xb6d662ca)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1822844f899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021fc3c861) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2d44a835) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23bc6786f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11e88c)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ce39471863)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1f23643c859)) (.fork (leaf 0x16e2cc51893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23646b899)) (.fork (leaf 0x1f21e43a839) (leaf 0x12a824))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4c018)) (.fork (leaf 0x16e29c43827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15226444887) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xbbd702de)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1e2384688cd)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10ea1b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb0559232)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3746685d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3a06c0a813)) (.fork (leaf 0x15a2944682d) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12163b272))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x120810)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9763168abe84b7084412dc01104b703bc12dc24f04b7082412dc25104b7094c12dccab04b7313412dccad04b7325412dcc7704b7321412dcc6d04b7096c12ecbe504bb2fdc12ec25d04c7301c131cc1718550976077825d849e0976104825d84a6097664c825d98da0976637825d98b6097662a825d9886097612d825d97ca09765fb825d980e097660b825d984e097660f825d816e2b0212dcc5b04b7326412dcbdd04b702e45604011842200460088c9684233224108c21119150046008825b98ee321a12ccc4d18ad00a61288029805230ba128c25104b3094c60c425184a209661048c0884a3093c128c25117f100460778010849f03bc127c24f17cd03be0778259840a2f4a077c0ef04b3008412cc24d04b32ef412ccbbf04b32ed412ccbb704b32e9c12ccb9304b32e3412ccaeb171d00460088259849e09661288259805209661298259841209666398259989a096662b825998e2096662d825997ce09665fc82599812096660c8259985e09666238259985209666158259983e096660b8259980e09665fb825997ca09665ee825981762b02014c02904b3094c60d4029805209661048c0a80530944014c02917f50946127825184b62faa127c24f04a308145ea424f81de093e12c8bc281df0084077c251175100865d0802184022e8a008c0110043313462c40118022008612d802180520086129802184120086102802184a2008662480219896008661a8021986e0086077802197aa00865f5802197f600866058021983600866168021985e0086610802198320086604802197f200865f3802197a60086010824f9752093e5de824f976e093e3178abe80432e84010c021174503be12c80ef84a203be5e080ef978603be5db80ef975203be0778ba28023093c008c25300230824008c0290023096c008c20500230964008c25100230934008cc31002330cc008cc1f0023306c008cc0b00232fec008cbe900232fac008cbdd00232f54008cbc100232f0c008cbb500232eac008c01104bb2e345c9425b840a096e12e8bd6840b2f2c102c2051799093e129824f849e3072129cc0f04a7000c608424f8412093e1278c0c84132ffc104c2091801093e014824f849e2ff2014c26700530974014cbed00532fbc014cbdd00532f5c014cbcb005300a45e6424f849e094e1338bf0849f094c127c24f17b5094e12d825384a62f2212dc26304b7096c5d9426384d6098e1318b9e84d73e4c135cf911715099e127826784ba2f62127c253049f093c5e3425384b6094e1298bb084b7098c12dc25b1739098e7c882639f1e2e2212ec24f04bb09645e2424f84a6093e1278bae84a7096c129c2531735096e7c7825b9f1a2e1a12cc24f04b309445d6424f84a6093e1278b9884a73e34129cf8b170909461278251849a2e5a127cf8b049f3e245c1424d9f1209367c38b808487090c7a642499e96090e5678f488017002c70342418016381211ec00b1c0508de0058e00846b002c6ff42339bfa002e5638dfa80130024005cb49001508be004822f968e002a003c009000f2d140054005800a001e59d800684430014110cb39000d087e002821f966e001a10dc00904372c340054003800a000e581800680030004001cafd0005085e000821795f6000a108c00104232be400142098002082657b8002840b0004102caf300050806000820195de000a0ffcad103ff2b2457141fd959e07f65638ae083f32b240fccad115bd07de56381f7959e2b720f9c9a1001507b64cf800a83bf267400541dd9336002a0edc999001507664cb800a83af264c00541d592ce002a0e9c963001507364ae800a8393256c00541c792ae002a0dec955001506ee4a9800a834b254400541a3929e002a0d0c94d0015067e005819f929200220c9c00b0327251c004418b8016062e4a280088303002c0c0c943001105fe005817f927e00220bec8e9000d05ee473800682f32394003417791c2001a0b7c8df000d058646e800682b722e400341519166001a0a4c8af000d051644c800682831c4c00141318d0a002a097c683001504b6340800a824b19fc00541238cfa002a090c6790015047e33b800a823b19d400541198ce6002a08bc659000504562fe8006822317e400340f78be2001a07ac5d9000503ce2da800281e316cc00140ef8b5a000a076c4330011037e218800881bb10ac00440db884e002206cc40f0011035e205800881ab100c00440d387fe0022061c3f9001102fe1fb800881530fd400440a587e20022050c00901430fac005409d86d6001204dc3670009025e1b2800481130d8c002408786c20012042c35d0009020e1a2800481030cfc002407f867a001203ec33b000901ee199800480f30cb400240778656001203ac327000901ce192800480e30014038c323000d01be002806f8642001a036c00500db0c7c003406b800a01ae18e800680cb0014032c31b000d016e17e800080b305ec000405782f2000202ac1770001014e07a800880a303cc004404f81de0022026c0ed0011012e06e800080930364000404781ae0002021c0d500010106043800480770204002403980fe001201ac07d000900ce03d8004806301e4002402f80ea0002016c073000100ae02b80008053013c0004027809a0002012c04b0001008e0198000804300c4000400f80520002006c0250001) (q (ReplayFast.packedGroup 6 0x115621c845584e211560c489fc88a7023c1e94451869211461a78424889f2ae456b4449959a11265ac8864888b2a4c56a444190c22b3221cc23908672acc56b443187a610c60478abc885f190455f440d84961032216ca9515a910ae3e5842b831a2b0a214c77f1585039e3ff80e79006039e0738278884f11b452842918522109e1c080cc884b02ac212c0b103ed108e5698423919e108e1968a5481fb042c07ec0fd03f910864dd84219386107e28f8ad488372b1420dc2910ff910660c681be882b20d420ac83f15b5104e31f8413861a104e2e88aca881f0e041e9440d8f9a2b0a205c067018d1026562840981ca09ba081c1030813042456c44078f861ff2202c3cf080b27ec202c9fd080b25b4202c9ab03fd0bce1798acc81b303640fe440393fe100e5b989fc88032afc200c5cd0803235431f43ff95820ffe03083ff8702031a1f5c44307d710fc1f5c3eb13f10ff656b83fd94c20ff62738ad487f72b4c1fdc98307f70cb452b42f585ea2b321fcca5715a50fde1968ad2819f033c56043f58c922afa1f9ca5115a50fc64418acc83cf079c56143ef95860fbe01c83ef8062079a1f6c71b07db1c8c0b543eb90fe2b321f4c71b10050f9e56b83e794420f9e3e58ab687cb0e0428d43d782d60f5e0b983d7809a0f5e06e81fc87ab2b4c1eac98114a10f4e0638ac087a31a441e8c7310ec10b3e1678aca879f274c1e7c9cd03fd07960f28ac2879b2b141e5c71b0ff10f1e4eb83c793a207fa0f1c1e315850eee1dd8eb4878b0eec75943b987723c4a1e1c3b91e290f061dd8eb6877f0eec75c43bd87723c5a1ddceaf0777088475843b99e1e0ee61178f10869b1b7c1a6435f86be3b321dbc35f1d950ece1af8ece87630d7c76843af83120ebe38f813c875728241d5ca0b036d0e9e0c2813c874b288456b43a195aa0e860dc83a1843214821cfc7cb0ff50e6e00383fa85a72604169cacb05a7108c16943958f861ffa1c6c71f13f107ae0f58ac2870b28241c2ca1106f3146c56a437585a62b2a1b7c98306df261409b436d85fa0db6528836d839a0db64bb81fe86d72b141b4c7cb0ffd09ee13d8ad286cf148456a4365829a0d9621b816c86c705cc1b1c21303810d86478836191ee07e21afcec706bf0014764435d81b60d7606f817086b706340e1435794aa2b4a0ebc9fb03af27e40ebc1d303af075c0ff4355940e0d5647e88a886a32ad456b434d8db207fa1a5c0930697181c1a5c0c7002b018455e40139582004e0098015802a031a1a0c007068326d41a0434595ae0d16558834582f62ada19dc23106770cec1a2c977068b2b5c1a2cac3068b28841a2ca0914ad0d0640a8958867708e419dc23106750cf60738ac086772b5c19dca0906772b0c19dca210677295419dca5706770cf419dc185067707ec19dcad706772b0c19dca2106772adc19dcac30677288419dc3410677273419d4343921607e21a0cb7506832b2c1a0c423068307241a0cac3068328841a0c9cd068307fc1a0c13b067f2b0c19fc72b067f1ae43bf433d95860cf6510833d94120cf652a833d94ba0cf619c8abe86770c1419dc97503fd0ce6561833991920ce645f833783f20cde39683378c2a1df219ac231066b092c14743338db60cce37081fe865f169c55e432d94462b5a195c69f06571a340ff432995aa0ca65048a96864f2a5c56a432586fe0f72191c1710643051c190c14d03f90c7e05d831f841605ca18ecac1063b23ec18ec8f9063b032c18dc06715990c6655f83198c2a0c663018644862f08bc0fe431593a60c564b689fe861b2afc186c03d061b0114186cabd060f181c31f430595860c1635483058e561dfa181cac506070a443fc430181ca0c0607482ff8ff22b1217eca5515a50b6616c8aca85f73e147ca400180023a2217cc0011d0d0bbe0008e8485db000474142eb80023a0212cc2591a810ba612c8d3e85cf096469e42e584b234ea16fc2591a710b7612c8d3680230044667425b84b632ea16dc25b19710b5e12d8cb685ab096c65a42cd84b632ca108c21119290b161088c928587084464842c18422323a15bc211191900a60148c8484a30944635424f849e310215ac24f187d099e1338c248557099c611425384a63052151c253182508261048c048543082460140ef81de2fd212ec25d17c50a7e12e8be0840b08145e8429d840a2f3a010c021174d0a6e0108ba4849b09345ca4299849a2e4a14bcf8716fd0a5656784f0852319a455f428f8ffe2b1200fc01f157907a60f48ac2851b2b3c146cad3051b282c238428781260a1e04782878c7e0a1e2e28abc85072b4c13dca0914a109b6569826d9442294a03dc3d900f701ec1ee426b90fe09ae4df89f884c706140b540019cfa00060008e7e84b334cc12cc2171a6900a6128802998de00a6014825884a3093c128c25104c500a612880298052311a127c267049f093c6134251849e09461288c2a84cf307c133cc2101272b04049c09304cf2af4133c60b157d098e6218263989a3152127c24f04c7094c60b424f849e098e1048c06849f03bc127c24f17ed03be12e80ef81de2f9212ecbdd04bb2f7c034c0691581004612d8011802232f212dccaf04b7086c65840118022096e014825b84a2096e655825b9936096e626825b84b6097662b825d988a0976623825d986e0976614825d9842) (ReplayFast.packedGroup 6 0x13ae28484eb86b213ae07284eb87b213ae27584ef8616134a276c8cf157d13ae07284eb84f213ae20484eb881a13ae1ec84eb87be13ae18984eb811213ae56b84eb871a13ae0db84eb837e13ae04684eb812a13ae0fb84eb873213ae55a84eb874a13ae56184eb839613a609d84e795e20e9a1c6c9830719138656984e1830a13860fd84e19582138607284e1867609e226fc3990865137651083f888632b04218c069086317a421844db8b862af226cca2115ad135e3958ac283ab075426bc12503fd08e611882398472135e56b84d7958613565108ab489a726e456644d18d2e134634984d1957a1346030816c899f02340fb44cd8d32133634483ce899706540df44c98b462af211fc23f09931f645614299941a0f3a12ecac104bb02ac12ec08d019109362e1824d8b8e093212dc1fb04b7260c12dc489049b06140994211816a07da102cc4d18a50046008802984b600a60148205849e0816133820584a60816104820581de081612e8205840a08460108211977608465db82118422093655e824d807e2ed2108c0290423093c108c2670423094c108c209042303bc108c25d04230814108c02104232eec108cbb704232afc108c5c7176900a6014821184a208466268c52805300a4108cca904230b14108cc77190500860108211849a084614b821196fa08465bd8211853208465c6821195ce2e3a014c211005331dc01444c79a86131e0c48d44898b1314263cac5098f3754263c2391ba513166ea84c5881a374a261cea30987087c75244c19582130676a84c187063b4a25fcf05097f001c78344bd9e3612f62448f1889773c8c25dc0091e4912e67b584b987fa3da207fcad301ff3d3c07fcf5101ff03fc25cca0b15a907660ec8ad2896b0e0425ac3830889043e0ca81b8818f18040fc401d95820076065801d818e007657f801d87b200761ee801d80f6007603a801d812e07da00dc01d00372bb400d410594422b5a038c10f00e3041456c406f9c1201be4058e0a80d701c4035c06f00d701ac23144579586115e040845780fe0782196c77d158509c61388ac483e700140fc41df9efa3dfa074c0e9158107667ab81d9865a3d6207fcf4f01ff11b47a840e995a603a60ef80e983b203a618780e993fa03a650080e981d203fe0f980ff81fe115e51e845788ae12d63f68486894f01040fb40ff81d203fe0ef80ff83b203fe18780ff940203fe0f980ff80ca03fe19380ff93fa03fe07f84a78312129e0a784a796c2129e24484a78012129e25384b582e212d621d84b5896a12e60f884b995860f9a25bc15b04ef190c55f40ff83be03fe0f980ff8e3a03fe38d80ff958a03fe56980ff892a03fe0fd827681f703fc07dc0fb15b112d609d84b581fa12d656183e689670abc56c44b188d20fc607e813a820304041f8c11303f90c3e18783f0895f0d641f944a7894e2b120c8c1b7032307040c8c46b032306440fb44ad95aa12b656084ad8a4212b604484ad83ee12ae04684ab819a12ae02081b889532b0c254ca3f095318d43be44a783f6129e0c28408894b260c4ff449189222b5a251c06102e5128661a84a18c4a30da24fc00303f11276668849d8d66334a247c48913fd11be57680ca86e70dcc237c37b03ed03ae1cc846e80cb0194075c1df01d707cc075c0eb091f125456940eb83e603ae0ef80eb80ca03ae075848f8fea123e247849d962609c2247cad3091f1254247449b8b3e2af224bc093092f023c24bcabf092f2af424bc61d092f16f432144958462125611c849595ae125656184919442121a247c18504ed123654c8ad488a728f42434065958a01963f880658fd20196032845289170b44245cae905b112264c28ad288ab081412e44539582114e0ec845383e6114e0ef84538706114e1c0845395aa114e54c845395a6114e4ff8453947a121a21ccac1087301842294065958a019622a8065887201963f88065958201960748064890f2adc56b435590260d5223fc5c30b3d11f60c6847d83e20702201c1f1037d01960ec806583be01960328403880611f6565847d88ce11f623e847e890b2b64241c037027112067048481902e382a153ce1b054f3874153c2a709030acc56c447f88c611fe1c883dc88fb119c23e406583b201960ef806488bf060c56c435387b20d4e1a7835388062b2a032c06506a72b041a9c46106a701a41a9c06706a701841a9cacd06a70d4c22fc45f13f90d4e55e8353843e0d4e1ee835387b20d4e1a9847f869e11fe56b847f957e11fe565847f922e11fe48d847f8b8a11fe404847f83f211fe300847f8c8611fe08885a688fb0e6423ec34907c111ee0c6847b83e20702231cac108c710942314479958211e61a7847988a2118e0fb8463811a033221cc1df087307cc21cc46308732b1421cc0eb087310e423cc27308f32c4c1384471870211c61c1847195aa11c65b38a98844f2b04113c381044f0d3c113c451044f0334113c22708e308b4238c4e508e300e40fb446f86920f6a233c45f13f9118e3f4846288931124220446588a20f62231c1df08c707cc2194461958211861e984618196118604a842488bf0c4c22fc4031595117630a845d8c4607e222dca211575115e562845793fa115e0c4845783f609ba22ac1f308ab076422ac93b08ab2c2c22ac93308ab077c22ac45508af199c55f4455958a))) (q (q (ReplayFast.packedGroup 6 0x15467188e4a8a6b38cc726400b80163862293c5351c310b9e29382e68a5f149c29745238a4614ba2a7cd671afd15366b38d8084b3345c12c44bf9a3212fa008c01119fd0b160088cfc84a3094416242fb85f63142077c0ef18a1151e7bd8f7e84932e341244243971a090a1dcc3b91e650ede1db8f3087670ecc2a3454b87663bb22a4c3b31dcd0d7e1af8ee48a8f0d7c77442e985d23b8a077c0ef18750816077820485f703bc17d451b9ece146a2a2cf650a3512e67b184b883b33d1c0ec40ff9e8a03fa1ddcefb07750ec674c83b0800339ec00045439cf2000217cce7705f1150673a82f885df39cc177453f9ce20bba176ce6f05d914f673682ec85d739ac175453b8a76395229cc5391c7914ee29c8e388a6f14dc71145398a6e387a104c2091c2114de1048e0c801737e400545359bee002a120cdf5048114ce6f98240847b37c411e45319bde08f211bcdeb046d08d629882348467379c11a4209841208ca298c2091bd10b9e6e082e68a5f36fc17342e59b7a0b92296cdbb05c90b7e6dc82de8a5736dc16f42dd9b6a0b72294cdb305b90b3629482cc856f36bc166420984120ada294c2091b61149e6cd853c8a47366429e451f9b2e14fa28ecd950a7d14466c985408a1f36442a044eb9b1e1572263cd8d0ab91316262855e855736242af420984120aaa262cd8b041308246b644c39ae208261048d56898308246ad42599a5e096225fcd3104b10a8e69682a2897b34ac15142a19a520a8225dcd2705410a7e692829e88ab348c14f429d88aa0a7214dcd1f05390826104829a88ab3484104c2091a090f166848209841233aa1e1ccef0413082466a43c199b208261048cc0877f082466242db994a0b6a16bcca305ad0b561df82d484cf327c16a42098412099a1dfc20919410b1664182c48587320416143bd98fe0b0a160c3bd0581094e63d82c08413082412943bd98fa08261048c5e849f08246314205849e081215ac2b5040908266278209841230e217dc209187900860108454852f3e0c17d424996f60a5a121cb7d052d0766121850e81ff03fc0ec42438486144207fc24901fd0eee1dd852287730ee42a343b7876e12ea1ddc3bb0a4d0ee61dc8548876f0edc25e43bb877e0ef21dcc3bb07850ede1db83b8877f3c0c29443bb9e02152a1dbceff097d0ec61d8852a87670ecc296435f86be1302174c2e90a990ec61df83b087670f041d9435f87760d7a174c2e9076d0efe1df8ec487830f0476143bb87763b02174c2e91d7d0efe26383be878313141e043bb89860eea174c2e90789131e750852e898b3a7c29844c39d3a130a174ce9b0a9d08ce6f2823285cf14dc28e42e58a7214ca16fc53b0a690b762ab8552859b156426242b78aa20ade6d685548557361c2ad425984b2147a151c2e90a850a861738544853f0b942b0429d85be158a14dc4c70537347416e4267993a0b32129cc79056d03be07782668413082415540ef81de094a104c29b054503be077820885370a8414dcbf305370a7c14dcbb905390a5e14d8297852e2e421acc35909d713ac56544b7941612de2368ad484eb3e0413acf8305f5039e0738274844f0d241134479869211e20a4c149096d0ffe33483fe881f19a4207429185222b02209c413157d0db61b68ad28a1326ec28443e587ca2b52213c489084d0d5610f83548837039420d447188e212d200dc01b157903e610d80f883c3078456145ab8ffa2b1210bc2170e2916a63fd8ac485a30b4456545a795622b5a00cc019157916963bc8ac28b47294c56945a18f022b0a2cfc77f158516763bd8ac28b372a3c56a428d851a2b522cbc85f15990d1e00489a4844308841a3459590c62b322c8c8651599163e00389588b1b168455e427584ea2b122c4ca5115a509be1378ac484e709cc56245878b522af2065c0cb1581161631f8abe819b033456042f785ee2b32198c21f066103260648ac08b07191455f4017802e2af22c0c829159515fe2e38abe8aef2b4c2bbca0d0ae325dc1fc456b93aa2b6a2b4c85d1599159e10f88a88acb27642b2c9db15b510461178410804300845dd44c7898e351a2b1c4c71a9115862638d4a8abf36746d0455d9b3a368a2adcd9d1b3d15666e18dc88aaf370c6e545559b86371a262c4c51bb1154e2628dda8aa313146eb44c389863aa22a7c4c31d4d13062608ed88a9b130476b44bf897e3c222a5c4bf1e1512f625e8f1c8a9312f478f44bb89763c9a2a3c4bb1e5103fe07f8f5283b307647ad44b989723db22a2c4c71a99150e2638d4e8a8336746d2453f9b3a369a29ecd9d1b5114ee6e18dcc8a73370c6e745379b86374229ac4c51bb914ce2628dde8a63130c755452f89863ab2296c4c11db514ae2608edc8a5312fc7864527897a3c82291c4bb1e55147e2638d508a3b13146f0451b89723dba014c0291995144607f8f548a1f07647ae40118022339a286cad30a1b233c52a450b937a142e4dc850b863605b2284c9bd0a1326e4284c31b02d514162ba85058ade2b6a27ec06709fb10fc0b544fb884a08a227cc46d14a10dde560837786ee13e605880cc89ef06dc27bc46d14a113c64dd84f18e3627e2277c69709df1a4c277cabd09df01840b544ed8d4613b634881fe89d7236455f44e1830a138656984e189da138656984e183f6138627084eb958213ae28184eb96a2) (ReplayFast.packedGroup 6 0x156e721855b9cbe156e72d855b8a8214ee29f853b9d2a14ee749853b8aae14ee2a4853b9dee0eea078c0f115a514e6236837887e313b455e40f58f962b5a078c55b01e300cc078c66701e32b04078c38101e319a4078c31b01e32b2c078c55f01e303e4078c0f101eb122407ac48f01eb105c07ac3f301eb07f407ac1bd01eb086c07ac3cf15ad03c62ad80f1806603c62af80f181f203c607880f5851e03d607a832b95860cae0fa83f081eb00cc07ac0f101eb156c07ac55f01eb03e407ac0f5065706c409d40f9801203e6195835c81eb03f407ac10101eb0aec07ac0f501f3167c07cca2115ad03d63a380f58ece0bf2078c03301e3157c078c66701e319a4078cac101e30e04078c31b01e32b2c078c55b01e3024c078c66301e3197c078c7ef01e314e4078c53b01e3138c078cac301e303f4078c13901e300fc078c0f901e300f4078cabd01e31a44078c6a301e31a74078c4ed01e313f4078c55d01e301a4078c32f01e303c407a455f92da157e4ff855f83a6168a07acacd01eb0ff407ac41501eb165407ac87701eb2b6c07ac0f50abf0d1c2afc3cf15ad1576560855d8702157600e855d88ce15761e78ad686372b0418dc981063727e418dc30f063721f418dc31b0039156e019855b830a156e147855b8a76156e561855b89c6156e07e855b8cce156e560855b8702156e334855b8aba156e565855b8ab6157e0b1855f8196157e00e855f813a157e187855f88ce157e598855f93f2157e1ef855f8346157e56b855f879e157e348855f866a157e10c855f957a157e22b80908ab70e142adc2fd0ab7156c2afc0690abf00742afc4670abf2aac56b455b87e6156e17e855b839a156e1fb855b9586156e0f8855b86de156e01e855b957a156e276855b8ab6157e1ec855f87ba157e03d855f80ea157e044855f83ee157e01c855f806207922aec9810abb0f542aec9f90abb0e142aec30f0abb058c00e455b861e156e233855b8616156e0ee85948ab3055c2acc21d019501e603c81f68a770dac56b45398f9e2b5a279c17109e705d4279c69d002905be0498276806700cc56941458ad205162ca8145828a05be0b781f889d700f455e44df90fa160207cc09301f300fc13b4033806603e637b80f9831203e61ae80f98fda03e607c84df8c6a137e46a84df9596137e15d84df8202137e0d884af831212be1d784af95e204ea15dcac30577169415dca2115ad03e601980f9958603e61fe804595ae01161f3804593de09b201fc03f008b15fc55e40338dee00ce0c4803386ba00ce07e8033958200ce3338033870200ce3348033806601161ec804583e213ca01acabd006b0db401ac415006b16f415d403387fa00ce37b8033831200ce1ae80338cce00ce5608033870200ce26f803381fa00ce38b803389fa00ce56680338fda00ce33180338cd200ce32f803386b200ce2758033966200ce1ee8033811200ce03a803386b200ce56080338dee00ce0c4803389fa00ce566803386ba00ce0498033870200ce048803383ee00ce55e8033800600ce01c8033806a00ce01980458d220116351804581960116034804581f20116244804592da01164fb80458272011627680458b2a011602284af882a0aee197814981e209da07ccb3101f30f7407cc35901f30ff407cc4af01f3168c07cca0f01f30e1407cc3f701f3057407cc0f9029307f40a4c417029304e40a4c04502930aec0a4c1490a73104429cc1f90a730f1c29ccad70a73245c21944eb959613ae43e84eb930213aa048c08b012302440fb44f38e4613ce09e84f3827613ce24484f3858e13ce2798aca89bf1fb426fc66909bf199c26fc07b09bf14e426fc9ef09bf260426fcacb09bf2cc426fc3df09bd14e639185398e3614e633385398cd214e603d8539861e14e607e8539958214e6500853989e614e6565853995ae14e64e6853993a614e62768539957a14e65768539807a14e60b98539827214e615e8539882e14e600d853980a607f2279c72309e70c3c279c8d509e713ac279c2c909e70b2c09c44eb8e4613ae38d84eb8cd213ae56084eb8b0213ae2e284eb957a13ae57684eb819613ae10e817285d70bac74742cd859a3962262ce3b1cb1130e71d8e528983383c71042098412389a15bce0f1c4d08ce15b8232893335bc27542ab9ade0aaa14dc29b1ab111666768d0685ab0b5468643c599da34321e1ccc319ad099e6618cdc81df03bc133425384a6099a1e0c4f3059b131411ac4c30413082411ac235059b0b3414ec4c1053b126414ec459053b0a741dfc3c505ab0f0c160c3c105830efc160c2d501df093c1604021804203ba29bc0210ab10816010820489eb00842ad44f3804214ea262c0210a71130e0108536841300841044235804208d2166c0210599130601084c48933008426144598042130214ec02105390f1601083c4878700841e143c180420f021dfc021077d0b5601082d485830084160424f8042093a17dc02105f5113622c844c88eb126423a425789ea13ca128c4f504ad081610282508ab7081463242b5856a094217dc20505f5156615a855881df03bc63042fb85f6319a2acc0ef18cd093e077824e8a37146c7bb45458a8a3dda0eccf4103b1152e79f81d887770eec79a43b18762152a2abc3b11dd5000673280008a8739942a145559cc6150a2a9ce331c95)) (q (ReplayFast.packedGroup 6 0x88e00382238cce088e56082238702088e334822395ae088e18b82238d3a088e3468223880a088e55e8223861e088e195822387b2088e00e82238446089e10e8227841e089e113846580c61196565841590fa2b3218bcad7062f1c8c18bcad3062f00cc18bc007062f199c18bcac1062f0e0418bc669062f10ec18bc185062f156418bc0f1062f0c5c20ac36b082b05b420acacd082b2b0c20ac061082b0cd420acabd082b1a4420ac0fb082b0f3c20ac227082b08bc1b6c46707b10cae560832b87020cae334832b88de0a4218bc7c3051d00d61e789fc806700cc01ac035062f1a7418bc3ff157903a656580e9930203a643e8a02806b2b4c01ac033006b199c01acac1006b0e0401ac669006b033401ac3d3006b009401ac069006b198c01ac65f006b0ff401ac3ff006b0d2c01ac067006b017c01acabd006b2b3401ac691006b1a8c01ac36d006b0d7401ac465006b1fb401ac717006b137c01ac30f006b03ec01ac309006b2cc401ac3df006b012401ac071006b2b5c01ac3cf006b121c01ac433006b287401aca1f006b245c01ac317006b07fc01aca01006b0cac01ac0e9006b122401aca3d006b0d1c01ac139006b105401ac03509d300fc274c81309d3158413b40fb959603ee46a80fa89bf199c26fc66909bf00cc26fc3ff09bf2af426fcac109bf0e0426fc0cd09bf0f4c26fc06709bf2b3426fcad309bf0f6426fc35909bf114407dcacb01f7202407dc98101f7171426f407181f601c603881fc88cb1a8c232c69108cb2b04232c38108cb0f4c232c06708cb2b34232cad308cb0334232c46509d30c3c274cad709d30f3c274c22f13f91196560846580ce1196566846595a611961c0846587b2119656b8465879e11961178465863611962288aca86db0ffc1b6cabd06db1a8c1b6c69106db2b4c1b6c66906db199c1b6cac106db0e041b6c3d306db06241b6c16306db0e141b6c36d08cb0d64232c3d908cb0c3c232c3f108cb25b4232c31708cb119c232c3cf15ad0fc60eb83f886db2b041b6c38106db0f4c1b6c06706db2b341b6c0cd06db0f541b6c36d07e32b2c1f8c9a907e32b5c1f8c3cf07e3119c23241e18082078601d81e0874f245c0fc422f96ee08be18b822f92da27ea0e3c1f1038503e656080f9870203e61a480f995ae03e620280f9861e0f62019c66700672b04019c381006719a4019c3fd00672b4c019c22f00672b5c019c03301f30d6407cc0f9038f1fb40e3c3d9038f0c3c0e3c1c70657121c195ca431401071e4e9855c81f30d6407ccad701f32b0407cc38101f30c5407cc3d901f315742334033806603e611780f98cce03e656080f9870203e633480f981f2071e56581c7838e0cae37b832b83120cae27e832b959a0cae404832b957a0cae576832b81960cae10e8172838f2b4c0e3cac1038f0e0418d40f995a603e601980f9845e03e60e380f98cce03e633480f987fa03e607c832b8dee0cae0c4832b808a0cae1ae832b95860cae07e832b836212ba07ccad701f32b4c07ccac101f30e0407cc3fd01f3158c07cc28f01f3061407cc0f906571d1c195c3850657036c195c32b074f2b0c1d3c0fd074f07d4274432b95ae0cae1f3832b94420cae1e7832b84360cae08c832b8d220cae0fe832b8b3e0cae55e832b82160cae0fa832b807a0e9a07ccad301f30bf407cc3f301f30fc407cca2101f3122407cc0f90655158e56985639582158e1c0856389c6158e07a85638f86158e561856381fa158e2728563866a158e01c8563870a158e2b185ad8afe16b618785ad88ce16b64fc85ad879e16b624485ad8d2216b627581388aff2b042bfc3810aff0f642bfc01d0aff0574113456389ca158e56085638702158e0ac856382c6158e11385638196158e00e856387be158e10c856388ce158e22b8563879e158e04880758d222af201ccad300730bf401cc3f10073157401cc3f70073119c01cc03900eb0f6403ac07b00eb01d40fb45618c2607e22afc0370ab70e742adc3a315b115567288555907a393a131ce2f04c738ac131c5550ab508be569822f8cce08be560822f870208be334822f888608be56b822f870a08be117826386b2098e46a826387b2098e56582638616098e56682639372098e0da8378845f2b4c117c443045f1c04117cac1045f0fcc117c3f1045f27cc117c317045f098c117408b81162af21f8c96d07e3287452c403380660fc622183f18cce0fc656083f187020fc633483f195a60fc61f8855f86b2157e46a855f9596157e1ec855f8616157e566855f9372157e0da8378807300e42afc03103c10fc656983f180660fc622183f18e020fc656083f187020fc633483f1870a0fc617e83f187e60fc60e683f193e60fc618b83f182d60fc60c283f1845e2b5a18bc061062f019c18bcacd062f2af418bc9a909d908be221822f8e0208be560822f86d608be147822f958608be271822f8f8608be19a822f81e208be566822f935208be18b822f8ab208be0b5822f864608be030822f845e0fc218bc16d062f018418bc0bb062f2af418bc22d062f13b418bc19b062d03c656080f180ce03c627e80f18ab205b2019cad3006719a4019c66700672b04019c381006703c4019c359006700cc2afc3d90abf0c3c2afc4670abf27e42afc96d0abf2b5c2aecac10abb27342aec4ed0abb023c55e455b9c8e) (ReplayFast.packedGroup 6 0x276187809d88ce02764fc809d806a02761c6809d93b20276244809d8436027604e82238b0e088e3198223807e088e10b82238272088e08082ba840300bc100c03304031eb4100c43f04032b34100c1510403199c100c66904032b04100c3810403110c100c7f104030c6c100cacb040303e4100cad7040310ec100c34b04031fa4100c0db0403198c100c65f0403032c100c01d04030124100c21d040303a4100c0af04031144100c22304030c3c100c30904030c44100c21b0403276c100c9d9040327e4100c1fd04030274100c1730027060c009c20100272b64009c013055f00f4157c2af05a508060c1820195b208061008465806e1196157846595b6119616984658bc6119640b858c87472b0c1d1c10303c90e76147839d81ea2b0a0e6cad7039b26a40e6c9b5039b07fc0e6c3cf039b27ec0e6c1cd090d0a461f98291839a0d5a0a4c1490b0d08360ff820d879e0e72019c033041b1c6c106c033041b1fc4106c667041b2b04106c381041b2b4c106c385041b1394106c02f041b19a4106c3fd041b0d2c106c439041b0624106c761041b2af4106c199041b0fbc106cacb041b0194106c0f9041b11e4106c05f041b0174106c067041b05c4106c3d9041b2b34106c21d041b0834148c30905230544148c29107470db41d1c095025b0e9c23140338cce00ce5608033870200ce5698033870a00ce56b803389ca00ce01780338cd200ce019812d87de04b6565812d825a0e8e55e83a380c20e8a096c7ad025b181c096c12d0ec10fbe56983ef91aa0f52096c7ad025b11e4096c3d9025b0c3c096c30b025b2b34096c9bf025b0544096c5e9025b1c24096c12d00690e8e047840e80670e8c019c03315790e8e33483a38cce0e8e56083a387020e8e1a583a395a60e8e1c283a389ca0e8e01783a387fa0e8e03283a380be0e8e02e83a380ce0e8e56683a381f60e8e0a883a381f20e8e1d183ef8ec20fbe23c83ef83320fbe1b683ef87b20fbe56183ef86120fbe19a83ef83e20fbe1d383ef88c60fbe23583ef812a070a1d3cac3074f0e5c1d3c10308ad0e8e33383a38cd20e8e56083a387020e8e56983a380ca0e8e03383a3959a0e8e07d83a381f20e8e56b83a389ca0e8e1fe83a38f5e0e8e3f483a386f20e8e03583a383660e8e23583a3835a0e8e0da83a383ee0e8e06683a387320e8e04083a380fe0e8e10783a386a20e8e51081e6873b2874243436d95ae0db61f3836d8e560f3a1a9c91b074d0d1e04181ea862f107418bc41703f908be79c822f93ba3cda10bc1fd042f03f410bc41702710546506812f92ee0d0204ec125013b15d404ec12f013b15bc04ec505013b159410b40658196019610e816c80732ddc4fd403380722b02017c22f005f00cc017c7a3005f2b5c017c4e5005f138c017cb5f005f1fa4017c7f1005f199c017cac1005f0e04017c669005f0ff4017cad3005f0194017c443005f10ec017c31b005f2b2c017c0f9005f0274017cabd005f0cac017c061005f0ffc017c21d005f0864017c0af005f083c017c0a7005f0074017c091005f05cc017c02f02a30c240a8c39902a301c40a8c35102a3288422b409d958202761c0809d8886027618d809d9596027607c809d887e0276566809d95ae02761fe809d8d220276351809d81d202761e7809d819602761f3809d88660276233809d891e027602f809d80ba02760b1809d958602761ce809d874602762bf809d8206027609c809d848a157a032cad300cb00cc032cb5f00cb2b04032c09d00cb19a4032c66700cb2b04032c38100cb00cc032cb5f00cb03c4032cacd00cb2b5c032c4e500cb1d44032c7e900cb1fc4032c74f00cb0ff4032c69100cb1a8c032c0fb00cb0f3c032c0f900cb10cc032c48700cb0e64032c91700cb0544032ca1d00cb13b4032c9a900cb019418bc467062f0d1c18bc3d9062f0d4c18bc359062f07dc18bc003062f07e418bc813062f159c18bc84b006908be019822f95ae08be3f8822f8cce08be560822f870208be334822f8d2e08be344822f8d3208be55e822f865608be030822f843a08be268822f888608be00e822f861e00d2019c033045f1a5c117cabd045f2b04117c669045f0e0421c422791e607e204ecabd00730cac01cc061007308740b64033806600e600380398cce00e656080398cd200e656980398072027634e809d8d1a027638d809d957a0276195809d813a089e0318227959a089e4df80e9870203a656b80e9879e03a6074822388a20db204ec71b013900e633380398cd200e65608039870200e65698039844600e627e8039959a00e60198039887600e60b5803980c200e655e803981f600e607c8039811200e620e80398d2200e602f803989e600e60138039870a00e6003803987fa00e610e8039841a00e60a1803995ae00e61488039879e00e61f38039958600e601c82278fda089e2198227873a089e1d182278ab6089e081848281f30f7c07ccb3107b900e65618039958200e60308039957a00e63488039879e00e65698039845e00e6233803987b200e603d803986b200e61a7803986ae00e601c80f983ee03e61fb80f9961e0fba04ec32b013b027407ccad301f3199c07ccac101f30e0407cc66901f3103c07cc01d01f3024407cc30f01f303e4113cacb044f2604113c8d5044f075c2d142238e46088e56982238066)))) (q (q (q (ReplayFast.packedGroup 6 0xe8410cc3ff04330864268c30f09a32b34268c43f09a3123c268c37909a32b2c268c98109e1132618784c9861613264fc84c993022b2a255c98104d90e8e09185a480672b4c019c66700672b04019c381006719a4019c3fd006710e4019c033074713fc1d1c46d074711ac1d1c3ef07472b2c1d1c0f9074702241d1c48f07472b341d1c4a907470c241d1c311074712ac1d1c08d074706a41d1c1af074707dc1d1cad7074702041d1c397074701fc1d1c065074701741d1c46f07470fe41d1ca21074512ae33384ab95a612ae01984ab88da12ae1f784ab959612ae33484ab802612ae56084ab870212ae21c84ab895212ae18884ab861212ae24784ab959a12ae07c84ab87fa12ae06684ab87a612ae01284ab809212ae56b84ab88de12ae1fc84ab944212ae23e8ac288df2b5c237cad308df0fbc237cacb08df2af4237c66308df197c237c97708df117c237cac308df2884237c3e708df0bf4237c9db08df2764237c46f079d12a656084a9870212a61f784a9959612a607c84a9811212a623c83d8891f2b04247c067091f0c2c00e448380ba05b2237c63d08df18e4232c5050739117e4c1845f8912117e0f8845f8206117e1b7845f8276117e01b845e88a70334229c43908a72af4229cad308a70f64229c3ff08a70d64229c04108a70bf4229c1c108a72884229c1f1158500ce5698033958200ce1d380338066114e10c8453959a114e27e84538e46114e0c2828e8433199c10cc66904332b0410cc3810433004c10cc43904332af410cc20104330ff410cc0fb043303e410cc08904332b5c10cc21908a70254229c1f708a70e64229c35108a72884229c2bb158500ce56980338cd200ce5608033870200ce21c8033957a00ce1d3803388a600ce565803381f600ce46a8033930200ce5668033887e00ca229c66708a719a4229c01308a72b04229c38108a70804229cad708a70ff4229c0f908a70224229c21908a70254229c1f708a70e64229c35108a72884229c2bb158508660668219843206e21ffcac107ff0f641ffc3dd07ff01ec1ffc01d07ff02241ffc1f707ff019c1ffc34f07ff03ec56643ad80e204e21d3c013074f2b5c1d0c0f5074310ac1d0c4031585078e07e81e2873b2af41cec4c9073b2d642c3436d95ae0db60e6803486572884196431b89562b02111c22315990b4e1ee82d380f612b215dc1f108310abe1d080cc813b02740dc403389f200ca111cacb04471714111c8090b01085e0668217843206e2100cac104030234100c0cd040301040dc418f8126063e047849a818f063c0df409d836e02760fd809d96320e72048c609018d00ce1f9802f95120de2009cac100270e04009c6690027004c017c4391579004e009802f806600be38f802f8cce00be334802f958200be1c0802f805e02465698091887602461a58091887e024656680918122027606d809d87fa027607d809d82a2027607c809d813a0806184820186220806100821780ba085e10b8223819a088e024822380e2088e257822384460abe1b682af83e22b0a111c7ed04472b4c111c761044707c4111cac3044712a402242178112085e38f82178362085e0468217812a085e257821783ee085e1cb80708403004c100c66904032b04100c3810403032c100c71b04030624100c21d02e503a64f78452813b2b0404ec381013b03e404ec089013b0f6404ec07b013b0d3c04ec1f7013b0274074c0ab019902761c0809d80f6027607c809d811202761ec809d869e027604681f680272b04009c381002719a4009c013013b10e455e4013805e004e0198013887e004e566801395a6004e0a880138cce004e33480139582004e1c080138886004e18d80139596004e21d80138696004e06d8013802602760b4809d82ce02762f4809d803a027621c809c80272b4c009c0e90025027604e8ad681d300cc074cac101d300bc074c06101d3058c074c06901d310fc074cacd01d30544074c66701d319a4074c38101d3110c074c31b01d32b2c074c0f901d30224074c43b01d30d2c074c0db01d32b5c074c0e9013b198c04ec65f013b0c3c04ec467013b0274100c38d040300d4100c9db04032764100c0f50403086c100c50504032b0c100c587040300fc10b40e9958203a61c080e9888603a618d80e9959603a623c83d8802700bc009c03300272b4c009c667002719a4009cac100270e04009c34b0027198c009c65f0027110c009cac100270e04009c01d00270c3c009c9f900270c6c009cacb0027119c009c31100270c24009c0f900270eb4009c0cb00270124009c43f00272b34009c151002710ec009c0db00270874009c0af002703a4009cad70027086c009c9db00272764009c1fd00271414009c01302e50246569809195ae024627280918066024622180918fd202463f880918cce0246560809187020246334809187fa024618d80919596024607c80918402024655e809186560246030809187fe024604882238432088e0578223841e088e00e82238732088e1c982238622088e1a8822394420e9a100c667040319a4100cac104030e04100c02f040300cc100c44304031fc4100c31b04032b2c100cad7040310fc100cacd04031394100c43b04030d2c100c7e90403036c100c15104030804111c0690447058c111c06104470274111c47907b10276331809d8cbe) (ReplayFast.packedGroup 6 0x20dc56d42599e7209661e38f368433122410cc9810433078410cc30d159508063e88ad6821b334c086c10d19a1078609981e1961e04e20ebc14703af066c11641cd854a12ca03ccacb00f30b4403cc2cf00f30aa403c41a58296120a096c90f0685028e2c180998146026604c81f6805f11b40174121861e27e2073c45701cf07840fb40b3819202ce0ab822c813b024c04ec08f013b136c2c2406b98ba01ae0598c5a80cb3944032c8431c9d00ce70e80338562386a009c0130067199c019cac100670e04019c669006700cc032c06500d71c6c035c06b013b11b404ecad7013b2b4c04ecac1013b10e404ec701013b2af404ec68f013b1a8404ec3cf013b119c04ec3ff013b0234229406b802601ae019806b80ca01ae38d806b80d60276569809d958202761fe809d813a039e04780e7957a039e34780e78d42039e56b80e7879e039e1f380e785762b0a032c06b00cb00cc032cad300cb004c032c66700cb2b04032c38100cb19a4032c3fd00cb10e4032cabd00cb0804032c30f00cb039c032c4ff00cb11b4032c46900cb11ac032c3ef00cb2b2c032c0f900cb123c032c31100cb0c24032cacd00cb2b5c032c06502430174090c121025b04b40d2c71f034b1c8c0d2c35d034b068c0d2c1a51585068e56b81a395a6068e51081a387ce068e4f783f8825b11a4096c3fd025b0864096c28f025b068c096c185025b07ec096c35d025b12c4096c0fd09cd04860448121958204861c0812181ea0486215812195860486125812c81cf199c073c66901cf004c073cad301cf2b04073c38101cf10e4073cabd01cf01ac073c3fd01cf0e9c073c0e702431c8c090c4fd02432b34090c0fb0243048407c41a581fa06960f884ae82430224090cad702430c6c090cac10243085c090c2bb02430254090cac3024307dc090ca2102430e641a840e7851e039e0c280e783f6039e0df80e7840e039a078c1b701e32c640dc406b806601ae569806b802601ae333806b958201ae1c0806b8cd201ae1fe806b8fe201ae3f4806b81e201ae3d8806b8df601ae271806b89ca01ae56b806b824201ae236806b88d201ae235806b87de01ae231806b959601ae03d806b81f201ae185806b861e01ae03f806b873201ae040806b959a01ae0d1806b86a201ae1d2806a82432b04090c2bb02430abc090cac30243023c090c09502432884090cabd02430b4c090c36d02431a84090c30f00690476347811d8d420f3a078cac101e30e04078c66901e30474078cacd01e310fc078411d8026047665f811d80520476334811d8cce0476560811d8702047621c811d957a047668d811d8fea04766f1811d8fd204763f8811d80660476569811d852e04767af811d9ad6047664c811d9dde047663b811d8cc6047632f811d81f60476240811d81f20476247811d9cce0476197811d99d20476162811d84020476187811d96620476746811d9d7604767a1811d8742047627f811d88da0476281811d88d60476796811d87de04767b9811d9c6e04761f8811d93f204764fd811d89f204761fc811d834a047631a811d8c7a047631c811d83ae0476626811d986e04765db811d823e047608c811d8242047608e81cd856a073629b81cd9aaa073666981cd8486073668181cd85b607361de81cd99c6073612781cd84b2073666481cd85ae073667c81cd84a607362a781cd99be073666381cd9a26073613381cd8786073667a81cd897a073667881cd878a073622c81cd9a1e07366b181cd8542073622a81cd853607366bd81cd9abe07366ae81cd9aee07366b981cd8a3e073628881cd8932073617381cd85ca073616f81cd8a4e073629981cd8a62073670b81cd9c2a07362a981cd9c5e073672381cd8a86073656b81cd8a8e073611781cd9552073651081cd8a8a073677081cd9b0a07362a581cd8556073616e81cd846e073670981cd9c56073672181cd9cc207362a081cd9d2a07362ab81cd8776073677b81cd8a92073674981cd8a7e073672d81cd9ca2073642981cc87e30c441f8c30907e30c3c1f8cac107e30e041f8c3fd07e3068c1f8c08907e32b041f8c06507e3118c1f8c05d07e30e5c22f43a187fa0e8615d81a284032b04100c381040310e4100cabd04032b4c100c3ff040308041d0c46d09510cbe569832f8cd20cbe333832f95820cbe1c0832f80260cbe21c832f957a0cbe019832f8fe20cbe4c1832f8d160cbe34d832f865e0e8618783a1871a0e861f883a195160e864e08538865f2b04197c381065f10e4197cabd065f0f64197c3ff065f0d64197c4f90635073655e81cd9ca2073672781cd9086073642781cd8aca07362de832e83472b5c0d1cac3034728840d1c3e703470db40d1c3cf034707340d1c1a313f10db608f836d8232167a01cc03913fd086656b82199306086634582198d3608661b68219879e08665bb89fe80d707c4035c18d00d703f40f24033806601ae333806b8cd201ae560806b870201ae10c806b95a601ae236806b87de01ae565806b891e01ae566806b937e01ae07c806b811201ae235806b887201ae55e806b8e3601ae1fe806b80d60e8623183a187fe0e861cb83a187260e8618783a186220e864fc83a188de0e8602e83a1815e032a10ccad3043319a410cc66704332b0410cc3810433004c10cc43904332af410cc0330433080410ccad70433)) (q (ReplayFast.packedGroup 6 0x10622facac10beb000c2fac0950beb17240dc40038732000a195c32b1585000e1c8800386a6000e00181f683e707cc1a845f3958217ce33485f38cce17ce56585628303067c0c0c1810be72b0c2f9ca210be70fc4214427f957a09fe031827f807a09fe13f85f3811e005a03fc08100fd17c650283ce813310ac04cc7cb01332b0c04cc0fd013307c404cc0990be3092c0f545ef8b8a0b1201dc03b03ed04660de8119823207fa2f6c1fb0bdb061413745eb83f617ae0f885eb86d62b0a2f3c8cf157d175e77985cf87723cea16bc2d70b9d0eee56083bb81ca175a1d8ce9507630ec41ddc5490775179656985e583ea179656185e58aea2afa149c8d5157d0a06149828185022af21d9c3b107670ecc1ddcef70775178666985e187e2334207bc58501ef03dc21745df815e040a2eec43f06f1105621f84148bb7185c04c45d9846209e2020c1c10083010406645d786fe00722e9cad30ba728242e945d586fe0f4a0f9ca5d08b90266313809983e602622e9cad30ba7262c2e9c8d507e5160649a83d88aff200c2bfc23f04f114de0308ac08a4312241f944bf8a422b52028c17300a301440b544b3861e12ce43f83d8878315fc1e0c5810965098e2bf82638b02098a1d0c57f074316041d043b38b020eca174c58105d10a9615283c1997e0f0211accbf046b0a9411a429d997e0a76152829c877f0a941dfccbf077d0b0665f82c1854a0b02008c011097d0086152802085f70a9429b424f854a093a16dc2a505f50b5615282d5997e0b52133ccbf04cd03be15280ee840b081416d44f5854a13d2166ccbf059b0a941664209997e08261528208876316041d843c3997e0f0a1ddc57f07750ee62bf83b8876f15fc1db45498b0215221afc58106bd173e65f8cc68b9b32fc6644029805233922e5c7af0b970cec13944d386fe134e269838280a30374028c05103f90e0e1c185cb8702166a2e4c1990b9306342e4c42b0b932b0c2e4ca210b93117419645c5896e2b4a2dfcad70b7f1f2c2dfc335158516ee23685bb94f216ee1fe8366860b2b0c182ca210609015e0b5805782e2015e013805780ae2b62221c44313fd16e656985b9917e16e651482fc870f018c1c3c38707a516de22485b5907616d64198ada8b671db421745b1957a16c648585b1921e16c604885b18b0e16c624d85b18c9616c640985b1822204b22d7cad70b5f28842d345ad9ca216b64208e4e860f2afc183c5c3060d130e402856685db14f4176c2ed098714ec261458f87fa163e53f841e8b1b299c22242c581260b163af81b6802300a4008c2c5002333a4008c0110b1b33442c6cb1119a50816152820598ee081229dce670a7714ec73445819d7616061ac8ebc8aff3cbc2bfc20d1e5900a665f80288023338c008453999a614e635c8cd085030a0429cc539159515f603483d28af704ec2bdcaf1027915e63e188028aeb2884286413f830a04fa2b9cb530b0515be467856f91b6158a2b6cc350adb026461b441d9c1210761458e0a804b0f4c012c025019909f620e827c8ad7023c0db42fb989a0bea24acabd092b09fc00b42f585ea125659582f6827f07ec09fcabf027f2b4c09fc509027f2b5409fc20d027f04fc24ac279092b0f9424ac4f9092b27a424ac381092b107c24ac3fd09290f9656a83e587020de2106c443041b26f456a413f95a604fe467813f91b604fe46a813f959604fe2b1813f959a04fe4df813f935204fe4da813f937204fe56a813f87ca04fe1c0813f88d204fe20f813f87b204fe1ef813f87fa04fe184813f862204fe0fd813f84f204fe11f813f809604fe106813f843604fe0b5813f82e204fe1ae813f80ba04fe18b813f80ae04fe038813f95b204fe01b813e8ac70c2c2b1c37f07b108361068ad682eb019c0ba456187f215865ba83568abf051c0b943c78d360f1e40a858e8337066c1e3455d839a0b622adce1d0ab72cbc70d42939c120a4e1498e0a8ab3052c56c4557846209ca29dce510a772cd47274249848609262bd82488a73382429cc8111c1513ce16884f396560dd2156ce1d055b0ab470d44e9848613a62be82488817136c205c8f90817102c56644d190fa1342171ce5105c70b8c72744e79442167a26fcad509bf166c26fcb6d0919136e47f84db958213461bf8acc89670adc259ce4509673984259c54109671304259ce410967397429d44a9826207fa245c96d1401120e51383f888df2b54237c7ab08df297c193423f847e2b5a1f8c6c107e10b8672882e185c2393a22bc57908af15cc22bc56d08af15ac0ff407f80fe079a229ccd308a7040466843ff9dbe0ffe77083ff87220ffe1cc81f687e31ae40ff43c7828e08aa1d3c54b0a890e9612c854a87432b341d0ce6907430e84140ce0905030a04705414f9a06053e0a78d008743384c1d0c541074338ac1d0ce950743390c1d0c5570743396c1d0c3bb074314fc1d0cef707433a4c2a4434b95820d2e21280cc86870d2c560432f88560cbe12581e88637024c2c2427d84fa0e6a169c48b15950ad650782b591ea0ad6409856685630624157421993060862018cac3006307c4018c4e500630634018c41900630704018c469006311ac018c0fd006307ac018c1e9006300c4158c08303ed0abe13482fe802b181c00ac01515810a965da82a5807e2eda032ce5100cb393c032c065054b) (ReplayFast.packedGroup 6 0x1936053864d95ae1936510864d813e0916184824587260f8204fcac3013f040c04fc1e9013f079404fc245013f027c56c464b81720892324c1890b51191e569864794420d5a322c6450497092c323cac30c8f1f6456b464588da19161ab864587ee19163d18645958219163ab8645836619160d6864588d6191611486458162191605186458eda160a051cac30147028c0f34643803a190e02d83de8c832afc31fc8d5082518ee130863b8fb218ee1258ac28c730e04560461b8c360402319c25f0c670624319c5bf051d09860de826184c216aa278cabf09e3233c27844c38c1a130a317c37307b917462e385d18ba218be55e862f807a2b2a2efc18d0bbf08a42efc0490bbd18b656a862d957e18b6009862d958218b61c0841e8c4b26042e6462195aa1886569862187de1886565862187e618861ac8621919e18862a3862185fe18860de86218026188656086218702188620f862182420f622a3c1890a8f12bc2a3c0fd0a8f042c2a3c43506450e9e24483a793060e9e30884b085eb2b5c17ac54705eb08bc1d340ed959a03b606e80ed81da0bd22e6c20d0b9917b62f68ac4867b0cf4560461f957e187e22e85828c3700241f8459f81fa167e080859e8c27176c0f34611831218460c282fe8c170bfc305c1890c0b0c840b940df845a037e06f82288ab738dc2adc55b1c6917fe0c485ff8e3617fe033816a8bfb0c3c4fc437d95aa0df621f837d86fa0de22fdcad70bf72b0c2fdc32d0bf70cfc2fdc45d0bf70f3c1a241bd837a2afa1c4cac507130e242f6414995aa052656081498702052600983668227044c0a4c10b0291173620a89f887732afc1dcc8bf0773188c2c143b7876e17320ecc3b903b117361dc8f3c805300a467d44db805233e2102c2050b990e260de8abe867b136c19ec38915a906f633481bd867a2b12018c4e3006104660de8118865f1f2c19740e7812e039a257c71f095d0c5618a8ad28a4307bc2ec43cb87962b121c3c38715810ad646082b482430834090450b9376142a25bc4b70a410546351815089d313a455e437186e217ee20f85fb81120f7a08fce3f023f390408fc11f1c6d17de3e18ad68beb2b142fac71f05fd01be140806f80de2b322f9c3d70be702a40b545a18b8a168628185a187fa0c9a2cecac50b3b199c2bacac50aeb1ef42d54505958a141633382fe89e3199c2c244e7958a139e3e585aa89a315d4569446f9aa611be0cc8d5483c7078c5614177865205de0bb859a86672604199c30f09e1048e09183338cce0cce334833288c312dc230ca09037d0cce56a833393020cce5608333866611862788461959a1186187846189a21186033801c823f38d408fc55b098104660ff81198232047e08f85a0888b2b0c222c45d0b390e8e21c8abc86672604199c87d09e1084674983b082bf2b0c0afca2102bf0e8c195414989ce2b0a091cad5024719a4091c1230293236c0a4cacb02930d240a4c34f02932b5c0a4c3330293057c0a4c7b102932b5c0a4c4b7029328240a4ca07029319a40a4cac102930524108c46304230014108c5c904231c6c108c5eb037d057e560815f95aa057e3d8815f8706057e193815f86ae057e237815f87fa057e510815f9586057e212815f88c2057e0c6815f82be0892056c0ad04210eae54f8356866726ec56a431385f20c4e1d883139d260b1629f82c585de0b1629d8e5682930e0c0a4c373029312dc0a4ca09029302340a4c1970371048e56b812395aa048e2f98123959a048e4e481239596048e56081238cd2048e32f81238cc6048e3d8812382460526189814989e2052638d814992ee05262f5814988ce0526202814982920b1655e82c5811e0b161d582c5870610e20a4c9d90293276c0a4cad502931ec40a4c71b029317ac0a4cac1029325b40a4c977029327240a4c5e9029304740a4c50502931c240a4c33302932b6c0a4c5bd02930524162c383058b166c162c327058b10e4162c177058b23f4162c587058b1724162c093058b181c0e041498b8a052650481499492052616281498ad60522091c123088b2b54222cad7088b17cc222cacd088b2724222c669088b199c222cac1088b1ec4222c3e1088b12d4222c383088b2974222ca07088b1724222c71b088b17ac2fa41238be6048e56681238cd2048e22281238e36048a18aca1f062b22fc1ab412395aa048e3d881239392048e56081238706048e56b812388de048e2188123864e048e2cd812382ee048e47e81238b92048e52d812387fa048e2fb8123811e048e04a8123957a048e0018123862a048e2df8123866a048e56181239442048e22e81238b5e048e25981238656048e2d2812389e2048e09185fb92ee0f3a18ac7b1062b08ac18ac5f9062b1a3c18ac6a1062b0c540ff45f9962e1c222fbcac10bef2b542fbc46f0bef1ec42fbc3270bef0ff42fbc3830bef0f4c2fbc5f70bf317e42fdc15f045517e62df85f986760a3a2fbcad50bef1ec42fbc5eb0381111656b844595aa11162e284459412111638d8445888a17de3e585f7885617de2018ac2888b2b54222c7b1088b2b5c222ca07088b0a3c222c4450bef29742fbc5c90bef07ec2faca090beb17140df444595aa11163d88445851e111656b84459412111650384458b8a11164e48445888a17d647985f58bea17de1a885f7944217de56185f783de))) (q (q (ReplayFast.packedGroup 6 0x27e107809f858e027e04f8393847e0e4e40183938c660e4e1d3839388d20e4e23683938e3e0e4e38d839381020e4e0b8839382e60e4e1c9841386b2104e21a84138a26104e1ef841387b2104e02584138612104e188841380e2104e02e8ac0813f08ac04fc7bd013d0e9e1d384138456104e3de84139006104e0c484138e3e15ea1d3c633074f08fc1d3c57b074f1c7c401439383120e4e56983938bce0e4e1f983938da20202163cad3058f0264163c1b5058f06cc163c0b3058f083c163c293058f0b1c1c9c803072706241c9c27907270e4c1d3c513074f05741e94393865e0e4e19d841e865f0e0456042c78f962b5a149c099052716ac149c7cb15ad083e04c820f837a083e107829389ce2b5a107c0e51581020625b820e8077025c01dc081007502ce059829395960a4e2368292855f07a4157c13b055f0fdc157c48907f10a4e569829385260f52059c099016702cc157c245055f075c157c1bd055f06cc157c1ad055f11a4157c46d055f0abc163cac3058f138c163c13d058f0fec163c0fd03d10abe1fe82af81ea0abe0d18802848b06f4122c189055d075e31d8ad6827b03f42bd40b388da02ce059813d959604f61f78abe81670264059c1d7016718cc059c4ff016706cc059cabf0167004c059c0b3027b04f4122c5bf100504f638d813d8e3e04f61ae813d82e204f609e8245826609160268316816706cc059cad301670264059c1d7016718cc059c24501672afc059c01301671404059c3fd016711ac059c46d01670c34059c0d30167233c059c8c901670f64059cad701670b1c059c00301670cbc059c3f901672884059cac3016702cc1c9c80307271c6c1c9c71f07270d7425840b3802602ce28180b3847e02ce27180b2865f290c197c351065f113c197c9ef0b7d09165698245836609162368245957e0916009824586b209161f98245896e09164c1820f861a04ca0ebcabf03af06cc0ebc09903af004c0ebc09f03af03d40ebc50103af06b40ebc46b03af06d40ebc46903af138c0ebcac303af03f40ebc1e903af07ac0ebc083069502ce56980b388d202ce23680b3879602ce1d38620813f200c04fc5ab013f062413c4099836602660d6809988d602660da809988da02663d680998f4602663ab8099813e026627f80998a02026604c80b382da02ce0b880b3831202ce05981d78696075e06681d7841e075e0eb8245957e09160098245830a16a20ebc4e503af2b4c0ebc7e903af03d40ebc07f03af04440ebc0d3157d04461ab811187ee028a069c8cf01a70d641ef40b3831202ce56080b3837a02ce07280b3817202ce2d480b3849602ca04cc09f01332b5c04cc4e30133140404ccac101331d5c04cc75301332b4c04cc46b013306d404cc4690133087404cc0cd0133032404cc0d3013306f404cc0e5013301a404cc53701332afc04ccabd0133170c04cc30701330fd404cc5870133232404cc11101331c7c04cc0990b51034e3d180d3813e034e56b80d389c6034e28080d389fe034e3d680d38eae034e3a280d395a6034e0d980d3835a034e0da80d388d2034e06680d3837a034e12280d381ea034e12580d39586034e0eb80d38166034e25880d381fa034e19780d381a607f2122c64f048b0c8c122c113048b04f4122c57b048b1904565409f8f46027e3d7809f835a027e0da809f813e09165608245870209161c9841e813f2b4c04fc09f048b2604122cacb048b260c122c977048b1224122c7a3048b2b04122c745048b06cc122c1ad048b11ac122c1b5048b11a4122c46d048b02bc122c0a7048b1094122c381048b104c122c05f048b02e4122cabf048b1914122c451048b1934122c357048b2b5c122c8c9048b1944122c5fb048b18d4122c32d048b091422f4651849619463e58651845619465618651829a19460ab84b08bf72b5c2fdc7ad0bf71d142fdc5fb0ca316a4328c1890ca312bc328c59f0ca3044c324c435064517ee0c285fb827617ee29085fa8c8b2b4c322c09f0c8b260c322c1b30c8b2afc322c4890c8b1d5c322c6670c8b179c322c6490c8b1914327c1890c9f06142d446498266192655f86498ba213c2209c1b508271e8c209c3d3082706f4209cac108272b4c209c09f08272604209cacb0827260c209c48908271eb4209c75708271ebc209c745082706cc209c1ad082711a4209c0e508271924209c14d0827193c209c5a908270624209c4af082704cc209c59f0827290c209464f8c9e19462588651958619463e58ad68c9f056420f4649845619260b986498496192204fc7a3013f2b4c04fc1b3013f06b404fc46b013f06d404fc46d013f0fcc04fc3f9013f2afc04fc3ef013f233c04fc359013f2b2c04fc64d013f027c56b439381920e4e0ae8224813f2b4c04fc46d013f2b0404fc0e5013f0e0404fc3ef013f2b2c04fc3f9013f11ac04fca21013f2b0c04fc64f013f027c1c9c4250191027e561809f9582027e569809f88da027e1f9809f919e027e070809f81c6027e072809f8702027e1f7809f9596027e1ac809f87f2027e1fb809f8c9e027e064809f815e027e04f839386120e4e1c983e28c9f06f4327c4690c9f02e4327c2290c9f0894327c24b0c9f0c84327c14d0c9f055c327c5a90c9f105c327c71f09611936560864d870219361fb864d869619361e9864d819a1936012864d80be) (ReplayFast.packedGroup 6 0x10a6294841d898e107624c841d9b06107614d841d821a10761e18458850313cc5654011805200460a7801080530814014c0290503337c140c281083b04345614281840a0a06014828199be0a0626d8281893a33a2037c06f05032b2c140c281083b107456640119a260042092c125085304c4214450195a614065028570880f2b14203c7a7080d13ae36784eb807e078226bc71f0601133e07284cf958a133e3d884cf8e320c02102c2050903326c240c1bd19311076240841d883a2af2254c14b0953050c254c1cd0641126e072849b87020d0a150c2a10937053c68544958a9212561af84959dee175a241c54909070d7c241c54b09073bdc241cef309071514241c5cf090709d4241c0ff090712e47ba446d8bba2b52216ca5d15ad104e3338413919a0a1a1f4c095099d0f8643e83e1937227e2177c18d0805084672d82119cae084617c821185de08421ebce8d07af0c3c74543d1832a0702125cad5049710b4125cb79064d035607a80d5849600c2052c0d5014b05ac052c0a507ad0e9e71283a78a7e0e9e7228e5a87470cf41d1c93507470c3c1ec41eb8f860fa20ebc557158906b638d81ad8f5a200a021cac10087010c0d6cac5035b03940d641b5884a06d62728228835b06b40dac043036b061456241ad808606b60d9826e8343135c3b040d389d61252059c2191585027e21a809f89c6107a04ccabf01332b4c04cc8bf0133160c04cc15b05f9020e5698083919e0fca040c7bd0455007e0098abe8033007c00ccae90031010e569804388da010e021808187e602064c1808188da02060da808181320206021808181060206040809f835a027e0d9809f813e02ce1ab80b387ee02ce31980b383d202ce56180b388d202ce07e80b38166034e31980d38312034e30880d3830a034e21a80d3851e034e31680d38a2e034e1e980d382ae034e2fb822a81032b4c040c46d0103010c040c291010312dc040c3f30103027c040cac301030264040c1b3010306d4040c469010304cc040c13b010303f4040c0090103034c040cacb010302040d0c03d03432afc0d0cabd034317440d0c607034313b40d0c76103432b040d0c40f034301a40d0c49b0343161c0d0c1a10951034e56980d38086034e23680d393020fca041c46d01072b4c041c04301070d5c041c3f7010712dc041c09f01072b0c041c099010706cc041c1ad010711ac041c1bd0107075c041c2450107079c041c08301a70204069c13301a72b2c069cabf01a71904069c5d101a71834069c5db085d020e236808395a6020e021808393060fca021c09f00870264021c1b3008706b4021c46b008706d4021c469008711b4021cabf0087034c021c1eb0087010c041c3ef01072b2c041cac301072b04041c30101071c6c2a3404395a6010e55f8043919e010e1f780439596010e1ac80439586010e56080438702010e0128043819a010e01d80438086020e1f080838612020e18880838206020e0f4808381060d2a0f5c46d03d70fbc0f5cacb03d7027c0f5cac303d702640f5c1b303d711a40f540d388da034e1f780d39596034e04f80d39586034e04c80d38366034e23480d383d6034a197c04b00ad07ae31981eb866a07ae38f81eb8e3607ae2bd81eb827a07ae085864881a72b4c069c46d01a70fbc069cacb01a7027c069cac301a702cc069c09901a706cc069c1ad01a711a4069c1eb01a7079c069c3f701a70fec069c3f901a715dc069c48901a725b4069c0fd01a70024069c1ff01a7034c197c133065f1744197c03d065f2af4197c607065f13b4197c3d1065f1d84197c22b065f04c4197c587065f0e74197c069065f18e407640d3813e034e56180d395a6034e23680d387de034e56580d38166034e04c80d3848a034e46780d386b2034e19780d38612034e18880d39582034e1c080d381a60e8e2ef83a386860e8e1e883a2865f0914197c32f07b10a4e2b08ad2841f13b43b0409f813e083e565820f88da083e1f78abe813f083c04fc0b3013f11ac04fc1b5013f11b404fc09f05270a4c1d3cabf074f2b041d3c381074f03341d3c451074f2b4c1d3c3a70827104c241c64715ad104e5608413881e104e33384139582104e1c0841381f2104e1ec84138826120e0ae841e88270c44209c30908272b04209c38108270334209c0490827290c209c8c908270094209cad708271f2c209c00308270d44209ca5d0827117c19c4393841a0e4a1d3cad3074f0fe41d3ca2115ad0e4e4dc841e858f2b4c163c97509050a4e059829381320a4e0d6829385260b1e0c482c7874e0b1e0c482c7830a0a3a149c09f0527083c149c0b305270264149cad3052706cc149c1ad052706d4149c46905272afc149c66705272b04149c293058f0e04163c025058f0b1c1c9c3a707270a3c1c9c39308270f64209c13f0827260c2fe43a78f7a0e9e2df822a872715ec1c9c38107272b4c1c9c279072703e41c9c3d9072701641c9c04b072704fc1c9c30907270c441c9c30f07272b641c9c9f9072700dc12d42c7841e0b1e0da82c795820b1e1c082c788a20332149cac1052711b4149c71f05271c6c149c57b052705c4149c173052710d4149c513052703e4149c0cd05270094149c0490527017c149c07105270c24149c3d905272b5c149c3590c8d027e569809f8132027e149809f835a027e0d9809f8166)) (q (ReplayFast.packedGroup 6 0x2ae1e080ab856e02ae2ad80ab9c8a02aa0aacad502ab23e42cd41539a06054e680815382aa054a237c4550b7d10b656a842d94be092a1ebcc3507af189c61b4343846e161a0a9c15315b1033e0678343960e032216ec3c505bb115416ec5bf05bb35cc16ec4c705bb0b7c16ec53105bb103c16ec26305bb161c16ec23705bb0b741a1c2ab0687053c10ec4590535006600c8abc841701840b540158416005624d801595ae0056105801595aa00564dc801581ca00563ab8015802a0876118821d86860876561821d847e0876306821d8c060876269821d88e208763a5821d885a08760fc821d88ba0872105c01504172b14105c40d04171d5c105c60704172af4105c09304170984105c28f04171c6c105c0610417033c105c20b04e706240b9421d94620cb208fcad3023f260c04140158eae005600a811f823e08761c0821d8c0e087655e821d8126087624d821d80c208761a1821d958a0876064821d84e60876122821d843a05ca08fcad3023f005408fcad5023f0ff408fc9b9023f11c408fc329023f1ebc08fcac5023f03941a1406f80de047a16bc48105ad0f0603783c187ae0f021d0c3d707410a9603782a588de0a9624082a4846b11bc11ac481046b01bc11a429d88de0a76240829c877f12041df42c189020b0216ac48105a90bae1eb82ea81df120407742538902094a005c06f00150b3603782cd88de0b3624082cc898301bc260420988de08262408208856f01bc15b452780de149a14dc46f05350046008854f88de153a2a6c46f0a9b00442a645bf88de35722c3c06f1c2516061eb8e90805300a46894205840a33822b8c0291a29155e2378d5e89b711bc6b1440f80de38521d8c06f1c2d0e0e1eb8e92855f0f5c74a42a9840a337a141cf4305e909ce0728273958a09ce3d682738e360c02059ce4301673894055ce6109b5005600a80ab958a02ae05580b381ca02ce5898270802b02cc00ac49b002b02ac00ac0b3002b024c00ac757002b0054139c40f04e72b5c139c4e704e707c456140b395a602ce30380b3957a02ce30680b38c0602ce56a80b3937202ce3d780b3941202ce0bb80b3870602ce1f780b383f202ce56580b3917e02ce2dc80b3850602ce56180b3891202ce4c180b3807a02ce05983428337048c1e540b3848a0782055c0b30157126c055c015015702cc055c381015709cc055c60d0157180c055c0930157103c055c3d301570324055c0ab03370bfc0cdc24503370fb40cdc43b03372b5c0cdc3cb033705cc0cdc5f50337155c0cdc4e70337182c0cdc36703372b0c0cdc10b033717140cdc213055d02ae04980ab870202ae06480ab881e02ae56980ab8c0e02ae55e80ab8f4602ae3d680ab8eaa02ae3d780ab87de02ae20f80ab876202ae05880ab8156066e04f819b9596066e228819b807a066e00b819b8ac2066e142819b8b52066e0fb819b83360aa656182a98f962b5a0cdcacb033700f40cdc19b055303f4154c1fd05530c5c154c36f05530aa42b8c12105a515860c485618e3e15862578561814a04ca2abcad30aaf28242abc3150aaf07e42abc8f30aaf29742ab40b384e602ce56a80b38f5e02ce4dc80b38c1a02ce30180b38ac202ce47980b383f202ce2b880b3837a02ce12280b28ae315842b8c33d0685158656a85618f5e15862cd856194122b4a059cad301672824059c8bf016716e4059c0b307e5155e4dc85578f5e2a6a1e6c7ad079909ce562827381ca09ca2a3ce2f0a8f14d413143b186ce0ec6054841e85132af4144c289002d0e9e35083a78d1e07fa131c3d704c738bc131ce2b04c73924131ce5f04c71504131c00104c70ec4131c263074f3a4c1d3c55b074d145e07e83468a2710342d44347868e07a2279c8cb07a9136e71f831387ae0c4a24ec30f093b0cf42c042ed898a0bb2214c20508531204214c46f085301bc214c3d70853337c214ccf50853343c214c4bb0853357c214cd770853143c214c2fb08530ef4214c2d70853336c214ccf10853342c214c45508533574214cd730853131c214c2df085314c4214ce15085336ac214c06b085314a4214c021085308dc214c2530853384c214c3c3085338ac214c4590853390c214c29b08533984214c2ab08530004214c23308530adc214ce3f062739741894211840a0846008821180520846237821180de08461eb82119a26084625e82119ac608466bd82118a9a084629782118a4e0846674821199c2084667a82119a1e084625d82119abe08466bb82118a3e084629682118a66084670b82118aa60846133821199e20846685821188aa08466ae82119ae6084628882118a56084629882119c2a084671782119c8e084620e82118a52084611b82119c26084671582119c86084673082118002084621482119c4a084629d82119c7e084220ec46f083910a61028429805210a6008842987ae10a6037842988de10a62a784299a2610a625e84299ac610a66bd84298a5e10a629384298aa210a6674842999c210a667a84299a1e10a625d84299abe10a66bb84298a3e10a629684298a6610a670b84299c5a10a672384298a8610a6133842999e210a6685842988aa10a66ae84299ae610a628884298a5610a629884299c2a10a671484299c8610a673084298a8210a61d884299d2610a629f84299cba10a671f84299c4a10a67098429846e) (ReplayFast.packedGroup 6 0x8f6014823d897a08f626d823d855208f667a823d9a1e08f625d823d8aae08f66be823d80d608f627a823d877a08f616b823d99b608f6678823d9a1608f622a823d8b7e08f66bc823d8a3e08f6296823d9ae608f6288823d8a5608f6120823d876208f6263823d8a5208f611e82e1881e0b8671782e19c8e0b862a682e18a5e0b8600582e18aa60b8621482e185c214ee1aa82a287af30d41ebcc3707af0f5c29dc61703f1145e27480aa85db06f42c142098052082625e820989b608266bd82098a3a082629682098a6608261d8820989ea08261de820985ae0826102820999ea08266878209897608262ab82099aee082628782098a5608262988209881e082671782099c8e0826010820984a60826133820999e20826685820988aa08262df82099ae6082626382098a52082611b82098b0e082671582099c860826730820985da082600882098a46082600582098aa60826000820989d2082629c820889571f2c40144958cc2125630c8582879b184c56140018a86000600083cd8a76397a1c1c8d5050d0dde569837791aa12aa162cac3058b08ac162c4fb058b037428b42b78f960ade56182b783e20ade21582b7881a0ade56a82b7856e0b1604a82c58b660b1603682c582220b162e282ba856f2b0c15bc1f1056f06e415bc377056f171415bc46b022101be15b806f80de0b1672282c59cba0b1672b82c5858a0e0e29e838387060f362c0849487432b141d0c66707990b866d582e180220b8601482e1897a0b8626d82e19af60b8629782e18a4e0b8603582e189ea0b861de82e185ae0b8610282e199b60b8667b82e19a1e0b8625d82e18aae0b866bb82e18a3e0b8629682e18a660b861d882e18aa60b8673482e199e20b8668582e188aa0b862df82e19ae60b8628882e18a560b8629882e1881e0b8671782e19c8e0b862a182e1959a0b8626382e188520b8629482e18ada0b8611b82e185c20e8672f83a086d30da456245b3881a16ce0fb85b389ca13ea058c229016302c4088457d91de15f647a81f8885b0cf42be429f958a0a7e3d3829e878f16cc2d142f983060be60a184a284c7281417c40658052019625e806589b601966bd80658022019628e806585ce019629380658552019627a8065877a019616b806599b6019667b80659a1e019625d80658aae01966bb80658a1e019629580658a62019620780659c5e019629a806599e20196685806588aa01962df80659ae6019626380658a52019611b80658b0e0196715806584c6019672480658ab6019611980658556019614d806588b201961e1806584a601960108065986a019661b80658c52019631580648767296c1d9c9a709190d2e3d3842c86630cc41a542f992fe0be64e283c685db1504176c2f905db14ec72d42358312082a104c2af041308d4104c20905db3904176ce5d05db0b14176c2ed07670e0c1d9c58107650216042860b812e0332303cac50c0f06f4303c3030c0f2dac2d44603839615ea1b1c09306c70cf41b1c8f906c72b341b1c06706c70d8c06445fd88fa2b0a140c8bb0121036603380d9850203661b280d88783334c1e0c61b19a10b8e6d582e38aa60b8e67482e388520b8e1e082e385c6114a2fdc3bd05ad0a4e1498ad28bef2b542fbc9b902a917d60be81f88bcf1c6c2f3c0610bcf09cc2f3c213019d0f864c083e08bbf05cc2efc21301a117760488abc8bb3393c16e45d7957a16365a9842e87db01841f6453f879e16ba139c06104e513ce21e84f3886e03f2253cad5094f23c42c6448189e62b4a1c3cac5070f1f2c2d5429394420a4a069c097094d018e29f8382802b0e1c00ac755002b181c00acabd002b0054031cacd00c7018c069c09301a70fbc0694387870e12063038481957a120600a8481959a12060318481812612022bcc0ed03f90e1e3038387957a0e1e00a8387959a0e1e031838781260e1e1df83878bae0e1e2bc83868baf024c2ebc0150baf2b342ebc6070baf2af42ebc0630baf2b4c2ebcad50baf28242ebc3ef01a7034c565426f837a09be333826e8af32b142bcc2450af30f2c27e43bf837a0efa240c0e50ba90efe1bf83d28337066c56242d5958a0b5633384e68567199c2bc42a3986a0a8e2ed8c3685431204562429f872a2b120a9c4fb02a706740fb40ab855202ae67a80ab8ae202ae17d80ab877a02ae16b80ab99b602ae67880ab9a2202ae15180ab89b602ae6bd80ab8a3a02ae15080ab8aae02ae6bb80ab8a1e02ae17280ab8a6602ae1d880ab85aa02ae1df80ab853e02ae2df80ab9ae602ae26380ab85be02ae29880ab881e02ae71780ab9c8e02ae29480ab846e02ae2c380ab9c5602ae72180ab9cc202ae2a080ab855e02ae00880ab85ce02ae29380ab8aa602ae2a180ab853602ae15580ab846602ae0558153856e054e03781539cba054e29f81538706054e2a481539dee054e0ec81539de6054e1af81538b02054e17681538982054e11a81539c3a054e70d81538566054a2e8c1f50bb1173e131854a8ab70adc2adce450ab701bc2adce610ab70004189404f809a013e027822a8a9f02e411445478a7a160224dc531081d120633382fe815b3174056c0ad18b511c6562847182460bfa1e0cce90783342c1e0c455078316fc1e0cd73078314441e0c41d078314ac1e0c529078314c41e0c2370783103c1e0c5870a8d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3660b080d9800a036609c80d98bfe036603380d983ee036621e80d98abe03661a480d884ff23c413fc8f904fd0d8e15083638b8a0d8e0dc836382f60d8e569836395aa0d8e503836384fa0d8e0fd8363958a0d8e46783638cce0d8e4fb8363927a0d8e25d8ad686c31c6c1b0c72106c31c5c1b0c18906c31f9c1b0c5e706c30cb41b0cabd06c305841b0c06706c3155c0b942a189a22b5a0bcc81302f105ee13e817b8da205ee0c4817b891205ee137817b826605ee01f817b82f60a862f782a18b7e16120bdc17b0543233c569417b891205ee13e817b831205ee368817b854205ee38d817b826605ee01f817b84de05ee4fb817b93e605ee56a817b863605ee217817b8b0a05ee0e0817b8c4605ee1b1817b891a05ee49e817b82f60d862f385dc854309f4150c189081109f62b8827d84fa0a860fd82a1957e0a8633382a18b520a863e58ad682f32afc0bcc44902f305e42c3427d957e09f62c6827d8b8a09f62b5827d957a09f62b8827d8ac209f6244827d95aa09f6333827d8b7e09f62f7827d899609f60db827d8b0a09f62c1827d892a09f604a827d811a09f6209827d892e09f601f827d849a09f62e0827d8c4609f630a827d959609f609b827d854209f62d4827d86c209f63d8827d950209f63e3827d95a609f6503827d8c3e09f6002827d83ee09f61a4827d8baa09f613e80d88bab2b342eac87f0b6d09f621e827c8b7f233c569458d957e16362688ad684ff2b3413fc61f04ff117413fc58d04fd161e30f858788ba16322b8cac50ae303942f6456193062b4a2adc1850a11155e10980ce8a7b0ff424645138462144a170c18d05c308c4170c2e10a410eae1d5828e89b7298c0fc44bd813a2afa25dc90b0b910bae2b58abc85d30bac1744029805212ea154c571097508161028cf484cf0aa467a40ef81de099a129c25304cd0f0e07783c2897712f426d42d78976155a161c2c305ad14ce38d8560838b0714301437186e22b52298c5d51581125624a8abe84e71c6c13944c3918e130a04fc09f15a90ac60de82b0888f0834223429d8c120a72275c53d157d0d2e1a58ad488ab1ebc23e40cf819e2b0220ec18909d509862068260856b183c15a440f92ee103e4da89f8876704c41ce40b3959602ce71b80b3855a02ca1d1c1bd07472b0c1d1c7cb07472b4c1d1c647074728841d1c359074718d41d1c3f9074714041d1c15f074725b41d1c1ff0747269c1d1c3b307470e8c01a43bd8f7a0ef2179cad505e7297417943bd8f4e0a3a1d8cedf0763000c77042f391e6123216fc9b9071908de15182379c6e08de6d5823799d208de0868237855208de67a82378ae208de25e823789b608de6bd82379a1e08de25d82378aae08de6bb82378a3e08de29682378a6608de1d8823780d608de27a8237877a08de16b823799b608de67882379a1608de22a82378b7e08de6b982378a2208de29582378a6208de20782379c5e08de7238237802208de29782378a4e08de2a98237957a08de565823795a608de11b82df84220b7e2dc8d84853b23241aa423d959a08f61bf823d959a08f6033823d86160bca11bce37046f2b2c11bc10d046f33a411bc23d046f10a411bc8c90545084667482118552084667a82118ae2084625e821189b608466bd821199b6084667882119a22084625d82118aae08466bb82118a3e0846685821188aa08462df82119ae60846288821185ca0846299821187620846010821184a6084620e821185be08462988211881e084671782119c8e0846008821185ce084629382118aa608462948211842208de11b829d855a0a762c3829d83ee0a76715829d8ab60a76002829c8c2704f4309c0a10645183655585a8863b2b4c18ec667063b233c18ec3f3063b096c18ec03f0b0903b656680ed891203b64c080ed827603b656580ed89e603b607680fc82eb020c0bac8f902eb102c0bac31d02eb12240bacacd02eb02ec0bac13b02eb13cc0b540ed959a03b603380ed81da05d22eac0670ba9178e12482c08acb01942a5454183321506215832a853b08cc14ec1f9053b092414e42af8c2a2b0a120c541055d082629983b0837729740ddca5b0481063e502818f9bc6063e562818f86d6063e14f818f94ee063e6d5818f87ce063e035818f829e063e10483ce8233288408cca070233281408ccac502331f2c08cc5c50233139c08cc5a9023329dc08cc72102331c5c08cc3e702330d4408cc9f102330f3c08cc15f0233058408ccabd0233023c08cc5e7037103ce55e80f393a603ce4e680f3879e03ce08c80f3837603ce1ce80f3831e03ce07985658bc615920b0cacd02c318640b0c61d02c311740b0c5b502c30584224460b837e182e2bd860b8332167a2c0c64f0b032dac308405180ce01460b58051887a01422a6c20d0a9b04fc2a1c0c102d512ae3d884ab8e3612aa124c24915790b8e6d582e399d20b8e03582e389ea0b8e1de82e385ae0b8e10282e399ea0b8e2b882e3897a0b8e26d82e39af60b8e01082e384a60b8e13382e399e20b8e68882e389760b8e2ab82e39aee0b8e28f82e38a5a0b8e29982e387620b8e28782e38a560b8e29882e3881e0b8e71782e39c8e0b8e00882e38a5e0b8e29382e3959a0b8e73482e28a7b09dc29ecb5d07e912ae33384aa8a77040c2bd42e1816e037a120c45d0483057c0ff423d9b56) (ReplayFast.packedGroup 6 0x5e6140817983f605e60bc826f881209be0c2828082f304440bcc06d02f30e040bcc09d02f3075c0bcc36702f30a040bcc1fb02f31c6c0bcc7b102f3200c0bcc23f02f305e4137c0e504f105e60c2828082232afc088c66707110276036809d83ae0276140809d83f602762b5809d957a027655f809d81420276467809d81ee02760c2809d836e0276566809d84de0276049809d813a04461c181118a9a044643f8111822205e62c28179959605e60bc82b3849a0ace2bd82b380d20292140cabf05032b14140c66705030284140c8cf05032b5c140c2d505032884140c7cb050316a4140c28105670ff4159c491056727bc1364281957e0a06036828187020a060eb828186ce0a06544850c84ff13f413fc64f01e9075e55f81d78b8a075e05081d789a22b5a088c8ef022323d4088c45d022105e649e817982f215a207bc18509f9028605080f681632b0c058c0fd0163078c058c137016300fc058c03d01631614058c42f016302c455e40f7958a03de07285ec81432afc050c8cf014301b4050c66701430284018cac3006307c4018c47b00631064018c03101ef024c07bc4b701ef144c07bc41d0b0902c630485da81432afc050c66701432b0c050c1f10143233c050c0a1016311ec058c18d01631064058c09301630254058c5c5016312dc058c58501631074058c5130161028655f80a18cce028646780a180da02861c080a1958602860f880a1814203de0db80f78a4a03de25e80f7850e03de56580f78b0203de21d80f7886a04f2050cabf0143199c050cac30143028407bc7a501ef07ac56b40a1957e028603680a18b8a028624080a19596028646780a189f202864c180a185fa028625b80a188d2028633380a1870202860f880a18b02028625880a1826602862bd80a181da028627e80a1814203de21a80f7807e03de01e80f790fe03de1c980f78be603de20f80f781ee075e21781d7957a075e03481d78f4e075e47c81d7853a075e0ad81d78882075e2fa8a9a82eb17143234111957e04462b9811080db0acc036c27f00db05d4036c06d03af2b4c0ebc28103af075c176cad505db1e9c176c4a705db0bb418ecabf063b199c18ec8cf063b062418ec71b063b2afc18ec1fb063b06dc18ec1bf063b024c18ec4bd063b0a1c18ec61f063b2b2c18ecac3063b071418e42b384fe0ace55f82b395aa0ace03682b38f4e0ace1598ad6863b2afc18ec1fb063b15ac18ecabd063b061418ec1b7063b031c18ec279063b024c18ec287063b0ac418ec0c1063b161418ecacb063b05cc18ec24d063b037418b42ed95aa0bb603682ed84fe0bb655f82ed8cce0bb62038ad68563150c0db428195aa0a06036828184fe0a063d382818a120a060c48281830a0a062828abe82eb2b4c0bac17505031224140c5c505030fcc140c8cf157d05d6158817582ea0a060de828185020bb62e282ed95aa0bb603682ed84fe0bb63d382ed8bee0bb656682ed80ce0bb60b582ed81ca04ee2ba813b958604ee0f8813b89e604ee09d82ed8e3e0bfa158c17505632b54158c06d056309fc158c7a7056105d62e2817595aa05d6036817584fe05d63d3817582ea0bb609f82ed8b360bb620582ed81260bb618e8abe82eb0bb40bac28102eb01b40bac27f02eb17140bacad502eb1e9c0bac50902eb166c0bac40b02eb06bc0bacabf02eb16740bac11f02eb05d456142ed95aa0bb603682ed84fe0bb63d382ed83120bb60c282ed8a0a2afa140c27f05031c6c14042a18cce16aa140c281054301b4150c0e50c0d0a06150828195aa0a06036828184fe0a063d3828185020bb62828abe850301b4140c27f05032b54140c7a7050307ec140c27905031034140c281157d0a8656a82a180da0a8613f82a18f4e0a860c282a18a0a2afa140c667100509fe562827f81ca17b20ebcad503af23dc0ebca0709bd02d627a80b585f602d662e80b598b602d605a856c822313ac088c281085d036611580d9863e0892036cad500db0364036cac300db0634036c1f100db01b4088c20d022326e4088c509022326ec088c55b02232b34088c18902232b14088c06702230bbc088c1c102230d94088c5c502232afc088c6670223104c088c51302232b2c088c423022307a4088c0fd0223030c11e406d957e01b606c806d958601b60eb806d95a601b6467806d88f601b6049806d89e201b6036811185de044625b841c80db2b54036c0d900db2b0c036c1d700db11ec036c66700db2b4c036c8cf00db024c036c58300db0254036c1f100db0634036c51300db1184036c42300db0444036c1e700db01b413fc5db04ff13ec13fc8f70a79075e06c81d79586075e0f881d7831a075e56a81d7958a075e0eb827f846209fe569827f919e09fe13f82a181260a8604a82a1816e0a8617682a184520a861fe82a188c20a8621182a1891a0a860f382a191ee176a13fc47b1585036655f80d981b209fe4678ad281b3036413fc26d15ad09f62d1827d8eda09f62b983c682f729dc1a840d9957e036613e80d993ee03664f980d98da203660c480d98912036656a80d982f603660fd80d9958a036656980d98e2e036638d80d98e42036633380d99302036646780d99596036615080d9940e036613f80d9927a03661b180d98126036604780d9812a036604680d98b0a03662c180d98c3e036655e80d9807e)) (q (ReplayFast.packedGroup 6 0x11e55f804787de011e56580478152011e106804780da011e0c4804782c6011e0ac8047830e011e0c18047830a011e135804783ae011e5668047812a011e0d48047851a011e23b804788e6011e226804784a2011e223804781b6011e05d8047844a011e2288047817a011e25980478c86011e02389f881770d2c56b40478456011e1128047881a011e02380bb815e02ee22f8254816b103405ac06d016b114405ac425016b0f8c05acad7016b10ac05ac7cb00fd013602680b5816a02ee0c480bb8e3e102205ac5c5016b2afc05ac04d016b0fbc05acacb016b260c05ac3f3016b0d6405ac8c9016b0fec05ac3f9016b030c05ac0b50177024c05dc0950177023c05dc1a901772af405dc5c3017702ec077c1bd01df0394077c5a901df0fd4077cac501df1034077c76d079902ee1ac80bb95aa02ee2b780bb959a02ee4dc80bb807202ee4fc80bb893a02ee05d848c8187260c061cad5018726ec061c4cf01871294061c9f901871274061c48d01772a7456b40b595aa02d61f780b5959602d64c180b587e602d645f80b587f202d60e080b5813202d60de80b581ca02d658380b58b5202d60b680b5831a02d603480b580ce02d603080b5958602d656680b5957a02d616380b58ed602d63b680b5937202d601c80b58b8602d613180b58daa02d61fa80b58d1602d604880b58b3202d60ff80b591e602d60ee859681330d6404ccad5013315bc04ccacd013326e404cc039013327e404cc49d0133123404cca9d15ad013614b804d989a013655f804d95aa01367af804d8b8a01367b8804d80da013604c804d83120136204804d8a1201361f6804d8bfe013638d804d87de013655e804d959a013668d804d9596013614e804d98ee0136257804d82d601360b8804d809a02d605a80bb812602ee06080bb812a02ee04680bb8176030e06280c398b6030e07c80c395ae030e14180c38696030e17980c3862a030e00180c387ae030e0fc80c3829e030e0a680c3862e030e09980c38b8e030e06180ef9bc603be3fb80ef8a4203be15783f4818736ac061cad701870c54061c4f5018717ec061c06d01870ffc061c3ef018738dc061cacb01873bbc061cd6b01870844061c2370187334c061c45301872b0c061c6b90187001c061c7cb0a7d02d60c480b5881202d62e280b595aa02d656680b5853a02d628480b5838202d656b809b85e6172204cc297013333a404ccc4d01332afc04ccad501333d0c04ccf5f0133171404ccf71013301b404cceef013335ac04cc011013302d404cc1bd0133039404ccb070133038404cc0e301332b1404ccde30133043404ccd1b0133181c04cc3ef013316a404ccdab01332b2c04cce37013331dc04cc40d013301ac04cc14f0133069404cc4f5013300a404cc5fb013335ec04cc205013314bc04ccd0f0133149c04cc2d7013335dc04cc51f013314b404cc2090133154c04cc2b30133024c04cc0c10133025404cc08d0133023c04cc0b7013306a404cc099013705ac04dc3ff01372af404dc0df013708a404dc18301370ff404dc2a7013738b404dce470137000404dc09b018726e4061c29d01871234061c8f3018707e4061c3d701870924061c0ef01870b04061ccf101870f14061c459018711bc061c29b018735cc061c51101871264061c52b018714a4061c49b01870d0c061ce2901873894061ce43018738fc061ce6101870c4c17a409b812a026e566809b847a026e185809b8186026e17b809b851a026e04d825788e6095e12b829485671714159cabf05672b54159c0b505670394159cac505670c04159c455056706d456b42819e860a064fc8281881e0a064b68281849a0a060cf826f8b5a09be12c85ce849b07fc126c5e10a2d05b6064816d842605b205acabf016b02d4126c2030bd908c62b7823189b20bf2101c10d04072b54101c7b10407048c101c803040708fc101c18504f105e603f84fa821b2b54086c179158902d655f80b595aa02d62e280b58bda02d61f780b5959602d605a810d827e04360c2810d841604360b5810d8af604360b8810d84f2043655e810d80ce0436026810d959a043614e810d821a080e049820395ae080e17982038462080e0a682039586080e1d18203862e080e22e8203849a0fd2086c203038102d62e280b5957e02d62f680b5989a02d67a180b583ae02d605a810d836a2b5a05acad5016b023c05acabd016b17b405ac3ef016b2b2c05ac26b016b2b3405ac29d016b31dc05acde3016b346c05acad7016b0a5c05ac095016b0a8c05ac0b5021b17ec086c10d04df0234137c06d04df0ffc137c08f04df0fbc137ce3704df2b2c137cf5f04df3dc4137ceef04df35ac137c34b04df0c54137cdab04df01ac137c14f04df084417a426b80da09ae1bf848e83af17b40ebc5c503af11f40ebcad7036b2b0c0dacad5036b0e8c1cf41798f6211c2036c06d15a5044621a811189c61492050c18d014308c40da409d854e3892036c06d013b0a0404ec0e50bd901b60bc806d95ae01b6050806d944201b61fe806d81ea01b61a8806d957e01b6467806d83ae01b604e806d850201b60fd806d8ad601b655e806d87ce01b608e806d8e3601b6088806d80da09ae566826b8bd209ae135826f8b6209be244824c80db01b4137cabf04df0284137c1d704df0e04137cad704df0274137c4ab08d9) (ReplayFast.packedGroup 6 0x2ce05d80b395aa02ce2b580b3957a02ce03680b3817a02ce56680b3853a02ce07d80b3816603be56b80ef818603260df80c995ae032621580c9883203262e480c99586032600280c9944203260fb80c981d60d42061ca5d0b9102ce02380b38ad602ce55e80b3957e02ce56a80b3817602ce0df80b3817a02ce56680b381f602ce14e80b3833202ce18780b38166030e39080c38e2e030e25780c3818603263f380c98832032656180c995ae032604d80c98a8203260c080c99442032653b80c982c203262f88aba81872afc061c047018715ac061cabd01872b54061c0bb018706dc061c1bf018702f4061cacd018703ec061c0b3018712bc061c30f01870a74061c19901870234061c095018701b4061c0c3019303e4064cad70193026c064c003019310ac064ca0501930324077c3cf01df034c06cca5b0865032606481be81a707fc069c3cf0915032621580c98332032615d818081872b34061c0fb018712bc061cb3101870c3c061c29d01870cf4061c4d3018712d4061c3a901870dcc061c0c501871124061ca05018707b4061c17d018714cc061c03f01870ae4061c0c301930744064c1cf0441030e56180c387e2030e22e80c3888a030e51f816e816702ec059c30f01670e34059c047016715ac059cabd01672afc059c1bf016702f4059cacd016703ec059c1990167103c059c0b3018715ec061c41901872b5c061c42b0187060401a40b395aa02ce05d80b3861e02ce4fc80b380da02ce02380b38ad602ce55e80b3957e02ce56680b381f602ce23380b387c202ce20780b3871a02ce67480b3853a02ce0db80b3989a02ce04680b3812a02ce1ff80b3837e02ce7a180b39a3602ce0c280b39bc602ce63b80b3818602ce3d380b39b5602ce03580b3829e02ce20c80b3958602ce6c180b38166032607c80c995ae032604d80c98006032621580c9944205ea059ce67016738dc059cd6b016700a4059cd7b01671474059c52d01670824059c4f5016717ec059c2050167343c059c2d7016735dc059c50f016714ac059c49b016738bc059ce4701671284059c0210167094c059ccf10167342c059c46f016735cc059c4c7016714a4059c343016738ac059ce4301673984059c24101670044059c5230167149c059c55301670004059c1c901672af4059cf71016701b4059ceef01670cf4059c37301671124059c2ad016702cc064c1dd01933894064c1ff01931784064ce3f019313a4064ce5d01930b34064c2a50193018c064c54701930ba4064c54901930d7c064cef101933bd4064cef701930edc064c1d9019303fc064c51b019309d4064cf75019312e47af40c3851e030e2158ad6817b01b405ec37f017b019c05ec01d017b019c05ec37f017b132405ec189017b05cc05ec213019502ee56a80bb808e02ee05d80bd81ca02f60de80bd8a1202f60df80bd831202f62d480bd88562b5a05dcad50177011c05ac509016b26e405ac1bf016b142c05acacd016b055c05ac37f016b084c06540998f620f2a026c0e5009b06f4026c5a9009b10ac56b4047808e0136562804d81ca17b2023cad5008f011c026c71b009b1ec4026cabf009b0c041014047809a011e10680478b8a011e55f8047808e026638f809993060266252809987f2026604c80b5837a02d607280b58b5202d65558ad6808f0134023c0a9008f011c05ac0b5017702ec05ec0bd01870254061c0c101870a34061c173018711dc061c0dd0187113422340bd8b8a02f602680bd95aa02f655f80bd808e02f605a80bd959a02f607280bd841a02f60e080bd88fa02f605e80c38bce030e55e80c3853a030e04d8ad6817b06d456b40bb837a02ee0ac80bb8c9e02ee2c080bb881a02ee05d80bd838202f62158ad6816b0a5c05ac06d016b011c05ac0e5016b378c05acc4d016b06f405acce9016b171405ac04d016b2b5405acabf016b0fbc05ace37016b2b2c05acd1b016b3d0c05ac0a9016b3d7c05acf71016b3bbc05acd6b016b004405ac067016b10dc05ac453016b099c05ac2a9016b35ec05ac0b5017b15ec05ec173017b04f405ec0a5017b17cc05ecac3017b360c05ec033017b128405ec51d017b0b9c05ec527017b154405ec0bd018736ac061c14f018714b4061c2090187030c064ce2d01930254064c08d0193391c064c3ff019331dc064c42905e9030e0e080c38426033a05ec7a7027502d621b80b580ce02d656580b5861602d607180b581c202d658380b5837a02d605480b582b202d60c180b58c9e02d62c080b5881a02d605a80bb835202ee05b822c816b2b2c05ac0c9016b0f4405ac0af016b114405ac0b5017707f405dc317017701dc2ae40478b8a011e0268047957e011e1f780479596011e0548047808e02ee2bd80bb817a02ee04a80bb835202ee14680bb88ee02ee22680bb818602ee56680bb888e02ee05d80d381ba034e06d80d8818713cc061c231158502f602380bd8b8a02f602680bd957e02f61f780bd959602f60e080bd817a030e56a80c3959a030e0e080c387de030e56580c3841a030e06180d38912034e09980d3807a034e55e80d3853a034e04d8ad681870834061c3f301872324061c09b15ad02f603680bd86fe02f618580bd8ac602f603380bd864a02f606880bd80f602f603980d281330fbc04ccacb01330fcc04cc09907f1011e2e28047809a))) (q (q (ReplayFast.packedGroup 6 0x2ec0b6c06d02db2b540b6c04702db2afc0b6c12302db07ec0b6c16d02f72b340bdc08f02f72af40bdcad702f70ddc0bdce3702f728840bdc50102f726e40bdc7cb02f70a740bdcf5f02f707c40bdcd8302f733a40bdc4a102f7346c0bdcc4d02f73dc40bdceef02f735ac0bdc09b02f70a0c0bdc11902f7197c0bdc66302f731dc0bdc18f02f703cc0bdc26d02f725b40bdc1bb01d103ce04680f380da03ce04780f3944203ce04980f386b203ce31a80f38c7a03ce1ec80f387b603ce0af80f38b4a03ce1b980f3873203ce07985ae82db01b40b6c37f02db019c00e41418a120e3205dc0470177015405dcabf0177023c05dcabd017707c405dc1230177050405dcad7017705b405dc0bb02f72b540bdcabf02f72b340bdc29d02f728840bdc7cb02f725dc0bdc96d02f727bc0bdc1bb090d02ee55e80bb957e02ee56680bb83f602ee0f880bb95aa02ee4dc80ba82db0c2c0b6c37715950506023814195aa050602a8141957e0506047814183e20506187814182460506049814195ae05063e5814194420506136814187f2050646a8141940a05065658141861605065668141937205065008141879e04ee0af813b86da04ee092812f8c6e0e72091c047024707c4561411783aa0e72089cabf022723cc089c43902271174089c5d70c3d015602a8113957e044e56a81138f62044e023811383f6066a077c06d01df0dec077c34f07b103ae52f80eb8f860d4205ec30f05bd02ce15580b38786087202ac04700ab07c402acac300ab2b5c02aca2100ab1f2c02acabf00ab07ec02acad500ab01b402ac05501670ddc059c09b01672b2c059c5c50167281c059c1b901671504059c0c301671854059c351016703ac059c3530167065c317409b9586026e3e5809b836a026e323809b919202f202ac04700ab2afc02ac1f100ab2b0c02ac37700ab2b2c02aca2100ab1f2c02acad500ab07ec02ac05501370c3c04dc30b01370e3404dc0ef01372af404dc061013700f404dc01701370a2404dc28501370af404dc28b013702cc04dc189013708d404dc273013704e404dc0dd0137167c04dc4470137066404dc44b0137026c0dc40b3958602ce1bb80b3959602ce18580b3959a02ce18780b395aa02ce51080b38a0202ce3e580b386d602ce0da80b38b5202ce23380b3806a02ce54280b3940e02ce32f80b38cc602ce4ed80b382be02ce059859081df2b0c077c37701df2b2c077c30b01df2b34077c30f01df1f2c077cad501df0a74077c0bb01df1c84077c71701df02f4077c5c501df06e4077c54101df1874077c61901df03bc22e40bd95aa02f656180bd944202f628080bd87f202f64b680bd93de02f60dd848681772b5405dcac301770ddc05dcacb01770c2c05dcacd01770a7405dc30f0177288405dc50101771f2c05dc36b017706d405dc5a90177119c05dc03501772a1405dc65f0177198c05dc9db0177057c05dc44901671874059c5b508b902967a180a58bc2029629c826e813711d41464055937201562988acc808f011c02acac500ab03942f64051940a04ba023c04700a32afc028cad500a31ec4028c05100ab03940cd4051957e014602380518246014656a80518f6201460cd80518f62014638d80519006014611f8051830a09e2023c04700a32b14028c1850811011e56a8047808e01462b58051957a014655f80518166014605e805180a201565668055853a01560df8055837a01561c18055959601560608055812a01560368055960e015605d805580aa026e052809b87c6026e026809b95ae026e299809b8856026e04d81138186044e0018113807e044e1a88113947e0c6a052c093014b06f4052c349014b0d64052c3e9014b160c052c005014b1174052c2bb1585015656a8055808e01562b58055957a015655f80558166015605e805580a201565668055853a01560df8055837a01561c180559c6e0156565805598ee015605b805598b60156046805580da015604a805587fe015606080558126015607280559bc60156071805581c2015605d80559dde01561848055821a015608980558856015614b8055861e01561c680558612015662680559a3601560ef8055822e01560b980558af60156052805580aa04ee099813b806e04ee0a58ad8822f22fc08bcd6b022f13d408bc5fb022f2b5408bc30f022f0e3408bcce9022f081408bc2a9022f35ec08bc309022f2af408bcacd022f0a7408bce67022f3d0c08bcf71022f004408bc189022f160408bc467022f103c08bc9f9022f36ac08bc96d022f053c08bc419022f14bc08bcf5f022f343c08bcac3022f360c08bc527022f151408bc2d7022f128408bc51d022f093408bcd77022f008408bc52d022f067c08bc5ad022f077408bc50f022f094c08bc209022f096408bc449022f33c408bc553022f152c08bc8f3022f0b7408bc5e303f1044e2d481138c9e044e25781138a66044e0b9811380aa044e01b8558821b0c3c086cacd021b0394086c1bd021b160c086c585021b171c086c5bd021b1704086c533021b119c086c5a9021b0504086c117021b1064086cac3021b187c077c8f30b6d01460de8051870601465658051837e0146072805195ae01460cc8051885601462d480518c9e014625780518226014205ec047036d02ce02380b3957e02ce0df80b3836e02ce04680b3812a) (ReplayFast.packedGroup 6 0x1be0de806f8c9e01be2d4806f829e01be68d806f9bc601be036806f989a01be071806f81c201be583806f9ee201be777806f9ad601be033806f86ca01be03780778bfe01de0b980778abe01de067807784ba01de18b8077887a01de0a18077829601de1908077850601de2288077842601de0e6807785c601de0dc807785b201de03b83fe80332b0c00cc7cb003316a400cca210033140400ccabf00332b3400cc29d0033006404ec96d013b27bc04ec1bb090d006655f8019958600663e580198b5200662738019944200661fc80198032027653b809d93e2121a032c02900cb35ec032c51d00cb14b4032c20900cb019404ec313013b334c04eccd1013b38fc04ec1070139024644080918e4227e2037c06700df0d94037c5a900df193c037c5ff00df05cc037c55f00df033c037c2f100df10f4037c14300df052c037c32100df0c5c037c4510ab9008e0388484800f0a5c003c047000f0154003c265000f378c003c06d000f3134003cabf000f038c003c0e1000f06f4003cad5000f3dc4003ceef000f35ac003c30f000f0ed4003c3c9000f3b7c003c06f000f024c003c08f000f0304003c0b7000f0e0c003cc5b000f31dc003cacb000f38dc003c30b000f0c24003c1f1000f2b34003cac3000f360c003cf5f000f02f4003c4a1000f02a4003c3b9000f36ac003c00700471514011c1df00471f2c011c64f004705ac011c1730047157c011c0dd0047050c011c14b00470c5c011cad9004700dc011c139004701c4011c023012302fc1ba40079a36001e0a7800799d2001e27a80078bf6001e010800784a6001e67880079a16001e23780079ae6001e26380078a52001e1a18007840a001e687800785ae001e6bb80078a1e001e29580078936001e00880078a46001e29380078552001e6bd80078a3a001e29680078412001e2a98007959a001e4dc80079cce001e55e80078502001e0c480078e42001e38b800782d6001e0b98007814a001e06e800782fe001e502800792ee001e00383f280df024403740a98f4e15d2048c30f01232b54048c0470123049c0a0406f808e01be02a806f83e201be561806f81c601be070806f837a01be56b806f8f9601be510806f8c9e01be0378091957a02460308091841602462518091819e024606e8091829602461098091837202462e2809181520246149809187f202465658091891202461848091807a0eb2037c04700df0154037c26500df378c037cad500df06f4037cad700df101c037cdab00df01b4037cabf00df07c4037cd8300df35ac037cd1b00df053c037c02900df35ec037c51d00df14b4037c20900df33a4037cc4d00df2b0c037c4a100df0bec037cc7700df17ec037c20500df343c037c2d700df35dc037c50f00df14ac037c49b00df38bc037c06b00df0084037c25300df33c4037cd0b00df11bc037cd7300df131c037c52900df0d0c037ce2b00df3924037c7cb00df16a4037c64f00df2884037cf5f00df0ed4037cedf00df0c3c037c0e300df0384037cf7100df3bbc037cf4300df08bc037c37700df1404037c50900df1c84037c71700df2b2c037ce3700df0c2c037c30900df390c037cacd00df399c037ce6100df0a74037c24100df0064037c48900df25b4037c9ef00df02ac037c1bb00df116c037c54500df0584037c27500df1504037c15f00df0cac037c5a500df3dd4037c1b900df034c037c4b900df1714037c5ad00df03fc037c5b900df0bcc037c06f012307e4048c091020b08cc082c115020b0fd4082c2ab020b171c082c29b020b04e4082c459020b186c082c2c1020b02a4082c20b0485006656180199442006628080198f9600661368019940200661fc8019879e00662e2801982be00661b68019824a00660dc80198c62006631b801981e60e72007cabd001f0184007c30f001f27e4007c189001f0fb4007c273001f0374007c2f9001f157c007c14b001f0414007cacb001f0c24007c03d001f0064007c317001f2b64007c00f0271041646a81058b460412079c5e70b5102ae67480ab9a3602ae6f180ab80da02ae77780ab9ad602ae2d580ab8c9e02ae2d480ab8f4e02ae39080ab8e2e02ae6d580ab98ee02ae03580ab829e02ae05280ab80c202ae2f380ab807a02ae1f680ab84e602ae06780ab837202ae09c80ab805602ae0a680ab815201c2052c029014b35ec052c51d014b14b4052c209014b3d0c052c0a50157064c055c18b01570964055c5e10ac9001e7338007959a001e7a1800799d2001e0528007800e02ae1a080ab902a02ae22980ab815603ce12180f3849203ce2c58144814b00a4052cd7b014b1474052c52d014b0824052c011014b148c052c527014b0bec052c5fb014b0814052cd0f014b0b5c052cd77014b143c052c52b014b126c052ce2f014b14d4052c021014b094c052ccf1014b342c052c46f014b35cc052c4c7014b14a4052c343014b3d0c052c0a501e70934079c06501e7067c1d240bb861602ee05e8acc80ab011c02acabf00ab015405dcad501771ec405dc1fb0335015602a80bb808e02ee56a80bb824602ee05d80f382da03ce56b80f382f603ce4c180f3957e03ce0f880f383f603ca0bdc06d02f70dfc0bdc067003903ce56680f3937203ce51080f38f9603ce13680f387f203ce08c80f38cbe03ce33180f282db0a5c0b6c05502db)) (q (ReplayFast.packedGroup 6 0xc24053c0cd014f085c053c0a7020b1494082c43b020b01c4082c139020b0afc082c331020b0e64082cad701ff01dc2a040e983e203a656180e9831203a656b80e98bd603a65448646814b05d456b4057801e015e0368057800e015e1c0805781f2015e1858057959a015e4dc80578622015e184805780ae029655f80a5861e029605280e9831203a639080e98e2e03a606e80e9958603a607480ff891203fe09980ff807e03fe01e80ff957a03fe14e80ff817a03fe0b780ff95ae03fe0b0807681d32b0c074c06d01d3001c074c38101d303e4074c4f901d313dc074c56b01d306fc074c09301d30254074cabd01d32b5c074c54101d30d54074c00300ed037600380dd8832037601784f8814b003c052c06d014b001c052c381014b03e4052c30b014b2b34052c9b9014b0c44052c309014b015c052cabf014b0c3c052c9f9014b10e4052cabd014b0a74052c02f014b2b0c052c0bd014b0254052cad7014b0dac052ca21014b1f2c052c003014b29fc1a8402f800e00be20c802f8a2a00be235802f8a0600be0d2802f88be00be123802f871e00be1cb8152801f2afc007cacb001f0294007c1bd001f0384007c0e3001f0e0c007c47b001f2b0c007c02f001f2b34007cacb001f0e0c007c9b9001f03ec007c981001d029656580a5957e029601780a5959a029605280bf959602fe00380bf870202fe07d80bf930202fe55e80bf89f202fe04780bf80c202fe2ef81b881572b2c055c02f01570f8456640a583120f82017c007005f0e04017c43f005f0294017c02f07a902a656580a9957e02a618780a9800e02a603780a9831202a64c080a989f202a605a89f880af02a402bc30f00af061402bc00700af13f402bcacd00af0b7c02bc0a900af039402bc18500af001c02bc1fb00af09e402bc4fd00af2b3402bcabf00af01bc02bc30900af0c4402bc57b00af015c055cac300ab01b402ac00700ab0e0402ac0f900ab10e402ac0bd00ab2af402ac29d00a9015e11d80578212015e0e5805780ae02ae28a840280df001c037c4fd00df2b34037c06f159502a63d380a9957e02a605280a9959a02a618780a985be02a605480ab837a02ae2038ad681531e9c054cabf01530294054cacd015302a4055cacb01570c24055c311015702ac05fc7bd017f0ef405fcad7017f297c05fc647017f03a41364055812a015656b80559442015205ec1b7017b05d456b40ab80da02ae00380ab870202ae07c80ab958602ae0f880ab95ae02ae3e180ab94be02ae14f80ab880e02ae0c480ab895e02ae00980ab887202ae55e80ab853a02ae05580bd812a02f600180bd81d602f621980bd87ee02f64f780bd89f202f60df80bd8a4a02f60e280bd839e02f621d80bd886a078a055c1f1015713dc055c0cd01570094055c04908bd02a655f80a9815202ae0f880ab958602ae1bb8ad681531e9c054cabf01530294054cacd01530f84054c189015301bc054c2c901530b2c099406f800e01be4c0806f81f601ba052c007014b0e04052c30b014b10fc052cacb014b2604052c5ff014b13e4052c2ff013b004c292406f89f20baa02ac00301d5011e17a8296800f011c003c00700ab07ec5624007808e001e02a800784ca001e56a8007800e01be3d8806f83362afa003c047000f0154003c265000f06f4003cad7000f01bc00340778f9601de51081f280df1c7c037c5a900df1f2c037c1f11585001e14b8007808e001e02a800784ca001e6f1800795aa001e0de800795ae001e20380079b56001e6b580078022001e68d8007829e001e01480079af6001e29780078a4e001e003806f816e01be62d806f89ea01be63b806f8bf601be036806f957e01be1c1806f9c6e01be565806f811a01be04a806f87fe01be060806f989a01be071806f81c201be7b8806f9dde01be674806f83e201be102806f958601be6c1806f9ebe01be687806f894201be3e5806f8a3a01be16b806f804201be327806f8a5a01be6bb806f84a601be0b9806f841201be287806f99e201be0a1806f829601be2a9806f8a5601be685806f854e01be24d806f88de01be716806f9c5201be6b9806f9c8e01be721806f898e01be000806f9cc201be294806f868601be712806f9c7e01be1898282800f011c003c055000f0994003c00700df1c7c037c1bd00df16a4037c1f100df2b0c037c7cb15ad01960b5806582e6019605f84a8800f0a5c003c047000f0154003c265000f378c003cad5000f06f4003c06d000f2afc003c1f1000f2b0c003c0a9000f36ac003cd83000f35ac003cd1b000f053c003c029000f35ec003c51d000f14b4003c209000f0044003c523000f149c003cce9000f3134003c4a1000f0bec003c06b000f0084003c2c3000f0814003cd0f000f0b5c003cd77000f143c003c52b000f126c003ce2f000f14d4003cad7000f31dc003c253000f33c4003cd0b000f11bc003cd73000f131c003c529000f0d0c003ce2b000f3924003c001000f1f2c003c64f000f16a4003cf5f000f001c032c0e300cb0384032cb0700cb3dc4032ceef00cb0ddc032c50900cb1c84032c71700cb2b2c032ce3700cb390c032ce6100cb01bc032cacd00cb399c032c01900cb2af4032c06100cb09cc032c03d00cb0974032c14b00cb005c032c28300cb0a14032c3ff00c901be14b806f9c6e01be565806f98ee) (ReplayFast.packedGroup 6 0x662358019800a00661c08019958600660078019883e006621a8019896200660588019881a193a006c00d003307c400ccac3003305d456b400d80da0036003800d957e003627c800d930600362e2800d86ae00361fb800d896e0036235800d88d20036002800d870200361f7800d9596003607c800d801a00660d48019814a00665618019801e006620f8019886a006607e801983ca006601d8019896200660b180ca801f001c007c0130061003623e800d817a2b0a002c005001b2b14006c0e50bd90016002800d800e0036006800f8e3e003e4c1800f8602003e54483f2801b0014006c00f001b003400cc1f100332b0c00cc983003309b456b400d80da0036003800d801a006655f801981de00664c1801987e6006627c801989ee0066503801994f2006604680c8801b2b2c006c981001b015c55f4005801e00160368005800e00161c080058152001655f8005801a00160de800581ca0016020800583e20016561800584fe00165668005803200160498005811e001614380058b0a001655e8005807e0016086800580aa00162448005800a012e1f4804b8692012e1f1804b80fa0b4200cc00d003306f400cc041003307c400ccac30033012c00cc0e5003306e400cc01901572af4055c0f301571f2c56b4019801a00660208019800e00660de801983e20066561801984fe0066566801981ca00664dc801980322b5a02cc52500b308540b84055853a161a025c041009707c4025cac3009705d456b4041801a01060de804181520106020804b837e012e0db804b8126012e060804b8b0a012e01f804b8a660132020c00d0083001c020c5150083140c020c027008311ec020cac3008305d456b4027837a009e0608027816e009e0d4802782d6009e2c080278c9e009e2068228801b01b4006c0a9001b2afc006c00f001b001c006c381001b0f74006c07b001b0154006c1fb001b0614006c0f7001b09e4006c57b001b2b34006c00d004f15ac013c1bf004f06dc013cabd004f072c013c3e9004f0a74013cac3004f2b5c013c39101fd003602a800d83f60036003800d830a003613c800d815200362bd800d80b20036036800d801e00361c0800d87ba0036025800d81de003603d800d8a2a003627c800d82e200360b5800d84b60036013800d80be0036006804195b201061c5804187d2010602081f680ab02a402ac00f00ab03bc02ac06d00ab001c02ac38100ab0f7402ac055015707c4055cac301572b5c055ca2101571f2c055c6470157281c055ca790157000c1a8405580da0156003805587020156007805580f601561ee8055957e015602a80ab8ad602ae0df80ab836e02ae55e80ab87d202ae56b80ab800a02ae04480ab8a4a02ae21f80ab959a02ae14e85c880ab01b402ac00700ab0e0402ac00f00ab01ec02ac3dd00ab02a402acabf00ab145402ac46900ab0154055c0ab016b2b0c05240ab88fa02ae30980ab87d202ae0c380ab8716037202ac00700ab02ac02acacd00ab13e402ac0c300ab02d402ac0551585030e1f480c395ae030e1c880c38f86030e52f80c3853e030e4f78432816b02140c840ab80da02ae1c0848e81532b2c054c98101532afc054c057015307c4054c5a301532b0c054ca2115ad015e003805789f2015e56580578702015e27b80578ad6015e1c18057957a015e00980578a4a015e20a8057887e088a007c007001f0e04007c00f00af039402bc1fb00af061402bc057015309e4054c5d1015302a4055c40d01572b5c055cac3015705d4055ca2101570444055c1bf0157182c055c207015710ec292400f801e02ae05d80ab801e02ae55f80ab8e3e02aa02bc00700af260c02bc4f900af0c3c02bc0b50719003e003800f8702003e00780578612015e188805780ae030e0de80c381c2030e07480c383e2030e56180c3820a030e08880c3820e030e06181098126042606081098b0a04262af810982d604260b98109807e042618b81228187015c061c00f018703a4061c1f101872b0c061c1090187001c061c10701870e04061c30901870c44061c0e101870414061c1110187043c061c3170187030c0a0cabd02830fb40a0c273028300f4091c43b0247052c1d640c3800e030e18780c3957e030e00780c38616030e56680c39372030e02b80c3837a030e07480c383e2030e56180c3820a030e0dc80c38212030e14e80c3821a030e4f780c395ae030e0cc80c39586030e51080c38f96030e061812389ce048e1b0845a821b0fcc086c27d021b2a242d54109837a042607a85a8820f06f4083c64f01e904160ba8ad681d30384074c30b01d32b34074c9b901d30c44074c30901d32afc074c0e9020b2b0c082c105020f06dc083c56b020f024c083c0c1020f2af4083c29d021904160ba8ad681d3001c074c41901d31454074c4f901d3069422f405780da015e00780578616015e5668057800e015e55f80578702015e07c805780ae03a60f880e9958603a60748105814a04160828107812a041e0478107957a041e56b8107853a041e510810784da041e3e581078006041e1a881078a02041e4b681ba820b001c082c30b020b2b34082cabf020b0e04082c1b9020b177c082c05d020b0184082cabd020b0a74053c007014f06e4053c10f014f01b4053c381014f0444053c317014f2b0c053c0f9014f2cc4053c311014f)))) (q (q (q (ReplayFast.packedGroup 6 0x36072800d958a0036006803187c600c60de80318b5200c620680318c0e00c646a8031959600c62e2803188d200c62358031809a00c61fc803195ae00c61148031845600c61fb8031944200c65558031817200c60738031958600c601c8031821600c6027857880130024018c06d00630014018c3590063001c018c38100630f64018c30f006304fc4fc4009958a00260038009801200c606a8031958a00c62d4803180262afa004c009006301b4018c00500630d64018c00700630e04018c3d9001b0c3c006c121001b27e4006ca8b083d0026562800980da0026002800986b200260038009870200261ef80098012003604a800d957e003656b800d8bd600361b5800d851e003617f800d881a00363e1800d885600360098178801311f4004cac300130dac56b4005800a0026562800981ca17b2002c00d000b0394002c1bd000b001c002c009000b0014018c38100631c6c007c2ff001f16a4007c7b1001f03541b3400d800a003638d800d80120036003800d957e0036006800f95ae003e002800f8702003e0078031808200c60fd8031837e00c6215803180aa00c60258031829200c61b3803187fa00c61a88031944200c2025c00d00970024025cabf0097003c025c05500972b5c025c00500970104025c1fb009706fc025c08f00972af4025c06d009726ec025c04b00af2b0c02bc54100af01dc02bc29d00af2b3402bc4c900af019c1dd4055872201561cc83e8809707ec20c40418576010656180418f9601061b580418b5201063d88148801f0014007c06d001f001c007c381001f0f74007c0f9001f2b2c007c383001f0ccc0a4400d80120036003800d81e20036561800d836e00360fd800d8372003655f800d800a0036036800d87020036007800d95ae0036323800d94420036215800d8a8200362dd800d801a01061a880418c2a01065b1804186a601062738041940e0522007cac3001f03e4007cacb001f0ddc56b400d83f600362f5800d8b520036544814880130024006c007001b260c27c4009801a00260d780098012003e562800f830a1022004c00700132b5c004c42700130034004c1a9001306bc004c093001311a4004c17500132b0c004c009001f06f4007c0e5001f02dc007c585001f00fc007c41d001f04dc007c607001f16a4007c0fd001f103406f4009801e00262e28009800e002656b800986ae00261fb800982ea00265618009884e00260068009835200260d78009811a0026049800988d600260028009801201062c28041807e010609980418082012e12f804b8146012e03f804b8142012e3d281ea80830014020c71b00830064020c09900830adc2d440098b8a0026003800987aa0026565800995ae00262c4800992ee002600280098e360026007800982ea00265618009852200260068009811e002655e8009957e00262358009835200260d7800988d200261c080098026002621080098082002602280098012012e1d3804b809601563fa805585c201561a6805581da0156218870880972b0c025cad700970e04025c019009705e4025c33500971ec404f4041830a010656180418e36010656b80418702010600c804182f2010619a80418f6201060b3841e80331e941ca400f800e003e2e2800f80da003e1c0800f81f2003e1ea8aca801b2b5c006c175001b11ec5614005800e00160068005837a00160728005958a0016002800f8702003e007801986ce00661fe80198032010607a80418b520106020804b93de0f9a020cad70083003c020c00700830e04020c00500830034020c0e500832b14020c1bd00830d9c020c01904d900ee06a864e801f001c007c03b001f2604007c00d001f0394007cac5001f2afc007c005001f260c007c041001f003c025c17515ad01060de804181ca010656280418082012e234804b9596012e1c0804b883e012e21a804b808a012e561804b82ea2b5a020c38100831604020c64f00830354020c40d0083107c020c159008308ac020c42b15ad00ee27c8006801b01b4006c007001b0e04006c00d007701ec01dc3dd0077001401dc03b00830d9c020c08900830fa4020c46d00832b34020c5ed008303c4020cabf00832b0c020c013008303d4020c64f008302fc020c0ef095900ee2f6803b80aa00ee003803b80760106020804b9302012e565804b9306012e002804a80ab2afc02ac00f00ab05d456b404b88d2012e1c0804b883e012e21a804b808a012e56180a4808b07c409e404189f2001a01dc06d0077001c01dc3810077003401dc07b00770f7401dc187007700ec020c98100832b2c020c041008b0fa4022c0a5008b0e3c022c38b008b2b0c022c45f008b017400e404195ae01060ba804188fa2b0a01dc4f9000d0036006803b958a00ee07285ec801b001c006c381001b0014006c00d00772afc01dc14900770d9c01dc019007703d401dc3fd007700ec020c1fb008316a4022403b800e00ee1c0803b800a00ee006803b86f200ee106803b861e00ee1c6803b957e00ee0a4803b86ce00ee00c803b81ea00ee327803b886a00ee21d803b80de00ee26c860a803300c4003400d801a00660f88019958600660ba8ad6801b001c006c00d003313e400cc983003306f400cc019007705d456b4019957e006600380198b8a006625b801988d200661f78019959600661ab801987ee) (ReplayFast.packedGroup 6 0x27bc006c00d008f0154023c1af008f06a4023cad7008f113c023c5a7008f2dbc023c40d008f1f2c0bc400d80120036005800d93de0036036800d800a00361ac800d800e00361c0800d87be0036235800d957e0036464800d9486003656b800d800600362d3800d8f9617f2005c06d0017001c005c38100170014005c35900170024005cb7500172b2c005c56300172b34005c3930017399c005c3d900170c3c005c3df001711a4005cabf001725dc005cf4300173d7c005ca430017119c005c00d00173dcc005c41f001710d4005c0590017024c005c08f001706bc005cad70017011c005c03500172774005c21b001713a4005c1fd0017002c037c7cb00df01bc09d407b824a01ee097815e80df260c037c48900df0114037c0fd00df058c037c36f00df0ae4037c0cb00df1044037c09700df124c1f4400b800a002e004800b96ea002e565800b8066002e16d800b989a002e003800b88d6002e036800b811a002e1ff800b835e002e6b5800b9a36002e234800b829e002e014800b9af6002e008800b9306002e674800b88a6002e133800b9a1e002e16b800b9aee002e28f800b85ce002e55f800b9192002e71b800b8912002e777800b9586002e6c2800b808a002e07e800b8546002e287800b830a002e1b7800b849e002e172800b9bc6002e15c800b8586002e005806f841201be208806f99b601be2a8806f892601be678806f87d201be056806f810e01be1e185d880b3001c02cc06d00b30e0402cc00d00b3107c02cc43500b3001402cc35900b3002402ccb7500b32b2c02cc56300b32b3402cc39300b30f6402cc30f00b3260c02cc46900b32afc02cc97700b3290c02ccad700b300d402cc05700b32b0c02cc7cb00b30db402cc12500b3057c02cc63500b318c402cc63700b316a402cc39d00b300f412d4057808a015e0b183d2801b01b4006c007001b0e04006c005001b0d64006c009001b2dd4006cacb001b158c006cacd001b0e4c006c3d9001b0c44006c3df001b016c006c30f001b11ac006cabf001b2324006c977001b290c006c04f001b0154006c1af001b2b5c006c0eb001b00bc006c00d0069013e036804f800e013e1c0804f800a013e1ac804f8012013e5ba804f9596013e2b1804f959a013e1c9804f87b2013e187804f87be013e55f804f9192013e4bb804f95ae013e001804f806a013e23e800d9586003603b800d8f96057a004c009001b0624006c06d001b0014006c359001b001c006c381001b0034027c04f00af015c02cc3fd00b32b5c02cc05900df2b14037c40900df0394037c1ef00df0f7c037c27100df2b0c037c05500df08fc26a405995ae0166003805987fa01660028059957e016646a8059959601664648059811e016655e8059812601660c480598e36016638f80598e2e016639080598026016627e805986ba016602c806f818201be0b5806f82e601be106806f887601be022806f958601be07a806f87ce01be510806f93e201be1a8806f82c201be2d2806f87ea01be080806f807e01be09c806f882e0c8202ccad700b3001c02cc3fd00b3001402ccabf00b3235402ccacb00b301b402cc35900b30e0402cc3d900b30f7c02cc05500b30164037cac300df03d426a405983e201660638059808a016618b8059887601661cd8059857e04ca02bc00900af062402bc05700b32b1402cc1fb0811015e56b8057809e015e0368057800e015e1c080578a4a015e106805786ce015e0028057801a015e55f805791aa015e56580578012015e0c4805786b2015e38f8057887e015e21d8057886a015e02280579586015e51080578f96015e305805783f6015e26e80578b76015e08c805786a2015e0de805780aa0f7a027c007009f0034027c009009f0624027c1af009f1024027c71b009f1714027c005009f2afc027c3f9009f2354027cacb009f1c7c027c57b009f11a4027cad7009f2884027cac3009f04f4027c10b009f10d4191404d844e2a6a006c009001b0624006c00d009b2b14026c1fb08110036004800d83120036002800d800e00361c0800d8e36003638b800d8e42003627e800d801a01360dc804d81e2013655f804d95860136464804d809a013e1fe804f81ea013e02c804f842a013e56b804f87ce013e106804f8946013e510804f8a82013e4f8804f957a013e0b08350809b0024026c71f009b1c6c026c007009b0034026c0f1009b2b0c026cabf009b06dc026c1fb009b0624026c4fd009b2b34026c381009b0d9c026c393009b0104026c1bd009b2b5c026c11909b9012e17d804b8042012e161804b99b6012e678804b9a16012e237804b9ae6012e263804b8a52012e1a1804b9c4a012e71f804b9cae012e262804b8aaa012e260804b83f2012e119804b849202ca011c71f00471c6c011c18900470be4011c2730047052c011404180da01060038041870201060028041957e01061b3804191aa01065658041919201060788041837201061ac804187b201062ef804180ba029a018c1950063051c018c64b0abd00362e2800d87f2003623e800d958600365108ad680130024006c0e5001b2b14006c1bd001b16a4006c00d006303d4018cac300630634201400d80120036072800d958a00360de800d8b520036003800d81aa0036036800d800a00361ac800d800e00361c0800d8012003655f800d8602)) (q (ReplayFast.packedGroup 6 0x4c007c00f00470394011c0d50b51003e561800f801a003e004800f9306003e0f8800f800e003e002800f96ea003e565800f957e003e010800f8026003e000800f8702003e201800f8076003e0078023838a09e2006c007001b0014006c009001b2dd4006cacb001b260c006cabf001b0084006c013001b0004006c381001b0044006c00d004710ec1bc40218002008600280218012008655f8021919200864bb802192da00860038021870200861b380218042008e56180238046009e4f7802795ae009e1f380278f9606ea011c023004f06f4013c021004f2b0c013c0e5004f16a4013c7cb15ad008e01080239586008e000802380da008e00380238702008e2928023841a008e1b38023800a008e0048023957e008e464802392ee008e1ac802387b2008e1ef8023861e008e01180278e36009e0b48027804e0f4a011c06d00470014011c3590047001c011c38100470f7c011c02100472b0c011c00100470024011c9830047290c011c02300530624014c9ef00530104014c05500532b5c014c7cb0b4d008e0368023800a008e1ac8023800e008e1c0802387b2008e187802387be008e01080239586008e00080238a4a008e106802386ce008e0048023957e008e464802392ee008e011802780aa009e56b802780ee009e3e5802782be00d2011c0010047001c011c38100471494011c0090047260c011c0410047058c1e9402180020bba006c06d001b0014006c009001b2dd4006cacb001b0d64006c007001b0e04006c3d9001b0c44006c3df001b016c006c1f1001b0004006ca43001b00bc006c1b7001b0154006c0eb15ad000600280018012000655f8001949200060038001800200361fe800d80260036006802181ca0086010802381ea008e2d481a280430034010c0e50043001c010c00100430014010c00900432dd4010cacb0043260c010cabf0043004c010c46900432b0c010c01100431c6c010c0d50b51004601d801186ba0112006c007001b0004006c4ff001b140c006c06d001b0014006c009001b0ff4006c46b001b11a4006ca43001b0d64006c381001b0f7c006c371001b0034008c0f50023118c008c39906a10036561800d801200364c1800d800a0036003800d96ea0036565800d957e0036009800d807600362718044801707ec005c25b001709e4005c037065d0006003800188d60006234800187020006000800b8e36002e005800d837a0036072800d8c0e003604c800d8b52003620f800d881a003600680118f962b5a006cac3001b07c4006c18d0589002e006800b80da002e002800b86b2002e004800b96ea002e565800b8ac6002e566800b8002002e38d800b800e002e1c0800b8842002e1ec800b88ce002e187800b88d6002e55f800b92ee002e521800b801600460088021812600860478021957a008656b8021823a008620280218f9601ea008c00700230e04008c71b0023013c008c41f002305a41e9400b8012002e4c1800b801a002e000800b8e36002e003800b88d2002e002800b96ea002e565800b801600460088021800e00860368021800a00861ac8021870200861ef802180120086521802180aa008656b80218f9600861a880218b1e00861b58021830a1742006c009001b260c006cac3001b07c4006c06d001b0014006c359001b001c006c381001b0f7c006c001001b1c6c006c46b001b11a4006cb75001b2b2c006cabf001b2324006ca43001b2b5c006c003001b002c006c1a9001b0034010c41f002310d4008c1670089003656b800d95860036075800d8f62003619a81788017001c005c0090017260c005c00500170e04005c00100171c6c005c46b001711a4005cb7500172b2c005c04f0017107c005c43500ad00060048001800e0006234800192ee00060058001801a00060138001958600061e0800180da0006002800196ea00065658001957e000625080019b0600064f7800181ca00060de800188d60006464800192da0006521800186b200061c0800195ae00061f38001876200063e5800189ce00061a280018b4e00060dd80018b1e000622e8001800600067b98001886a0006196800187c600063c38001861200060028001801200065ba80019c6e0006036800181ca00066f180019ad6000668d8001829e000601480019af6000600880018a3a000617380018a4e00064c1800199d2000613380019a1e000616b80019aee0006287800185ca000610480018aa60006626800185f6000600380018312000627e80019cce0006566800193de000679c800181c6000607080019596000655f8001917e000646480019e8600067af80018912000677780019b560006018800180d6000601180018a5600060fe80018042000624d80018066000616180019c5e000671480018096000666d80019c8e000672180018a8e000667880018002011e73080479a16011e120804788de011e6b98047898e011e29480478686011e71280479c7e011e72e80478626011e0318482804f0624013c009004f260c013c007004f11a4013c005004f2dd4013cacb004f0114013c435004f009c23d400d80160036072800d837a0036303800d8b520036206800d95ae00363e5800d88560036561800d8452003605b847a8017001c005c46b00170014005c0090017290c005c06d00170d64005c38100170f7c005c00b001b) (ReplayFast.packedGroup 6 0x3e21d800f808a003e561800f8b72003e27e800f959a003e07c800f802a003e54d800f801e005e1ac80179192005e1ec80178966005e18480178622005e0138017957a005e0308017807a005e251801781a2005e00b8029805600a60248029857a0eb2013cacd004f2b4c013c151004f1124013c1ed004f05f4013c1f9004f00a4013c72d004f25b4107400f8002003e569800f9412003e3238ad6800f002c003c023000f2b2c003c02f000f0034003cabf000f00c4003c037000f00cc003cad3000f0004003c7af000f0ca4003c3fd000f2824003c59b000f10b4003c177000f03e4003c015000f123c003cacd000f23f4003c0cd000f10e4003c3d3000f0094003c049000f2af4003c05f000f0574003c151000f1144003c3d9000f12cc003c027000f0c24003c00f000f22fc003c1f9000f00a4003c047000f1224003ca43000f117c003cac3000f0ce4003c0070077103401dc7bd007700fc01dc22b0077069c099400f8002003e3d7800f801e09ea01bc033006f000401bc7af006f2b4c01bca09006f005401bc667006f020c01bc8cf006f0c3401bc489006f0d5c01bc1e1006f096c01bcac3006f0a8401bc76d0b05008e55f80238002008e569802394120fba005c00d00172afc005c02f001700c4005c03300170004005c7af00172b4c005ca090017082c005c16b00172af4005c0690017019c005c05d0017017c005cacd001700dc005c03b001703e4005c0cd00170124005c04100170d64005c3d900170c24005c00b00471494011c09d00471384011c5ab004703d4011cac3004707c429d400b957e002e569800b801a002e017800b8062002e019800b8416002e55e800b8002002e3d7800b9412002e0b5800b80ce002e566800b853a002e011800b91e6002e034800b80ba002e02f800b806e002e01d800b819a002e07c800b8082002e45f800b83f2002e1ac800b87b2002e184800b8966002e024800b82a2002e00a800b8652002e014800b88be002e005804b81362b5a014c3f900532804014c1db0053074c014c4ed005300a40ff40478e42011e38b804795a6011e32f80478fda011e31e8047808e012e521804b88be0ce2023cad3008f2af4023c151008f0fe4023ca01008f076c023c1d3008f13b4023c457073901065668041800201065698041941201063d78041804601064798041853a010613d8041801e01061948041813a010610c804182262b0a007c001001f2b4c007ca09001f0a44007c357001f03e4007c049001f2b34007c29d001f0054007c451001f0f64007c4b3001f0c24007c45f001f2b0c007c00f00831174020c761008309dc020c4ed0083164c020c1ed0b29008e011859a8077000401dc7af0077102c01dc1550047008c54d403795a600de55e803781f62b32019cad300670624019c00100671ebc019c18500671414019ca0900670fbc019cacb00671844019c3d30067058c019c09d00670ca4019c02700670d64019cad300670624019c00100671ebc019c18500672824019c3ab15ad00c62848031800200c63d780318c2200c64dc8031959a00c603383be805f2b4c017c001005f1ebc017ca0909a500a639b876080470ff4292402195a6008608f8021930600861ec802186b20fca007ca29001f1cb40fc400d801a003e000800f95a6003e0d9800f8002003e0c2800f867609e2006c021001b2b4c006c001001b06cc006c00f001b0034011c04300472824011cac50047008c014cacb005303e4014c029005f00bc018c359006301cc018c349006312dc018c35700630004018cabf00630054018c18900632824018c71f00631424018c133006305dc018c59b006300fc018c277006314c4018c0850063056c018cacd006307dc018c8fd093d00be569802f805200be0c4802f81f200be000802f958a00be0d9802f808600be504802f87b200be184802f817600be188802f8af600be55f802f819a00be012802f809200be081802f81362b5a014c0f900530004014c1b300530034014c0430053009c014c08508f1009e07c80278002009e504802787b2009e2b18027861e009e18480278622009e5668027881e009e12580279372009e55f802788ce009e4fc8027819a009e21c8027804a009e00a80278392009e0ed80278092009e55e802783fe009e276802788be0682011cad300470004011ca0900470fbc55f40218002008656980218366008600680219412134a008c07f00230da456b400f8002003e569800f8366003e006800f8086003e504800f8816003e2cd800f801e004656980118002004650480118366004600684d2801f1424007c50b001f055c1e9400d8f5e00362e58ac4801303d42d4400180022b4a003cabf000f1854003c60107e900161ec8005861e001601a8ad680030004002cac5000b03942f64001800a00060048001949200060038001957e0006010800187fa00060098001801a000607a80018002003e072800f8b52068a000c00700030084000c00d000303d4000c06d00030014000c00900030ff4000c001001f290c007c359001f0e04007c3df001f085c007c05506a10036003800d800a0036004800d96ea0036565800d9306003655f800d80420036009800d80020036561800d83e20036007800d8312003638d800d80220036006802388760ac2007c007001f2afc007c021001f))) (q (q (ReplayFast.packedGroup 6 0x865668021957e008638f802195a600864c1802180720086569802193060086000802195860086001802195aa00861c080218042008e3f5802395ae008e26e8023860a0a62010c71f00432b54010c009004306cc25f401f8002007e2668ad68013004c004401983e2006656180198006006656a80198702006655f80198e3e00661808019801e0066009801981ea200a005c069001714dc005c00b00332af400cc8150033170c00cc1170da90046001801195aa00461c08011883e004600980118c1a2b5a007cad3001f260c007c4bf001f107c007c5c5001f0484010400d930e1732005c47f1579000e00680038002000e001800b8f5e002e20d800b8f862b5a001c00b00050036000800d8f5e0036006800f841a003e4dc800f959a003e00780118bfe0c02007c00b00050036000800d801a003e5048ad2801b002c006c001001b1ebc006c011001b0914006c261001b106c006c4d7001b0394006c00d001f2afc007c3ef001f2b2c007c00f15ad005e5658017807a005e169801780ca0b3a007c1bd001f002c007c001001f1ebc007c387001f10ac007c00f158500460058002801f07c4007c1c7001f15ec007c5a1001f042c007c54f0be50036000800d8356003605b800d81820036114800d82d600361fe800d8a0e0c9a005c00100171ebc005cad300172824005c4d300171c6c005c3010017002c006c00d001f0f4c007c001001f1a74007c06115790036000800d8016003634e800d811e2af2005c00d0017002c007cad3001f0004007c33b001f1ebc007ca09001f134c007c0e5001f0f4c007c165001f07ec13c400d80160036569800d8002003619d800d81ca00364dd800d957e00360d8800d802e09e2005c71b0017002c006c01915ad002e000800b801600361d08abe80172b5c005c00100171ebc005cad300172824005c4d300171c6c005c28f00171034005c00b001b0c0c006c2ff001b26ec006c42b001b0f4c006c069001b17e4006c22b001b0ff4006c01f0651002e38d800b95a6002e000800b851e002e206800b8606002e55f800b8356002e046800b8362002e04a800b87de002e0cd800b9596002e2d9800b802203e2003c337158500160c489f8800717b4001c00f00072afc001cad300070004001c7af0007001c001ca0900070fbc001cacb0007002c001c01700070034001c023000703e4001c02500070d64001c56f00072324001c8bf00072b34001cad300070f64001c30f0007009c001c0010007024c001c0950007023c001c1b100071d24001cabd00072b5c001c0510007000c002c029000b1224002ca43000b04cc002c03f000b0014015c39d005727bc015c13100570454015c44f0057136c069402995a600a63d78029941200a61fc8029940200a61e78029953a00a639b804c804f0004013c7af004f024c013ca09004f1d84013c095004f023c013cabd004f2b5c013c6a3004f1a44013c3cf004f000c013c0d3004f2804013ca5b004f290c2274025957e0096569802580020096504802587de00965658025800e00963d78025801600960078025802e009600680258046009613d802586ae00961488025891200964bb802587ee009607c80258002009650480258f5e00960498025812a00960478025836200960d58025957a0096099802595ae009601f80259442009613b8025958600962478025959a009614e8025800600962ed802583ce00962068025804a009e0ff802789da009e1d98760804b2b5c012c9cd01b1008e56980239412008e1f780239596008e33380238106008e4678023861a008e2448023836204ca005cad300170004005ca0900170fbc005cacb00171ebc005c4d30015005e00080178f5e005e56980178312005e504801787de005e5658017830a005e3088017805e005e2828017891e005e5668017802e008e4bb8023804600961ac80258c7a00960128005812600160008005811e00163a4800587660012012c093004b0004012c761004b023c012c0750009008e56980238002008e0c48023830a008e01780238f5e008e28280239412008e1f780239596008e07c802395a6008e0c480238002008e3d78023851e008e31980239412008e04a8023811a008e0d880238356008e56b802386d6008e1d58023853e008e03f80238b660ca200bc27b002f27e400bc3590965003e55f800f95a6003e000800f8f5e003e504800f87de003e4dc800f9596003e566800f8ade003e13d800f93e6003e017800f8a12003e0c2800f8a0a123a006c33d001b0314006c59b001b14640b540078bda001e000800795a6001e5048007957e001e0178007800e00362e9800d9596002e569800b81760082003c00d000f2afc003c02f000f00c4003c033000f0004003cad3000f2824003c00b000f008c003cacb000f00dc003c0f9000f001c007c4fd001f10d4007c507001f10ec007cacd001f0114007cac3001f003c00bc8f3002f29f400bc0cd002f0f4c00bc025002f012400bc05f002f057400bc017004f0d64013c3d9004f0c24013c071004f15ec013c1a7004f009c014ca4300530ce4014c40d0101009e09081a2802f011400bcac3002f2b4c00bca09002f191c56b400f957e003e005800f8046003e565800f801a003e017800f8062003e01b800f800e003e000800f95a6003e504800f8f5e003e019800f886a) (ReplayFast.packedGroup 6 0x199c002cad3000b233c002c00500170c64005c01500170ee4005c0f5001713c4005c00b001f00fc007c1ad001f0614007c43f001f2b34007c87f001f15f4007c93d001f003c008ca0f00230ad4008c5670023130c008cabd00232b2c008c06100230a2c008c1730023006c008c0110027014c18b4011826600462f28ad6801f04b456b40098012003e001800f95aa003e006800f800a003e07a800f8002003e55f800f800e003e00a800f95a6003e278800f8016003e01f800f919e003e1c0800f87ca003e1c2800f896e003e0c2800f801e004656b8011944200462f2801194b2004609a801193de00464f6801193d200464bb8011867e00d2004c00b00130034004c1f50013000c004c00100132afc004c00700130054004cad3001313c4004c03f0013233c004c3e5001312dc004400d8002003655f800d800e0036333800d95a60036467800d800a003618c800d81ea00361fe800d8b520036007800d95ae0036510800d86a20036096800d941e00364f78a58800b0004002c003000b2b54002cabf000b001c002cad3000b138c002cac3000b0054002c4f1000b00fc002c00d000b0834002c43b000b10fc002c0fd000b2b34002c87f000b0044002c005002707c41b740118006004656a8011801a004621d80118002004655f8011800e0046569801189c600465618011802a004600580118cce00460098011891200461f580118022005e0f88ac280270004009cabf0027001c009cac300270054009c4f1002700fc0f0400d80020036001800d95aa003602183e480170004005cabf0017001c005cad30017233c005c00300172b54005c38100171c7c005c98300170fcc005c3eb070900260c28132800f0004003c003000f2b54003c043000f0004003c017000f000c003cad5000f0e04003cad3000f2afc003c015000f002c003c367000f0de4003c0f5000f0ff4003c013000f1394003c64f000f0ee4003cad7000f2884003c351000f0024003c0e5000f1fcc003c00d000f1894003cacb000f03e4003c399000f245c003c0070033087c23140098002002600b8009957e002600580098006002656a8009870200261b3800987fa002600480198eb2068a00bc00b002f2afc00bc01700332b4c00cc0010033000c00ccad500330e0400cc6110033010c00cc4bf003303d400cc3fd0033139400cc5ab0033106c00ccad70033288400cc1fb00330d4400cc2790033081c00cc1c300330e0c00cc3e900332b2c00cc39901f1005e00080178006005e56a8017957e005e02180178702005e00984be8017000c005cad500170004005c04300172b0c005c00300172b54005c38100172afc005c36700170de4005c013001710ec005c435001703f4005cad700171394005c00b002f062400bc64f002f144c00bc01700332b0c00cc42b00330d6c00cc34707d1005e0f88ac280170004005c00300172b54005c38100170d9c005c3790017002c00bcac3002f2afc00bc013002f2b4c00bc015002f005c00cc435003310ec00cc13d0033004400cc6251595005e0f88ac2802303f4008cabf002304f4008c3af002318fc565400f87fa1242006c0e50ba1002e005800d8006003656a800d80020036021837c8017002c006c003001b2b54006c381001b0004006c043097d002e000800b8006002e56a800b8086002e000800b957e002e001800b95aa002e009800b89ca002e00a800b95a6002e200800b9596002e566800b801a002e0c4800b9306002e271800b801e002e01c800b95ae002e4e6800b80160046008801793a6005e1c0801786f2005e21d80178242005e1ec801784d2005e0708017805a005e2d480178012005e20680179556005e56180178aee005e0ff80178256005e08d80178252005e09380178306005e10d801785a2005e0fe801781ae005e0e6801783d2005e0578017833a005e03c80ce80230004008c35900230d24008c34f00231144008c307002307dc008c08b019d003e000800f95ae003e569800f9306003e0c4800f899a00e2006c001001b000c006cad5001b0e04006c00d001f010c25f400d957e0036566800d80320036569800d9306003638f800d80720036006800f8b8a003e00883f8801b0004006cabf001b0054006cacd001b1c7c006cad3001b260c006c003001b2b54006c019001b003c006c7ad001b003400bc381002f005c00ec013003b100400ecacb003b00e400ecad7003b273400ec00b003b0de400ec43b003b105c30240178002005e001801795aa005e56980179306005e38f801789de005e2218017899a2b5a006c003001b2b54006c001001b010c00640118006004656a801187fa004627f801195ae004600880179552005e0728017847209e2006c003001b2b54006cabf001b0004006c71f001b2b4c006cacd001b0064006c00f001b1eb4006c01f001b260c006c381001b0054006c4bf001b0de4006c039001b004c006c20d001b003400bc121002f2b5c00bc091002f273400bc9db002f276400bc00b002f007400bc0e1002f039400bc0e3002f16a400bc201002f2aac00bc577002f168c00bc3cf002f0d6400bc01700432af4010c5c308c9007e569801f9306007e000801f89de007e00f8442801f000c007cad5001f1c7c007c381001f0c04007c71f001f2b54007c00f0043004c010c57f05fd006600c802183e2)) (q (ReplayFast.packedGroup 1 0xe56280018002000e00280038006001e56a80078702001e0218366800b0024002c0db000b000c002cad5000b0034002c001000b2afc002c007000b) (ReplayFast.packedGroup 0 0x2b04000c00300030394000c0010bd9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002000000000000010000001000000141010002000000001820221001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000000000000010000001000000141010002000000001820221001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002000000000000010000001000000141010002000000001820221001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 36, 41, 45, 53, 59, 60, 97, 112, 120, 126, 128, 156, 184, 241, 256] 0x10002000000000000010000001000000141010002000000001820221001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j1.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
