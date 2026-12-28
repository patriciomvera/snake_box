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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c16ec2a305bb0aec16ec2c505bb326416ecc6d05bb31bc16ecc5b05bb315416ecc4305bb0b6c16ecbe505bb2fdc16ecc0705bb305c16ecc2705bb307c16ec0b715810b6e62d82db99320b6e5ee82db81722b02008c2c70023004464b42c799120b1e12a8c8a80230044163cc77190d0b066268c56804f0adc013c027185d0ade15b82c1858a306215bc2b705830aec60442b785460ade15b8bf88023047c00842a3823e0a8e1518be6823f047c160c2cd17a5047e08f82c180360b0614f82c1977a0b065df82c1976a0b065db82c1974e0b065c982c1971a0b065758b8e80230044160c2a305830adc160c02705830b14160c2bb058331cc160cc4d0583315c160cc710583316c160cbe705832fe4160cc0905833064160cc2f0583311c160cc29058330ac160cc1f0583305c160cc0705832fdc160cbe505832f74160c0bb1581009e01382c1858a306a013c02705830aec6054027856e009e0138bfa856f0a8c15bc2c717d50a8e15182b7859a2f52151c11f05470b045e1411f8036047e15b8ba880372e8400dc23f17450046008801b989a3162008c01100370b1c00dc02700370b1400dc2bb00370b3400dc2b70037312400dcc4b003730d400dcc370037047c00dcbd500372fac00dcbfb0037302c00dcc1b003730b400dcc2f0037308400dcc190037302400dcbf900372f9c00dcbd30037006c151cba905472ef4151cbb7054718bc55f401b9742006e00d8ba2823f0b0408fc2b7023f2f0408fcbc3023f2edc08fcba9023f047c5d14011854600461628011857600460138011858e004616680118582004615b8011853e004661880119866004660f801198360046605801197f600465f4801197d600465ee801197aa00465e08011978600465da80119756004600882db971a2e4a163c2cd058f0b1c5eb42cd97960b361208bcc85470b14151c2a318390b1660782c580063042151c2bb05470a8c60642bb97fe0aee1238c008547009c151c2a317f9009e16d8027858e009e5f6802797de009e5ee802797ae009e5e58027804e2f32151c2a305770b6c5f842a385760a8e1518bda85770b1415dc2bb17910b1616682c5858a2eca166c2dd059b0b345cf42dd9f260b767c88b8a85b70a8c16dc2c717b10a8e15d82a385462f1a15dc2c505770aec5d842c5859a0b161628b9c859b3e44166cf8f17110b1e15182c785822f12151c2bb05470a8c5d742bb858a0aee15d8b9a858b3e3c162cf8d170d0b0615182c1856e2eb2151c2bb05470a8c5cc42bb9f1a0aee7c58b84856f0a8c15bc29f172d0a8e7c582a39f122e0a14fcf89053f3e1c5c0429b85363d3214ecf4b05372b3c7a4400b8016381a14cc00b1c090a560058e02850f002c700426d801637fa135cdfd00172b1c6fd40098012002e5a4800a84cf0024133cb470015001e0048007968a002a002c005000f2cec0034263800a098e59c800684bb001412ecb37000d09660048259961a002a001c00500072c0c00340018002000e57e800284af000412bcafb00050956000825595f2000a123c001048f2bdc0014241800209065798002847f000411fcaef000508f6568823d95922b8a11dcacf04772b1c5704235959208d65688ade84672b1c119cacf15b908be4d1800a844726840054221933e002a107c99d001508364cd800a840f26640054201932e002a0ffc967001507f64b1800a83f3257400541f792b6002a0fac955001507ce4a6800a83df002c0f7c949001107b600581ed928e00220efc00b03bf251400441dd801607764a1800883b7002c0edc9410011076600581d9927e00220eac8eb000d074e4748006839b239c00341c991ca001a0e3c8e1000d06f646f80068377237400341a19172001a0cec8af000d066e451800683272264003418b800e062e449800482ff001c0bfc891000905f6438800282f721bc001417990da000a0bbc86b000505be389800282cf1a1400541618d06002a0afc6810015056e33f800a82a319f400541498cf6002a0a2c67700150506339800a827f196400141358bfa001a095c5f1000d04a62ed8002823f16b4001411d8b56000a08dc433001104662188008822f10bc00441118856002207cc429001103de213800881eb109400440f3881e0022078c40d001103be204800881db101c00440dd880a002206dc403001103661ff800881af0ff400440d587f20022069c3f7001102fe1fa800881530fc400440a5801202961f7800a81430024050c3eb001502761b3800481370d94002409786ba0012048c3450009022e1a0800481130cfc0024087867a0012042c33b0009020e19b800481030cd4002407f8666001203ec32d000901ee195800480f30c9c0024077864a001203ac00500eb0c8c0034073800a01ce190800680e30014038c31f000d01be002806f863a001a036c303000101ae17e800080cb05fc000405b82fa000202cc17b0001015e0bc800080ab05dc000405381ea0022028c0f30011013e0788008809b03bc004404b81da0022024c0dd0001011e06c80008087035400040418112001201dc087000900e60428004806b0204002403380f60012018c079000900be0378000805b016c000402b80ae0002014c0510001009e0278000804b013400040238096000200ec0330001006e0188000802b00ac000401380520002007c0250001) (ReplayFast.packedGroup 6 0x12961ec84a585ce129625284ab959612ae25384ab80ce12ae43e8acc89530234254c09508f9129e56084a78832129e06584a7812a11e2252cac1094b0d3c252c491094b11f4252c0cd094b2c0411244a38626128e2198aca8943001424fc615093f188c11a449d89d608ca24dca211575125e10084979276125e5858497841e125e24b849b8cce2afa24bcac5092f08dc24bc271092f06244fe449580d2125603384848927023c20c4491869212461a78478891b06540dc4489959a12265ac8864890f2a4c56a448590c22b32241c4190907023c55e445b8c822afa125c24b08b5120654a8ad488ff1f2c23fc18d158511f61c6847d872a08ca23dc77f158511e60558479816208ca239cad308e7233c239c36b14a911c64df847190fe27f2232c22708cb00ec11540fd821603f607e823a88c726ec231c9c308c3147c56a4305958a0c1618287fc88bf06340df445d8c7e1176022845d8ba22b2a129c3810831090e121825384a61176562845b8f9a2b0a228c067018d1126562844981ca09ba150c2a10893116423b4445820611160848ad888831f0c3fe42f385e62b3221cc0f3047510ce4ff843396e627f2218cad30863260c218c36b14ad0bd617a8acc885710ac218cae9003d10be52b8ad2885b0dac569442b957a10ae019842b80720062067c0cf158110a63248abe884f2944569442591062b320f3c1e71585108e38d84238e4605aa210c71b1005107e0b5841f82e6107e025841f822208ea20dcad3083726045284419818e2b0220ac691082b1cc43b042cf859e2b2a209c23704f110464e98411939a08f20f2c1e515850df6354837c881f2b14206c71b0ff1102e11b82728813275c204c9d10479078e0f18ac287fb0ff475a440787fa3aca133c2671e2510161338f1488070ff475b440187fa3ae21ffc2671e2d0ff675783fd84c63ac2133cf0f04cf099c78843ad8dbe0eb21b8c38d06e30dc41ef43bb87763b321fdc3bb1d950fe61dd8ece87ef0eec76843f59dbe0fd61d08ee087e706241f9c71f02790de61bc833087e328241f8ca0b036d0fbe0c2813c87db1f2c3fd43eb800e0fea1f4c71f13f107ae0f58ac285af0b5c56543e794a20f9e52983e7940a0f9e0fe823c87af146c56a43d589c2147a16ac2d515950b4e1698aca87a71e941e9c7bd0ffd0f464c183d1930a04da1e6ca0b079b11b456a43cb869a0f2e52883cb83f20f2e4bb823c86cf1eb41b3c4e106cf13b41b3cad506cf27241b34083958a020e3e587fe80ff01fc041c0830aa50be617c8ad2878f148456a43c5829a0f1621b816c8787001c1e1c43d07f50f060b983c1842607021dfc8f1077f23dc11a43bb9d8e0eee0028ec8877303d41dcc11702e10ede07b83b7823205c21d9ca5515a50ec650383b191fa22a21d6c6d904790eae04983ab8c0e0eae06383a380c22af21c7c007071f26d41c7439d81de08ea1cbc313072f26cc4fc438f902a2562073c0e715810e2e4858234870b2b0c1c2c8c9070b22fc1c2c235070b1cb41c2c6150ef90df6358823c86ef08c41bbc24b06050dd636d83758dc208f21b7c5a715790dae515836b958612421b4cad506cf282454b4365952e2b521b1c37f07b90d860b8835f828e0d7e0a6823a86bb02ec1aec20b02e50d6e560835b91f60d6e47c835b81960d5e0338acc808b2afc022c03d008b01141abcabd06af181c31f4355958a0d5618287f886a703941a9c0e906a31fe4562434d94aa2b4a16cc2d915950d2e7c28f9480030004744434580023a1a1a1c0011d090d060008e82867f000474042c18582350219ec2c11a7d0cee1608d3c86730b0469d4337858234e219ac2c11a6d00460088cce85b70b6c65d433385b632e2197c2db196d0cb616d8cb486570b6c65942c7858e3252194c2c719250c9e1638c90864b0b1c6474323858e3232013c02719090ade15b8c6a85470a8c6204321854630fa172c2e518490c7e1728c22858b0b1460a431d858a304a15dc2bb18090c6e15d8c02823f047c5fa42dd85ba2f8a18cc2dd17c10b361668bd0862f0b345e7401b80362e9a18ac01b17490a7e14f8b94861b0a7c5c943079f0e2dfa174cac705d10a5e56382968337066c183c8ef04690c163348abe86071ffc562401f803e2af20f4c1e915850c0656983019412295a17fcacf05ff2b4c17fca0b08e10bf604982fd811e0bf631f82fd8b8a2af217dcad305f3282452842ef95a60bbe5108a5285cf0f64173c07f07b90b7e43f82df937e27e2000ce7d0003000473f42c19a660b0612b8d34804f0adc013cc6f004f009c16042b785460ade15b82de804f0adc013c027188d0a8e17282a38546309a15bc2a3056f0adc61542e5983e0b9661080939582024e04982e5957a0b963058abe85bf310c16fcc4d18a90a8e15182df858a305a151c2a305bf0aec60342a3823e0a8e1518bf6823f0b7408fc11f17c90b765ee82dd97be01a60348ac080230b6c008c01119790b6e65782db84b232c2008c01105b7009c16dc2b705b732ac16dcc9b05b7313416dc2db05bb315c16ecc4505bb311c16ecc3705bb30a416ecc2105bb18b455f42db858e0b6e00882db823e0b6e15182db85760b6e15b82db858a0b6e65582db989a0b6e65682db992a0b6e63b82db990a0b6e63682db85b60b765f282dd97ee0b7616e82df980e0b7e60b8c2a85bb)) (q (ReplayFast.packedGroup 6 0x146c75545678a363ab22b2c5111db5158e2888edc8ac3143c786455f8a1a3c822aec50b1e55156e28e8d508ab308e46f0454b8a123dba013c0271995151e0758f548a8b03fc7ae40118022339a2a1c3a1157514fe569853f919e2952229c44f08a7114c11d4357937a0d5e4dc835786ae05b229ec9bd0a7b26e429ec35702d514ee030841e8a7315d429cc56f15b514de0338537887e05aa29ac479045114ce2368a508a6306dc298c46d14a114be4dd852f8e3627e2296c6a30a5b1a4411e452b91b22afa1f4c98307d1120e560848380d2120e2f484828a53170c55e45278e562b0a291c1490479147e4dc8acc861b023411942dd832a06fa16dc5a315790b1e2e182c78b8e0b1a166c1fb059b260c166c4c3058f061409940b5816a08ca14fcc4d18a50046008802785b6009e013829f85460a7e172829f858a0a7e15d829f823e0a7e16e829f859a0a7e00d829f97760a7e5db829f853e0b1e55e82c7807e2ed214fc027053f0a8c14fc2e5053f0b1414fc2bb053f047c14fc2dd053f0b3414fc01b053f2eec14fcbb7053f2afc14fc5c71769009e013829f856e0a7e6268c52804f009c14fcca9053f0ca414fcc771905006e00d829f853e0b1e18382c796fa0b1e5bd82c7861a0b1e5c682c795ce2e3a013c2c7004f31dc013451d9a8614760c48d448473147411ccac50473375411cc2391ba514766ea851d8496374a28dcea30a37097475245119582144676a851187063b4a287cf050a1f001c783450d9e3614362618f188a173c8c285c0091e4914267b5850989da3da2075cad301d73d3c075cf5101d703ac284ca0b15a903fe07f8ad28a0b0e04282c383090d14060ca81b8879b180411a40c78372031e1e68a5080f32b0403cc0cb00f3031c03ccaff00f113f64c08a0080f30f6403cc3dd00f30b9c03cc07909fb026c11944fb8d7e2b6a1b5c36b09f728842a94105821e04160828ad889f3382427cc80b1c1513de70d84f79c3a13de40e84f790362b6a27aca29076513ce03a84f380e613ce037843289e32b0c278c08909e3021c0f044df8efa2b0a24bc5c50c8509c61388ac4845f001411a419f8e5e067e0cf8ac284033df47bf40e981d22b0207fcf5701ff0dac7ac40eb9e9e03ae2368f5081d32b4c074c20f01d30804074c30f01d327f4074ca0101d303a4075c0ff01d70624075c14f01d7137c075c49701d708bc075c98101d72b2c075cb3101d70c2c075cacd01d703ac278ca0909e3281c278ca0b09e3135c278cabd09e305cc278c48909e301a4278c38309e3218c278c3df09e3205c278c38d09e30e54278c4a909e30334278c33109e306e4277c03b046503ae07480eb892e03ae10780eb840203ae18780eb940203ae4c080eb959603ae59880eb89be03ae11180eb81d613be54d84ef870613be1ef84ef861613be56684ef91fa13be1b284ef845e13be4fe84ef81fe13be0c484ef829e13be24984ef957a13be0b884ef82e613be28a84ef80d213be43184ef902e13be1ca84ef895213be06684ef86f211e213bc643157d03fe38e80ff8e3603fe56280ff846e03fe0fd827681f703fc07dc0fb15b1137e56984df841e137e10084df861e137e50084df9302137e56584df9662137a157c2af15b1137e07484df892e137a273c46909cf03f409d44df95aa137e1c084df87be137e1b884df872a137e26f84e788d610ca26fcad509bf0e0426fc4e10a41109640b886282030404212c11304750c3e187842481d71e2c0754191836e06460e0819188d606460c8823289bb023426ec0cd09bb00ec0dc44db9586136e51f84db8c6a1df226cc98313fd135e030817289ab30d426ac625186d134e001823489a33344268c6b319a5133e26189fe899b2b34266c861099b2dc442f44cb86e6132e1bd82328993167c55e44c78126131e04784c7957e131e55e84c78c3a131e2de8642898b2a6456a44c3930a2b4a260c2cd05b9124e560849380c2124a1d8c813076112fe0c684bf83e2070225ec1f1037d12ee56c84bb806e04e225cce090973205c70542a79c360a9e70e82a7854e12e61598ad8896f060c56c44b5831a12d60f881c088672b04219c479086512ce56084b3869e12ce2488433846610ce04680cc81d710cc075cac501d703ac259c237096709cc259cb1304e112c61c084b1870612c656a84b196ce2a62256c34907b512961ee84a587b212961a7847c8947128c4fe4433892e10ce3f88433958210ce0748433894a10ce1078433840210ce0a78433886612b627084ad95aa12b63d784ad895a27f2244c489090912b656084ad895e12b627584ad894612b625684b187ba12c61ec84b188fa12c625484b180ee12c606684b1843206e2256c4af095b0dfc256c37b095b2b34256c4ad09630f6c258c23309630d24258c87d159512be0cb84af815608b2256c395095b11f4256c479095b065c1164433829e10ce2528433841e10ce5608433840210ce113843388ca10ce4fe8433886612b625184ad959612b624884ad87b612b61ec84ad86f611f2252c20f094b0804252c9fd094b083c252c201094b053c252c4a3094b2c9c252cac1094b1294256c37f095b0dcc256c37b095b2b34256c4ad095f0f6c257c4ab095f0d24257c87d159512ae23c84ab895608ca256c395095b11f4256c4790957065c11244a5964e129656084a587ba) (ReplayFast.packedGroup 6 0xff6201832d88020c961ff832587fa0c96196811f85460c9200dc01b023d0c8600d8320853f006c14f456f8036167a2b5c01b0ae1143e00d856e8a1b006c2b5426b803609aa136c01b04d908e600d82388a17006c28744998036143223ac01b0a150c5e00d83168807006c2014401803610021ffc01b07fd0ff600d83fc865b006c196432580360c92151c01b05451166496892a889b116422642b7893211d214fc29f056d167e14f8c6486430c842cf411f823e31822cfc11f18cd0a8e08f82a28b0f161c7bc454b8a963dda2cec5871eed03fe7a080fe87f73cfc07f43f787f63cd21ddc3f70775166e1fb8eea8b0b161477540019cca00022c1ce650b05165e73185828b2b38cc72545919c62392a2b4ce331c99002e0058e188ab715a470c43398ab60ce22b1c55b0ac515662ac85628b1f359c6bf458d9ace3602160cd19058100460088cfe8653004467e42b7856e0ca208fc11f18a10a765c6829c85372e3414d43f987f23cca133c2671e610eee1dd8eec8b130eec773433d867a3b9219dc33b1dc5047e08f8c3a853f047c14f454b9ece152a2c3cf650a9514267b1850881ff3d1c07f40eb9e8a03aa1fdcefb07f50fde74c83f68b0b3a5c1fb40019cf600022c1ce7900010d1673b83448b0339d41a243439ce60d0a2bfce7106850d0673783408aeb39b41a0433f9cd60cfa2b8c5711ca915be2b78e3c8ae315bc71c456b8ad6388a2b7c56b1c3d09ae1358e108ad709ac706400b9bf2002a2b4cdf700150a666fa82988acf37cc14c42959bde0a52143cded050d15966f5828684db159413642bb9bce09b2135c2bb04d5159615d8de88673370419c45639b7e0ce219bcdbd066d15866dd8336866b36e419a455f9b6e0cd2195cdb5065515766d9832a8473157411c43239b5e08e215dc2bb0645157615d8db08ab7366c2c045599b3216022a3cd970b0515166ca85828a57364c2c2451d9b22161228dcd8f0b5514466c685aa8a1f143c2d6431f9b1216b215dc2bb063d143e6c582bb857635b2286cd7105770aec6ab450b8576356a160cd3105810c76696831c898334ac18e431b9a520c6a203cd2706350c666928318880b348c18c4317880a0c5a18acd1f062d0aee15d8314880b348415dc2bb1a09100e68482bb857633aa200ccef05770aec66a43ff99b20aee15d8cc087fb0aec6624333994a0cca197cca3065d0cb61fe832c85cb327c19642bb85760b921fec2bb19410ca66418328864f3204193434b98fe0c9a192c34b06490b1663d832485770aec162434b98fa0aee15d8c5e85470aec631429f85460a7a190c321053d0aee62782bb857630e200dc01b09810c1e7c1834a853b2dec183429b96fa0c1a07fc29b0a8903ae07580fe85370a6c2a340eb853a03aa1fdc3fb0ab90fe61fc858c84cf099c28543fb87f6157a1fcc3f90b1d099e133850c87f70ff41ff43f987f61012133c3f904cd0ff6781856087f73c042c843f99dfe143a1fbc3f70ac50eee1dd8564867b0cf4288433b867616521fbc40107ed0eee1fe83f8867b0cf41dd433b86760fea200c4011d890ff61fe8ec2867b0cf4760433b86763afa200c51d08010ff628d8402867b0cf41fe433b8676101a28ecea10acd146e74f8568867b3a7428d433b9d36165a135cde504d50ce62b88558866f15d42b543358afe15ba195c5a10b3908e62d182388647166c191cdad0b3d0c7e6c385a685830b042ad431d867a161a18dc33b0b110c6619c85ae862f0cdc2d843158a3a0c5668e833485cb327419542c598f20c8a08fc11f05c90aee15d831e823f047c16242bb862a0c7208fc11f05750c5618d831597e60c5618c831597720c5a183c315060f0c1c5c8435986b214ae2958aca8bfb282c2fec46d15a914f67c0853d9f060d2a259c34909650f9e1f38ad284a719a4129445d88ba2afa1e5c3cb15a50ec64dd853c84bb09741d8430581ca0c12258c4b10a090f4e1e98ac486f309741bc436d800a0db20f0c1e1158517ee3fe8ac48bf31fec56245f784aa1972168c2d11595006600c8abc8beb1de456145f394a62b4a2f8c781158517be3bf8ac28bdb1dec56145eb951e2b5217fc2ff15a9178642f8acc8bbf00244d245dd800617fa2ddc23f0b75037e12a80de868f098c1a345db90c62b322ecc8651599175e003895884eb09d4562426f84de2b12139c273158916a62d48abc8b4b169455e40cb81962b022eac63f157d03360668ac085ef0bdc566433184ba0cc2064c0c91581174e3228abe802f005c55e4247848e17ba12bc8291595083e10782568b9f171c55f45cb95a6172e50685c992ee10ba2dfc9d515b516e642e8acc8b6f2b542dbca09151d148e12e88a884af07fc291418184ae06022dac6df0b6b26c438445b3848216ce41d85de8037006c5dd451d8a3a351a2d8c51d1a9116be28e8d4a8b5b36746d045ab9b3a368a2d3cd9d1b3d168e6e18dc88b43370c6e5459f9b86371a11cc2391bb1167611c8dda8b3708e46eb451b8a363aa22cbc51b1d4d14462888ed88b2b144476b450f8a1e3c222c8c50f1e1514362868f1c8b1f143478f450b8a163c9a2c6c50b1e5103ae0758f5281ff03fc7ad45098a123db22c4c51d1a99161e28e8d4e8b0b36746d245839b3a369a2c0cd9d1b5115fe6e18dcc8aeb370c6e745719b8637422b7c2391bb915ae11c8dde8ad3))) (q (q (ReplayFast.packedGroup 6 0xe72045c07f0117022c169450f9ca2143e4208e4e868315d41a0c3410a1f1b84287471194ce121a194c09306531d7c0db4011804e0046194801199d20046008871199a21c465888cd2853f186c14fcc77053d1b8673386e18dc239a2387cebb0e1f0d6475e470d9e5e1c362218f2c804f32fc013401199c6004236fccd30dbf1ae466846a98d521b7e36f8aca8e1701a420c413d827604f6578813c8e0f1f0c4014705944214fa379c1850de51c0e22d870196a6174a37fc8cf0dff236c37746fd986a1bf604c8c368df7382437dc28b1c15008e20c80238046033237cc7bd100515de14d85778aee0a7234ac41d0d291bde04781b68deb2af437ac27f002d0bd617a86f596560bda379c1fb0de709e411b444388861bce4de8ad48ddf0c2c377c37f07b1003e0078ad882eb019c0ba46ed8ae617ba375c42f0dd72dd41d946e9828e05ca34dc4530aa9175e34d85d7902a175a373c2a505b11b9670e86e5965e386a149ce0905270a4c70546e382962b621d3c23104e50e9676f83a59dc20e961d383a5874a08ca370ce510dc32cd4727457b853615ee2bd829c8dbf382436fc8111c151b7616886dd96560b4a14bcacd052f2af414bc817052d1b6e70e86db855a386a369c56d15b515f614d857d8afa0a72364cd730d911b3602e86cd815e033a228c6bf08a323e4228c45115991aee43e86ba85c73944171c2e31c9d1b2e51085ee8d9314442ae46c584b2114a360cad50d8317ac360cb6d09891afe47f86bf95821aee1bf8acc8b570aec2d5ce450b5739842d5c5810b570c8c2d5ce410b5739742d546b382ce08f22dfc96d1401166e4b68579944e10ba2b9c6c10d650e662bc83998ae60e662b683998b7e08f2170ccd305c3040466842b59c560ad672182b59cc20ad62c082b59d2a0ad62cd82b587ee0ad677b82b58b120ad674982b58afe0ad672d82b59cba0ad672882b59c9e0ad671f82b585c20ad671282b584660ad670e82b5856a386a1c8cedf07233b841c8c39107330e6411946b38d7208f2358cf390d63114c79b46af832a1abe0a3822a8d5b10f411d46ab8d060fea354ce090d530a0470546a79a061a9e0a78d008d4b2994352c9ad06c91a8643b8ada8d3f2b0434fc47901990eae1d58ac08d332b0c34cc49f0d3308d434cc73b0be11a5e04985d48d2b09f41f5427b84f60cc2349c8130a450b560c4826881030b54040c081059d1a064c186808d1b090c2a74031958600c60f8803189ca00c60c6803188be00c60e0803188d200c6235803181fa00c60f5803183d200c6018868d812208ca134c26906a11a2679c86899e6e1a2622b868988aa2b62343c6070d0f0e8c560461b976a186e01f8bb68c233944308ce4f0c231a14308c83d0c23184430dc61b04691a1672886859c9e1a1633d8685906e2b6a341cf390d07102479b468189861a064c0868188ce1a060228aca821b334c086c10d19a118be1cd862f86120f8a233c13308cf2c3c09c4181854a0606076818085070a0c1f542af88ce18ba152c2a5055d01f6565807d85a201f6167807d855201f2336c14b0cd90e2e487838a8147174c04cc0a30133026411944f1861e27e20f0c4f103c30784119467f82ae08b2294c0930a53023c294c5290ba919f662e867d8166316a33dce510cf7210c72742b19c3a0ac61588e1a8cf306dc33ccb19037119de0a28677828217ba31cc63913fd19d61878675861619d64fc867593022b2a339c98105dd19c60a885f48cdf2b04337c0670cdf0c2c03c466d80ba05b225bc983096f130c25bc1f1096f111425bc3d1096f04ec25bc037096d19ae07d81388ccb0b64332caf105ad078e07e81e285b72af416dc2db0ccb2d642d4465d9442137a26ec4dd1581196e12b8acc8cb3127c32cca2909bd195e0f8845e8cab070432ac13b0cab01341ce42579596095e2e282579012095a329c0cd0ca708640dc464f831e06fa1e6c609079907e621381f983f20eca325c8f30c97272454d464995a6192646a841a8c8f02440f54645883a191620b823a8c873ce4321c9dd1e6d19064b6823c8c7f283431dc977071d18e65bb89fa8c5f0a0c198462187be188659883dc8c2721f4566460f95b2183e01b82d08c1710444fe45ff857e17fe15e8138820b2b2c082c8d5020915c6513823c820b2b2c082c809020b2604082c5c50ae103ee07d8105820a08ea0f0c03b03c300d40f045cf807e04e20e1c285046500a60f881c2801b00a4006c00d15b1173630982348b6339442d8c83d1c9d16b671785ad9c5616b62cb85ac8b5f21dc24245ad9c8e16b672185ad9cbe16b672d85ad8b0216ae2bf85ab9d2a16ae74985ab8b3616ae2c485ab9dee0fda2d3c30f0b4f128c2d3c30b0b4f08342ed407d80fa08ca2d1c09304ed16862dc85a18bb616860c985a1837a08d22cfc03d157915c643e825687e706241f9c3f30ae32bc409d403f807e15c62e78abc8ad72afc2b5c5cd08b50cfe19f8e8e87ff0ffc72c451b9c763962287ce3b1ca50c8e7078e2084d709ac71342bb9c1e389a143c323050d08e611c82ba8a1b0c8c15d450b9ade146a18fcd6f063d0c5618a8d58893333b4683432d865a343223acced1a19100e6618cd685cb330c66e411f823e0b92162c2c505c910062b583ff8a1e09b6286826b84d609b6136823984720c5e285831789320c5e23a8317862e) (ReplayFast.packedGroup 6 0x5860cc816082ef12a41ed41618cf205120afc3130a5d03a611180e981d2057e28283d8828b2b0c0a2ca27028b25b40a2c5ed028b18d42f941418e36050656a81418cce05063348141959605063ac8141959a050605981419412050650381419392050602b8141958205063d88141828a050636c81418282057e0a4815f82c2057e55e815f811e057e0dc815f8cf2057e0cc815e82c317a40b0c68f0e11057e561815f8f7a057e24f85f082932b540a4c8f30e21050636c81418282052638481498bd2052655e8149811e052637b81498cf20526561814983f60f4a0a2cac1028b1c6c0a2ca09028b281c0a2c057028b2b340a2c9c9028b2b2c0a2c669028b197c0a2c663028b1ec40a2c145029301a40a4c5e9029317940a4c48302932af40a4c6bf029314140a4c08f02931bdc0a4c4ed029306e40a4c6790293033c0a4c1990293065c0a4c20502932b0c0a4c14902bf089c0afc6b702bf1ad40afcadb02bf00f40afc87702bf005c0afc28b02bf17640afc17b13f905265608149957a05260478149959a052632f81498cc6052630e8149893e05260e98149807a05260fd8149802e05261818149851605263e381498d4217620a2cac1028b09640a2c1ef028b07b40a2c71b028b28240a2ca07028b015c0a2cacd028b27240a2cacb028b19a40a2c7b1028b05240a2c709028b1a3c0a2c1f5028b05140afcabd02bf023c0afc49302bf1bdc0afc06102bf00f40afc4bf02bf1d240afc1b902bf1afc0afc50502bf0dec0afc0cf02bf005c0afcac302bf065c0afc20502bf13b40afc47d02bf0a2c0afc28902bf17840afc1d302bf127c0afc5ed02bf075c0afca3d02bf15340afc45313fd0526560814983da05265048149940a0526503814980ae052656681499392052633481498cbe052633181498f6205263788149962e05261ba814982be05260b08149829205de36b817782ee0ab604782ad80c20ab624982ad8e860ab60dc82ad8cf20ab606782ad8a0a0ab60cb82ad840a0ab656182ad84320ab611382ad8c3a0ab624f82ad95b60ab60e985ae844f0dec113c47d044f2b0c113c739044f075c2a94177958205de38d8177941205de02b8177939205de56581778cce05de33481778cbe05de3318177957a05de32b8177844e05de2f881778bda05de1218177947a05de257817793fe05de2978177861e05de0bb82ad87b20ab656d82ad89960ab62de82ad8b760ab62d282ad855a18b640b8664844f18b4113c6330b5102ce56a80b3939202ce56080b38f6202ce1c180b38bd602ce1b280b387b202ce0e380b391fa02ce27680b3862602ce18880b3861202ce29780b38e3602ce4bb80b392da02ce25180b3840e02ce11e80b38ec602ce24180b3892602ce55e80b38d1e02ce38480b38eba02ce0af80b382c202ce0a480b38166089e113876f84861dbe11b83028167029c059c0af016702cc3b7c4b70edf2b0c3b7c49f0edf17b43b7ca290edf08d43b7c3cd0bb91d8e36c87638ec61dbe347876f89262af23b1c4830e111d7e50f875f917e0eca3aecb170e111d6e24f85f48cbb1974561475995821d6633487598cce1d6656586ee8ea707bc3a9c1dd0ea72b0c3a9ca210ea715cc23d4751957a1d460318751807a1d4613f8751811e005a3a7ca0508210ca602b8328806b00d411941f583ea1d3e0a0823c8e9b07ec3a6c18504dd1d2e078874b81de15523a4c1fb0e9307c43a4c08315851d1e4678abe8e871afc24941d7885a075e0eb85ec8e833bcc397c3f91e750cbe197872e87773a541ddc3bb0e8316243a046a991aa2afa149c2930d531aa455e47419dee0fda39fccd30e7f15cc668412b8baa04ae095845a8e7b02bc222473995861ce62f8873996d217b239acef70e6b03fc39acef307f1184e21f86128e670dec399c5050e6711f4399c4ed06d5086e10d80cc8133185c04c473180d21062313cad30c4f2824398422f86fe106204cc627013308bc04c473195a61cc64c5873191aa109a387c93507b1133656684cd8c3a133630c84cd893e133656d84cd91e613362f184cd9076133208bc04b022d0de6235837888cb1384232c7bd08cb0e7c232c39b08cb11f4232c4650e1f050c371470d8986109a290c52115a9186e56a861b89c20f1a028c17300a301440b545ad871a0f7a2d5c30f0b5721fc1ec44018e1a100638785aa87fb1c341fec70f0b590ad638782b58e1a0ad219dc70f06750cce30d8333997e1002136ccbf04db186c1364317997e0c5e30d8316864b186c192ccbf07f90b0665f82c18c360c92008c0110581006e30d801a8643186c19042a38c360a8a196c61b065b32fc19642e5997e0b9208fc61b023d0a7e14f83328adf186c2b743ff997e0ffe30d83fe84d732fc135c61b04d50eee38783ba880732fc20143f78e1a0fda1fcc70d07f1099e38682668b0b1c3c2c245898e1e162219ec70f067908e630d8239997e08e2397ccbf198d1ca665f8cc8804f009c67247278f5e1c9e11b82728a3f0dfc28fc51f07050146088805180a208ea1c1c3830e4f0e042f5472583321c960c6872588fe1c96561872594421c9624f84de80af17f4569402582d600960b88025804a015e02b8ad88e472b4c391c8bf0e4728a41a6438780c60e1e1c384188e3b10b438eca210aa91c56244871390761c4e4198ada873b1db422d4117822e)) (q (ReplayFast.packedGroup 6 0x109c1c9c8cf072703841c9c0e3072703941c9c381072719241c9cacb07270d641c9c42f072710b41c9c245072703241c9c0af0727027c1c9c30907270e4c1f1424581ce09162348245817209161148245844a0916121824586be09160a6824582ae09162fc8245882e091638f84e683cb2b040f2c38103cb1a7c3bc409f9586027e222809f83d2027e0f2809f848a027e04f8ad88ef30e541ef4777817208923bac1890bf11dce569877394420eca3b8c2430ee311b43b8c3b30ee310b43b8c7a30ee32b043b8c7570ee306cc3b8c1ad0ee311ac3b8c2290ee302c43b8c0a30ee31db42e940a39586028e05181e68edf2afc3b7c8d508b91d8e1c08ac08e1b1c34080425f84be1d8e0c4876384860c0a3afc8bf157d0986073826184c217ea2d7cabf0b5f233c2d74759945217ca113c0a7044f038411345d18b8e17462e88759957a1d6601e8aca8e9b171c3a6c60708511cf60c6873d84521cf6023873c8e932b543a4c4e10e932b043a4c38108c11d0e0c4874387e61d0e07e874382161d0e21a836085eb18043a8411b959a046e088811b82360bd2351c4430d451ce63a68ac487130e245604729957e1ca624f85d28e1b00242b945ef81fa17be08085ee8e0b02640f346ed8dda2b0a378c1890de306141a846d786a21b5e0c486d786be05ca08cc22d0233046411446cb9c6e1b2e3728e348d8b0624362c71b0d8b019c0b546bf89da08a235dc21302e5039e0738abe8cd32b14334c6690e99058656a8161958205861c0816189c20f1a089c11302c3042c0b046b5930227e2351c61313f10fe655f83f9917e0fe631185d284cf099c35140ff87f203fa351c3f91e79009e0138cfa8d43009c67c429f853e1ca2334c0e7157d0e2635f838987122b52073c66901cf039c562418181e60602018c4e30061078604d81e087e71c7c1f9440b88162b12347c75f15a510362068ac4870f0e1c56044f1888613c21abc9bb06ad17f62fe870c8c7f1a8c31f457d8afa2af20cfc19f045519c627684c4855b38fc156ce41055b0ab471b46658f86169a320cac50c831c7c1a844f9852613e627c8acc8c67107c319c0bf02d518b602b862d8a0618b627683648bdb2b142f6c6670bd32b142f4c7bd0bf5179621685e589da179654f85a68b772b142ddc66706a116be33385d488131b1420445a78486154a2d2cac50b4b1f2c2fd44af8e0a2b4a1f5cd5307d706646aa428d88de0a3614683ea83c7078c561448386d2120e0e385ea87a726041e943f191e617aa1e9c30f0a5d083e21683b2816702cc107c667041f19a41074375944a08d2189c5fd062728240df420f95aa083e4c0820f9582083e10783138a5e0c4e5668313861e0c4e35d831380ce01e2156ce35055b1b941914251873e09461288552844f0e7c06f42239586088e24f85ec8437124c55e420f9302083e43e852e83ff3a4c1dd41f58eda17ca0bbcac302ef28840bbc6710cb905863658ac2816b086c0dc40ad815a02d2074ca9f076502ce56a80b3937602ce56580b38cce02ce05980e9869203a659880e98cd203a20afc45313f905161a281458776051674981418afe05061a181418dc2395a074cac101d32b54074c7b101d303a40a0c3830283132c0a0c5fd028328240a0c08d02ed03a656580e989e61292059c669016703a4059cabd0167124c059c14101671c6c059cad50167199c059c66901672b2c059c75901672b34059c0b3028b28140a2c9c9028b2b040a2c7b1028b14140a2c14502bf128c0afc15f02c3081c320414595aa051656081458cce05163ac8145959a05161bd81458cd2051656581458166051602b8145941205160748145957a05160478145828a058623e83da828b065c0dc40e9828203a656a80e98cce03a633480e9959603a63ac80e9959a03a605980e9828a03a656680e98bd203a638d80e9940a03a64e480e98cce03a656080e98cd203a63d880e982c203a638480e9841e03a607481f5847a07d64b6863882c32b340b0c5e902c31c6c0b0ca0502c327240b0cacb02c31ec40b0c16103eb088c0fac3d903eb07d40ffc23d03ff25b40ffc1ff13fd088e38d8223940a088e251822382be088e0fb82239492088e11e82238b4e088e2cc82238b2609da0b0c71b02c328240b0c05702c31ec40b0c161044712a4111c67904470fc4111cac3044707ec111c7690605058656681618bd2058638d8161940a05864e481618f6205861ef816183ea058611e816192da05860ff89fe828b1d640a2cacd028b17a40a2c141028b1c6c0a2cad5028b199c0a2c669028b2b2c0a2c0b3028b28240a2ca05028b281c0a2c9c9028b015c0a2cac1028b1ec40a2c161028b0514111c23d044707d4111c3d90447128c111c5a70447057c111c20704471664111c59304472924111c487044723cc111c2770447127c111cac30447063425e41f5941207d650381f580ae07d635f81f58a0a07d610381f5844207d653181f58bc207d632b81f58b3207d62c981f5958607d624f81f593fe07d6524827683af12a40ebc47d02ef065c0dc414595aa05164b6814582be051656a81459582051633381458cd205160a2817789520f6a0a2ca09028b015c0a2c1b9028b19e40a2c1990289058638d81618cce058656081618cd205863d881618e1205860748161847a05864b6816182be05860bb81618372) (ReplayFast.packedGroup 6 0x174410dc60d0437026422d41eb88da07ae56981eb808607ae4c18426808700bc021c1e5008706cc021c1ad008711ac021c1b5008711a4021c46d00872afc021c1eb0087086c021c04306ef19241bbcacb06ef2b0c1bbcac106ef0d4c1bbc71b0e85010e5698043957e010e46780438c92010e565804386b2010e56180439582010e1c080438046010e0668043806a010e021837787c20dde184837786220dde222837783d20dde048869e843711b410dc64904372b2c10dc02f04372b0c10dc1e5043706cc10dc469043507ae23681eb8c9207ae56581eb805e07ae56181eb83ca07ae0d981eb88d207ae0f5821b84be086e1bb821b8e3e086e38d821b827a086e3ba821b82161dc20f5cad303d711b40f5c64903d72b2c0f5c02f03d72b0c0f5c4e103d707940f5c1b303d706b40f5c46903d707ac10dc1e7043710b410dc431043710bc10dc5cb0437130c10dc96d043703f410dc009043708f410dc21b082b04cc20ac5d1082b00f420acabd082b181c20ac52d082b1054232c76108cb08ac232c16708cb16a4232c2db08cb01a4232c7630235086e017821b9586086e569821b88da086e324821b9596086e270821b83ca086e134821b919e086e1ac821b88ca086e184821b8622086e560821b8702086e122821b8e7a086e1d5821b882a086a232c26908cb15341ec44178dd62b4a024c52d0ec100be01780499596012623680498c922afa017c02f009311ac024c1b50093012420bcabf082f2b0420bc381082f033420bc491082f2b0420bc667082f0e0420bc7790d3d0e4e221839393721182043cad3010f25d42bc404995a601260f28049835a01260d9804989c201260178049810e01261c9804984860126401804984be012620b804988d2012623680498e3e012638d804988ba01260b8804982e60126232804986b2012621a80498a2601261ef804987b2012602486a986121aa618886a981f61aa602e8ac0872708ac1c9c7bd0725105e20b86a984561aa63de86a990061aa60c486a98e3e04f220bc25f082f090c20bc13d082f1c7c40140878366021e2348087810e105e08b8417882e1aa60c486a98e3e04f220bc1e5082f200c20bc1b3082f00bc20bc243082f138420bc7bd082f06b420bc229082f021c20bc469082f045c20bcad3082f11b420bc6a9082f2afc20bc8cf082f105c21346a98d521d1e2a686208d5311ac354c3950d5311e45604417808a0f42043c4e1010f0794043c1b3010f06b4043c46b010f105c043c6a9010f200c043c243010f1f2c043c7bd010f08a4043c555010f1544043c0870e8f11e456046a983121aa638f813c88cb0624232cad308cb1d1c232c42708cb1b4422e441783ca105e23484178366105e2708417805e105e20b846588ca1aa640186a983121aa613c82368a9b0e045604465848611963e584658e960d7a20bc4e1082f079420bc1b3082f06b420bc469082f17ec20bc351082f17a420bc7cb082f062420bc243082f08ac20bc641082f04f420bc74b06bd00be270802f83ca00be0d9802f835a00be235802f88d200be073802f8ef600be134802f8d5200be565802f8efe00be09e802f8f0200be115802f822e00be20b802f826600be0178465806e11961af846581e211963c184658bf611962d2846588ca15323c1c0e51581105e20b835e8f0307943c0c7bd0f030c14560445d8bfa11723bfc1e50eff13843bfc1ad0eff11ac3bfc46d0eff039c3bfc77f0f031ef43c0c71f10051dfe569877f8efe1e065108781930610ba3bfc77b0eff08a43bfc0e70eff1c7c3bfc4310eff200c3bfc5a70eff0e543bfc479158100d604d8035811200d2354cad30d5311b4354c6a908351df60f4877d82761df6216877d898610ba134c0e704d30624134477b84c2090a3bac0fd0279117602281328727200c1c9c5fb0727062413c41e583ca1382051c3b3014710b40514245919e09161ac83de83cb1e8c0f2c7af03cb06b40f2c1b503cb0794122cac1048b0e04122c39308c1079656981e583ca09164c0824595960916560824588d6091623c824587020916122845d8172117622e877589221de23b8c43506c11176569845d83ca11764c1845d8366117655f845d898611763ab845d8cce11763a3845d88ba1dc63b8874583121d160c285f888bb04cc22ecabf08bb17442d74245836a09163d1824588320916073824595820916569824583ca09164c08245959609164c18245898609163d682458eae09163d782458e8a09160d98245835a0916234824581ca0916122845d86be11760a6845d841611763ba845d8bf211760c4845d87e61176099845d8bde1176521845c8eeb11a43bac7750ef704ec3bdc4e70ef703c43bdc1170ef72b0c3bdc7cb0aa91dd60ac8460848b08ac122c173048b090c3ba41e58f46079656081e58f5a07963d781e595a607960d981e5835a079623581e5836a079623681e5884e079621781e5885a079655f81e5919e07961ac81e5870207960f2824581ce09160728245848a1dee230877b87261dee055877b81721dee23e877b8b4e1dee2a9877b8bf21dee105877b831205ca1c9c0c907270574112424595a60916236824595820916072824587020916324824595960916217824588d60916510824595860916122839387261dee23c80c887272b0c1c9cac107272b4c1c9c46d0727)))) (q (q (q (ReplayFast.packedGroup 6 0x10561448016877711b41ddce2f077738ac1ddce490777397c1ddc581077700041ddc3bb082b0ff420ace93082b1b2c20a464781fa191a375c24b0bf1191e32381e88dcb232c20d45779192127a27bc01109ef0a7c27bc02709ef0a4c27bc6a509ef0fac27bcd1309ef130427bcd6309ef35ec27bc56f09ef0d2c27bc32f09ef338427bccf509ef343c27bc40709ef357c27bcd7709ef151c27bc56109ef159c27bce1709ef336c27bccf109ef342c27bc40509ef357427bcd7309ef14ac27bc55f09ef0a5427bce1509ef153427bc58f09ef158c27bc00b09ef165427bcabd09ef006c27bc2c509ef100c27bc49909ef0c5427bc50b09ef157427bc56509ef384c27bce2b09ef390c27bce6109ef000427bc14509ef38fc27bce2509ef0aec27bc4f70aef14342bbc577062d1b7671286a19c7e051623681448b1b0c3c2c6c3890e1d0d0628d834089f30a7c27cc6a509f30fac27cc29309f311b427cccdf09f333d427ccd0f09f3101c27ccd5f09f335dc27cc51d09f30c8427cc34b09f30cbc27cccdb09f333c427ccd0b09f3101427ccd5d09f335cc27cc51109f30cd427cc29509f3385427ccdab09f319f427cc55d09f3006c27cc56509f30b1427cce1309f3100c27cce2b09f3126427cce4309f30c5427cce6109f30c7c27cc00109f3143427cc2bb09f338fc0a2ce5d028913460cb84d1815608a2252c4ad094b132c25244ad872a12b225cc4d509731bf456141ff853e07fe00881ff804e07fe1f581ff852607fe23681ff9a2607fe26081ff9ac607fe6bd81ff8b1a07fe2b181ff8ab607fe67481ff99c207fe67a81ff9a1e07fe20381ff9abe07fe6bb81ff8a8e07fe2b081ff8ace07fe70b81ff8b2a07fe17281ff99e207fe68581ff880a07fe6ae81ff9ae607fe29581ff8abe07fe14a81ff9c2a07fe71781ff9c8e07fe08681ff8aba07fe2b281ff9c2607fe71581ff9c8607fe73081ff800207fe25c81ff9c4a07fe37081ff9c7e07fa086c3eb021912e614f84b9804e12e600884b988da12e614984b987d612e62c784b99a2612e626084b99ac612e66bd84b98ac612e62ad84b98b2212e667484b999c212e667a84b99a1e12e620384b99abe12e66bb84b98a8e12e62b084b98ace12e670b84b99c5a12e672384b98b0612e617284b999e212e668584b9880a12e66ae84b99ae612e629584b98abe12e614a84b99c2a12e671484b99c8612e673084b98b0212e61dd84b99d2612e62bf84b99cba12e671f84b99c4a12e670984b98aca12e62ae810d8a220436285810d9b06043618a810d821a12e6201849888f71b745654011804e00463538010804f0a7c013c02708f7337c23dc47b09730434561447b853e11ee013847b99be11ee350847b89a233a2149c4f905272b2c149c29308f712e456640119a2600420b3c47d0c41056e0ad816782ce11ea2e4cad30b9328142e44441958a11063d384408d9f1b3c372c03f08cd1ace38f83528d530394354cac50d531ec4354c71906a50f5656a83d48ad72afc2b5cad30ad723542b5c5f30ad71db42b5429f853e1a9664d86a581ce3262332c3210ccb0d2c332c3270ccb31d4332c67d0035070e0e18016897312e4332c6fb15790a960a582a582860a96152835e8ba30e0406845a995aa16a653284868b3f03942cfc381075515e61bf841886370c6c2bcc6a71a151536717854d9c8e1536724854d9c6a15363728e288a4f1624293c33d0a4f3bdc3a045178b12145e19e851787f6145e77b85179de6145e2ce85178e5e145e29e851781d6145e2848f748a27199c289c8cd05f90c3604a830c899321f4264c9b913f112060c684bc83ff396c0ffce5703ff0d140ffc34303fd11b6746846d861e3a2a232c7b1081511763d286f8831706540e0417f958605fe514817f831605fe0bf875a88432b54210c48108432de41b240db8d4a2b52054c0db015305ac054c0a9083d105671284158afe10567228e5a87c30e241f0c93507c30c3c1ec43a78f8610821bbc3a7158900be560802f805e0dde562837781ca0dda13acac504eb09d411b437786ee0f8601783e1830a2b121bbc02f06ef06cc137421b8a4e1d820f9c59f0de907ae3408ac283cb10d40f2c4e308c106d655f81b595a606d645f81b58ba606d60d0834c80872b4c021c8cf084d00d63de822a8033007c00ccae9003100be569802f88da00be021802f884e00be4c1802f88da00be0da802f83ca00be021802f83d600be0f9802f835a00be0d9802f805e00d61d98035885a00d612f803583ce00d60f48035958600d6234803581fa00d6270803584be00d60c4803588d600d60c28035886a00d618180358e9200d628b8035883200d6066803582ae00d601a821b8cca08aa0f9cad303e711b40f9c04303e707e40f9c5fd03e7109c0f9c02f03e72b0c0f9c1e503e706cc0f9c1b503e711a40f9c13303e704ec0f9c0fd03e700240f9c21b03e72b2c0f9c45d03e700f40f9cabf03e72af40f9c5d103e7181c0f9c52d03e71d840f9cac103e7094c0f9c06903e713240f9c5a903e707cc359421b95a6086e021821b88da086e4c0842683d711b40f5cad303d7010c0f5c3b303d710b40f5c5fd03d700bc0f5cac303d707940f5c1b303d706b40f5c46b03d7039c0f5c77b03d709a40f5c1e703d707ac10dc45d043704cc10dcacb04372afc10dc76f0437) (ReplayFast.packedGroup 6 0x336c06cccf101b3344406cc31d01b310ac06ccd7b01b3151406cc31b01b316dc06ccd7701b3147406cc33701b3159c06cc2fb01b30cb406cc32501b30c6406cc68701b335cc06cc51101b30cd406cc29501b30e2c06cce2f01b3391c06cc55d01b3159406cc64101b338ac06cce4301b3398406cc58101b309c406cc01101b30ce406cc55b01b3165406cc58301b30c5406cc31f01b3143406cc0d902a70aec0a9c29302a739740a9c57f02a709cc0a9c58902a73bdc0a9c0ff02a73bcc0a9c33d02a718340a9c34102a70c8c0a9c26d02a738740a9ce1b02a70acc0a943d587020f523a1c3bb07f51d0615d87419c8a1d0614987419cc21d0232ccac30cb3196411a47418002051239ecaaf0b4d1c6605c82288e1f3894387cef30e1f38fc387c33d0e1f395c37ec5750c19192e533864a8df30a541c546f58cce0d42364c6410d931014364c5650d931a1c36440ad98ba02b60568c5a8daf2b1436bc0b306a10ff667483fd9a160ff620283fd8d0e0ff66b983fd8a560ff608683fd8abe0ff62ae83fd852a0ff62b283fd87160ff632086f881b30ff406cc2bb01b31b2c06cce4501b1055656a815591f217aa0a9cd0302a734040a9c15502a51a9620286868d432b54350ca5f08411a3e2b2864082a7054c56c459f819e167e58380c88b1f11d42c7c4050b1f1a1c2c7cd730b1f14442c7c3350b1f0a542c7c38b0b1f0eec2c7c6410b1f1594258c32b09630c7c258c6a708db126418a401980322af2200c06102d50eae15d83ab9c8a0eae14983ab9cb60eae0a083ab9cae0eae13983ab8aea0eae2c483ab8c1a0eae77b83ab867a0eae77983aa86fb0df436a43ab9e8603fa00fc01f075708dc1d5c01f07572b141d5c24b07571d5c1d5c60707572af41d5c093075709841d5c30307571c6c1d5c0610757033c1d5c20b055b06240b941eb95a607ae4c18042803f1d5c00fc01f03d70ab40f5c38103d7181c0f5cabd03d7024c0f5c59f03d701840f5c3ab03d72b140f5c0c903d707ac200c269080308740b942ad95a60ab600f82ad95aa0ab627682ad93720ab625882ad86d20ab63d782ad958a0ab607283aa85270a4c156432f8d4a0cba1fec29307fb11b420043eb88da0ff215ac46d05690cce149833387d60cce352833284db0fac136c6a504db0a4c136431787d60c5e3528316864b1a9419242c18d4a0b02196c6a506590cfe236833e823f1a9408f42c58d4a0b12005c29300150ffe14983ff87d60ffe35283fe86470a4c191426b87d609ae352826a85770a4c15d458588da161211cc3eb04731a9411c455b8526156a18ac3eb06290046008858f87d6163a343c3eb1ab919061498e128c1b11b47484027804e344a14fc29f19c1180e0138d148b6f0fac6af442b87d6358a1c5c2931c290bee1498e1684e711b4749427188da3a52129c29f19bd07ae07281eb958a07ae3d681eb8e360d4a0cdce430337389406cce610d41003655e800d88ae003622a800d88a600360068018803f007c06ccac501b303640cdc0e503372c4c1384039957a00e601c842a803f066c00fc59f003d014e1d0893c803f036400fc19b003f181c00fc093003f1d5c00fc687003f0e0400fcad3003f094c00fc419003f0d4400fc40d003f190400fc269003f108c00fc435003f10ec00fc173003f07ac00fc01f00a72b2c029c6fd0c91007e55e801f807a007e00f805380a609ce11d82738c8a09ce3a5813883d716940f5c1f11585066e569819b8c0e066e55e819b8c1a066e301819b95aa066e4dc819b8f5e066e504819b8906066e1c1819b8c92066e11a819b9596066e45f819b8e46066e17d819b9586066e261819b9306066e01e819b83360eaa0f2c0b30819066e134846681b307ac06cc59f01b31a1c06cc19b01b307ac06cc38101b309cc06cc60d01b3180c06cc09301b3094c06cc41901b3032406cc1e501b3190406cc35101b3103406cc26901b3108c06cc43b01b305cc06cc38b01b30d7c06cc74b01b304ec06cc0d701b303642aa438b881a0e2e0b9838b8c820e2e1c585b78b4a16de36b85b7878e16de56185b7821616de02b85b784261df20f2c09303cb0e040f2c41903cb03840f2c0e303cb03240f2cad303cb181c0f2cabd03cb1eb40f2c75503cb1ebc0f2c64903cb11840f2c6f503cb02ac0f2c0af03cb07942dbcacb0b6f12442dbc03d0b6f005c2dbc5210b6f0a142dbc62f0b6f11f42dbc0fb0b6f0f8c2dbc3d109e114860c485218e3e14861f98521815204ca1c5cad3071728241c5c68f071708d41c5c8f3071729742db41eb84e607ae56a81eb8f5e07ae4dc81eb8c1a07ae30181eb871607ae47981eb846a07ae29081eb81ce07ae13481ea8a430e2c290c38907550e2e56a838b8f5e0e2e2f5838b94122b4a0f5cad303d728240f5c8bf03d71c8c0f5c1eb084d066e301819b8716066e1c4819b91f2066e0cd8521812614863438521883214861de85218a421c3e02b870f88e61c3e34785528b6f26e42dbc7af15350e2e139838b8cce0e2e43f838b8c1a0e2e301838b81260e2e343838b8b6e0e2e1c0838b88320e2e1de838b95a60e2e467838b927a0e2e1c5870f8aa61c3e23986fd80ae1bf650483c68b6f2b542dbc9b90b6f1ebc2dbc5b715a51bee3d6840e84e72b14139c0e504e51be671786f98ad20eea37ac3c70deb02fc2304415957a)) (q (ReplayFast.packedGroup 6 0x199639d823482ff05fc34c45818b0209c2303cde30c0f2b14303c7bd0c0f36ac303c0270c0f1304303c42b0c0f35ec303c5450c0f1584303c5670c0f0bec303cc4d0c0f2afc303c4d50c0f1994303c32f0c0f0a7c303ccf50c0f343c303c4070c0f16dc303cd770c0f1474303c55f0c0f0a54303c38b0c0f38bc303c7290c0f174c303c5b10c0f1db4303c7690c0f17cc303ccd30c0f2604303ccdb0c0f38dc303ccf10c0f391c303cd0b0c0f397c303c4050c0f1604303c6870c0f09c4303cd730c0f1444303c55d0c0f1594303c6410c0f181c3dccc7705891ede2b382fa8df7297437dca5b0df506ee56681bb8c3206ee30e81bb893e06ee38981bb837612223dac0630b1d18462e686108f671d143d9cb6b0de11eb603387ad82d61eb621e80508f53110c3d4c6f30f4703040b5470582d61c1621d80508af715ec55e46b5887a1a521a5c8850d690b8e6d582e399d20b8e33e82e38ade0b8e1a582e3865e0b8e14f82e399ea0b8e30182e389820b8e21582e39af60b8e00d82e3858a0b8e17282e399e20b8e68882e3880e0b8e2db82e39aee0b8e2a382e38ac20b8e2b382e385f60b8e28e82e38abe0b8e14a82e387160b8e71782e39c8e0b8e00882e38ac60b8e2ad82e3959a0b8e73482e28d7b09dc35ecb5d085113ee66984fb99a213ee35e84fa8df7127c37dc17704791b7601b82ce863b38bc18ece47063b000418ec6b1063b0fec18ece2b063b0c7436ece430dbb08ec36ece610dbb0ac436e449d893a14d2370c57d01b119ce07385d28cc31984339c6190ba5191e3828ac28b0706540e040018b06000600086478dc2397a306c8d505f915d6569857591aa19ca293cac30a4f08ac293c5350a4f044432341418576050614981419c8a050672e81419cae05060a085278aea149e13985278c1a149a30fcac50c3f199c37d45cd8c3e17323d0c2290f4302c4051479f91de1e7e47a82348f3b1ac43cec2590d051c2e1c4870a8f37087c6d5439d873a17ca3ccc1830f33050c26b462b8eda2b0a2ebca050bad0df679b837d8d060df64e8837d8d160df2314c0270c531304314c42b0c5335ec314c0110c531514314c3390c53156c314c2530c5315bc314c34b0c530cbc314ccdb0c5333dc314cd0f0c53101c314c5b70c5335dc314c51d0c53157c314c2950c530e2c314ce2f0c5315a4314ccf10c53342c314c4050c531a1c314cd730c531444314c55d0c531594314c6410c5338ac314c3bb0c533924314c7410c531434314c31f0c530c54314c4990c53100c314c2c50c53006c314cc350c5330dc314c6290c5718ac342479794b61e5e4d384c48d431e9c35046cb8d960ffa3c8c52701d51e36057878d829608b23c5c29d01b11d563aa8ef28af3019c2bc45d792fe175e4e285d68f1306242004097812e1e2604d80cc8f0f2b143c3c0e70f0f0d543c3cb6b0bf11e160e5813c8783024c1e0c389078323e41e0cacd0783019c1e0c3c101911e0e79c85ac88f722ec1e6443980ce10e623d8439878a10e21feccd307fb1c3466842e39b560b8e2ca82e399d20b8e27c82e387fa0b8e17182e0856b39a415ac583056b1ac415ac3fb056b2b3415ac3a505691e061a5832e882f105c569477f95aa1dfe4dc81548e0f074c11a42998e360a660308299855a0a66109859e80170044005cdab00171564005c6a70017009c005c4c1001710ac005cd7b00171514005c5610017002c14ccce9053319f414cc56f05330d2c14cc32f05330a7c14cccf50533343c14cc407053316dc14ccd770533147414cc55f05330a64383c2fb0e0f0a54383c38b0e0f38bc383c5690e0f3d0c383cad30e0f109c383c41b0e0f27bc383c9770e0f38dc383cf390e0f391c383c3fb0e0f3134383c01b0e0f13e4383c2c50e0f1cfc383c2e50e0f143c38344c993021322303ce2b0c0f0044303c5590c0f009c303c4c10c0f10ac303cd7b0c0f1514303c5610c0f002c303ce2f0c0f15a4303c49f0c0f1da4303c5b10c0f334c303c3bb0c0d1df60b9877d842603423bdc3cd15791dc607c8e4e8edf393c1dd476396a6116a15ac31d056b0ad411d475b83121d6e2fe81328847018421142ad80c20ab23abc43d0eaf10dc07e471195aa1c4647887108c0f181c1d546e58dca2b4a3aac6fd06791d2656287498f9617ea2d6c4f907f5105e510841689df026c277437386e616b23a3c35f0459181e28686078806181e236831e8aff0cbc2bfcc7706950e1e2bf827280c70b14201401f870e007e3aa801f8c0e007e55e801f803e018e566806380c61d1e04987478c921d5a1c3c3870e8f181c3a3cabd0e8f007c3a3cacd0e8f018c3a3c0930e8d0e1e3038387957a0e1e00f8387959a0e1e031838781260e1e39a83878eb60e1e3a483868eb7024c3adc01f0eb72b343adc6070eb72af43adc0630eb72b4c3adcad50eb728243adc6490eaf07cc565426f81ce09be333826e8e932b143a4c2690e93103429b473581ce1cd23a3c0e5045d1cd61bf841883cb0794562470799e20ff237acac50deb199c2d243418cce1c1a18ece69063b2b3418ec0a5063b0b8c18ec6b10e850c6e37a8ac485232b34148c43d05230a4417941e1888a0782159c5b10e85054e72b81538afe054e2ba815384e6054e30681538b12054e19e873481b3094c06cccf501b3180c06cc32101b30d2c06cc32f01b3) (ReplayFast.packedGroup 6 0x1e5c2ea4081810202c64678ad28103130c040c07d01030624040c6d101030204058c71b016304cc058c03f016309bc058c9f7016327cc058cad501631a5c058c45b01631754058c1c10163188c058c3c101631314058c93d01630734058c2990ef5020603e80818312112203ec4c300fb2b5403ec78500fb159c03ec05700fb0b7403ec1fb00fb2b4c03ecabf00fb260403ec8cf00fb281c03ec66700fb0c6c03ecacb00fb096c03ec5f900fb1ec403eca8100fb2a1403ec7c700fb1f2403ec0b100fb024c03ec08f00fb023403ec1a300fb131c03ec49d00fb175403ec72900fb2af403ec07100fb00fc03ec5c100fb1eac03ec4a900fb0dfc03ec67500fb0d2403ec3e500fb020403ec07d02bf02dc0afc27d0e8d02c63e580b1957e02c646780b1837202c624680b1832e02c60af80b180ce02c61e280b186fe02c62bc80b18b3e02c61e780b1877a02c6058848b8432122e109848b84f6122e119848b8b4e122e0b6848b89161ab20afcabf02bf199c0afcacd02bf21fc0afc93d02bf0e840afc75902bf2af40afc06102bf00f40afc41502bf167c0afc21902bf057c2a84759957e1d66244875983921e4234ac7630e510b7655f82dd8ace0b7602b82dd8dee0b7655e82dd8f0a0b763ac82dd89860b7656a82dd8cce0b763cb82dd86520b7616e8695836e1a562ea86958ba61a563308695812a1a5604686958a261a562638695807e1a5616386958b821a5631186958c2a1a565658695826e1a5618d86958bf21a561df86958f621a5654086958f8e1a565698695940e1a563948695800a1a56119869586921a563d586958d2a10e23d5cacd0f5721fc38a4695887a1a523cbc8cf15a5159e3c2856795aa159e2b3879783f61e5e56987978dca1e5e55f8797919e1e5e56587978cce1e5e29f87978bf21e5e3b6879788b61e5e2e9879796a61e5e3a88797959a1e5e43f879791f21e5e4dc8797927a1e5e2628797874217922b3cabf0acf1e142b3c6670acf2b4c2b3c53f0acf233c2b3c7970acf024c2b3c7c50acd1e5e3c2879783821e5e0cb8797895e1e5e324879795961e5e5698797919e1e5e29f879788e61e5e333879795aa1e5e3cb87ab8bf21eae12187ab8eda1eae3d587c388b61f0e2e987c3807e1f0e5a987c3957a1f0e3a887c380c21f0e56687c3802e1f0e47c87c3850a1f0a3e6cacd0f9b1ca43e6c49f0f9b1d8c3a847c3898a1f0e27687c388fa154a3d5c3b10f570d5c3d5c1570c051e5e0c2879781ca104a3c8c7290f23127c3b14785958a1e1607287388ee327f43b8c4530aa11d664c18ad28e9b06141d8474195961d0671b87418db61bae191851a8c8321fc4fc449d812a1276046849d83461272301c2130b3d16de27684c48b0b08c437540e981d20c0a141c28308f913062948abe885708540dc440792161c92201c6f71579096e125825b84b617e2139ce5d04e709cc201c6fd0f210fde10e8552867f395c19fc7550e5d0cee19f833a868b16141fb4027804e101a1a1c603080d0a7e14f8cf685cb0a7c67a425384a633d2162c2c505c9047e08f8402850f0a1c3204271868a09c2139c34304e5101e260842a865f101c2db4327864e0cba1bec37d1e7115b62b68ac08a431c6c29041c5838a1e122d6c5ad158908be1178ac08cc3198455f45798af22b02156c71b0559192e3d5864a8d9f1d6456946bd8e9a2afa16ac0e705a9111e221844684bb182412e46a18d7a2afa343c6a115a919ee3d784be87ab0f5456a459f8b3e2b0201cc1890d9d00ce0198038844f093c113426184960982308c9770c2326d44fc45ad8f7a16b63d3830283372b2c0cdce3703371b6c0cd456d89961a7a1f0c0e707c32b0c1f0c7cb07c32b4c1f0c77307c328841f0c35907c318d41f0c42f07c317241f0c17707c325b41f0c23d07c3269c1f0c79707c30f843054565957a159672885658aca1a122b3c5d30acf1db42fc45658ada1596426856590a20dba27dc77105c10fae71783eb9c8e0fae27c83eb87d613ee33d84fa8a5733a4295c79d0a570ff42d644058f7a101217dcad505f7297417d40bb8c6602ee05d8224894f1f0c202c7a706050e2e2d88610862f1b6c18bc2a7062f132c18bc05f094d0bee47984c485e726e41f442958eae1b1212ec8c904b907fe56681ff86fe07fe56681ff80ce07fe18582f2821b33a4086c253021b33d4086c603021b1304086c42b021b35ec086ccdb021b33c4086cd11021b101c086c5b7021b35dc086c547021b342c086c405021b1a1c086cd73021b14ac086c337021b159c086c2fb021b006c086c2c5021b04340ffc33503ff0a540ffc38b03ff38bc0ffce4703ff00440ffc33903ff156c0ffc59503ff15740ffc1ff062f159418bc6db062f190418bc233062f38ac18bc741062f001418b47c595a61f1633387c5919e1f1621387c5859a1f1601f85d48f77017431946d3959a1b4e26186d393021b4e09d86d395961b4e3ab86d38da603f21adc04306b723e41adc45106b70d6c3ddc4c30f772b343ddc0bb0f7704ec3ddc75702d51b4e56686d380ce1b4e08d817486330c64343434b86962b2a094c1290da508be033822e8f7315ec16047698c520fea2d4cad50b531e9c2d4469983321a6623f865c862f143418bc235062f15ec18b466585c60fea0facabf03eb17140fac98103eb07d413b44db89b6))) (q (q (ReplayFast.packedGroup 6 0x15c154cad505531e9c154c3b1055317ac154c451055306bc154cabf055317b4154c1eb05530d6c561427f95aa09fe038827f83ce09fe3d3827f831209fe0c2827f8b762afa0f4c1e703d31c6c0f442318cce17ea0f4c1e9046301c4118c0e50f0d07a611881e995aa07a603881e983ce07a63d381e983d209fe2dd8abe83d301c40f4c1e703d32b540f4c7a703d307ec0f4c27903d3092c0f4c1e9157d08c656a823180e208c60f382318f4e08c60c282318b762afa0f4c6671005079e56281e781ca1ce20afcad502bf23dc0afca070d8102c604681c081471a84051c47b08b50206115808186ba089203ec50d028101c656a807180fa01c65618071831a01c60f8807180e202062218081937202061d88081937602063a68081959a02060c48081958a02060338081890202060e08081878a020602b8081957e020633380818a2602062c2808195960206239808183d2020607e808181aa07fa038cabf00e301f4038cac300e30204038cad300e3233c038c4b500e3024c038c5af00e301c4051c481014717f401c407195aa01c603e8071958601c60408071896a01c6333807195a601c64678071812601c62e98071812a01c60f88071831a01c62c28071862601c62398071814601c60f3807180e202c604c80b18a6a02c647b85b6810301f4040cac3010307c4040c18d01032b54040cac501030ddc040c23101032b4c040c8cf01030204058c09301630254058c0b7016319cc058c229016313b4058c313016311cc058c4c50163079c058c8f70131020625a8ac280fb2afc03ec07d0103233c569407d80fa020656a8081810202c6058815f80ae057e0af827f831209fe1d8827f84fe0aa656982a985de0aa62f982a9885a0aa61548329957a0ca6156832988460ca604783298a020ca60dc832984060ca610a832986d60ca60298329959a0ca63a88329887a0ca656583298d360ca644284fc80a721fc029c8f900a50aa62f982a9885a0aa656982a9940e0aa602b82a98e360aa60c482a987620aa616e82a98d8a0aa603382a9887a0aa621b82a98dd20aa60b982a984760aa618d82a981260aa604a82a9811a0aa628982a98ba60aa639482a995960aa631282a9800a0aa611982a983ae0aa61a482a985520d1a18dc1b90637084c2cf427f82be09fe0c4827f958a09fe0fd844882bf02c40afcad502bf057c13fc74d04ff2a0418d415f8102057e03e815f82be09fe0fd827f8bf209fe569827f873a09fe17a827f807e09fe55e827f811e09fe030827f8c8209fe00b827f959a09fe13f834a82bf02c40afc05702bf02040afc07d02bf2b540afc6f702bf2af40afc15f06530ca41d0c1b7074317541d0c4c1074300fc1d0cad307430bd41d0ca07074317e41d0c80307431d141d0c2dd07430b1c1d0c3ef07431ec41d0c06701510bd62f982f58eda0bd6380839c85bb2b3416ec87f05bb23e4140c7591279073630e81cd8b7a116a0afcac502bf039420540b180fa109a040c0e70103199c39c407d957e01f603e808193ee02064f980818da202060c480818986020656a8081810202c60fd80b1958a02c656980b18e2e02c638d80b18e4202c633380b1930202c646780b1959602c6058815f940e057e0e6815f927a057e0af828181260a060478281812a0a0604682818baa0a062e982818e520a0655e8281807e0a060dd8281800a0a0609c82818d8a0a06033828184660a0621e82818dd20a061a48438839b23c40e6c8f90f99057e058815f80ae057e0dc815f8332057e246815f8102057e569815f95aa057e503815f947a057e4c0815f9596057e03e815f83f6057e562815f8e36057e467815f8cce057e0f8815f93ee057e4f9815f8312057e49e815f880e057e1d0815f822e057e2fd815f890e057e121815f89da057e0e6815f8aa2057e2d3815f8e52057e24f815f8772057e06e815f88b6057e11d815f807e057e5a9815f8746105208bc71b022f1c8408bc717022f062408bc7e7022f0a6408bc4df022f2af408bc1bb022f019c08bc60302e502c604080b195a602c64c080b1959602c603e80b183f602c656280b18e3602c646780b18cce02c64fb80b193e602c636880b1831202c626180b195aa02c623980b18e4602c629f80b1895e02c60af80b1898a02c649e80b189da02c60e680b1874202c61b580b18aae02c6058811786ba045e0498117811e045e0d18117835e045e11281178baa045e3948117957a045e01f811784ba045e29181178272045e56681178502045e1e1811681630204058cad301632b54058c07d016327cc058c1fb01632b14058c6670163233c058c98101632b2c058c7230163057c058c4c5016313b4058c53f016327dc058c4af016324f4058c3a101630dac058c47301631b44058c4c3016302c416ec1b905bb081416ec29905bb167c16ecabd05bb01a416ec06705bb16e416ecacd04fb204c3ac415f91e2057e47c815f91ee057e1df815f959a057e17a872881631c6c058c8cf0163199c058c18901632b54058c4c5016324f4058c4ed01630734058c3a101630dac058c557016302c40afcabd02bf0ab40afc06102bf082c2cf40b1879a02c62ea80b18e5202c601f80b184ba02c609c80b1959a02c607780b180ce18ca040c07d01031b44040c1890103130c040c26f010304cc040c03f01030204058c3290163) (ReplayFast.packedGroup 6 0x5d408dc11b0e7105d655f81758cce1ce207ec18f01fb05d407ecabf01fb00c407ec07101fb03f40bcc1c502f30e040bcc179039b2af40e6c6f7039b023c0e6c1fb039b06e40e6cac5039b17b40e6c787039b1e9c0e6c2ad039b08541e34179919e05e6072817982f22b120e2c071038b0e040e2c1c5039b124c55e41c5957e071646781c580e2071639c81c5870207160c781c58062071607e81c582ea0716379817990fe05e63338179814605e649e8179839a05e63de81798bda05e62fc81798f4e05e638b81798e4205e61eb8179888605e6244817983ce05e63ac817982f207162f181c58c1207163308ada814723bc051c8f50147127c051418f8062063e0c781c581ce07160e281e38236078e0728ac4838b2afc0e2c8cf038b01c40e2c18f038b0e040e2c031038b015c0e2c649038b2b2c0e2c533038b1c8c0e2c175038b03f40e2c1c503c72af40f1c08f03c700f40f1c06103c70b340f1cac503c71e1c0f1c2ad03c7087c06441c581ca071607381c590fe071646781c5958a07163c381c58e2e071639081c593e607160f181c596a607162e981c58c2a07163cf81c5927a0716349875881fb00e407e418f8062063e0c781c5838a07a608d8738838b2afc0e2c8cf038b01c40e2c18f038b0e040e2c031038b14cc0e2c983038b05d40e2c739038b1ecc0e2c7bd038b14dc0e2c1c503d307a413fc493157907a602b81e9919e07a639181e990fe07a60f4827f8f8a09fe300827d8c1209f63cf828083d31ef40f4c87f03d3233c0f4c5f903d31c5c0f4c72103d3078c0f4c03f03d32d4c0f4c75b03d3174c0f4c1af03d318540f4c41903d31e7c0f4c06903cf24f40f3c27d0b71078e46781e38b5e078e09581e388b6078e30481e38f3e078e0dd893c838b1bcc0e2c9f30bf1063e55f818f8cce19a20bacabf02eb00c40bac07102eb2b340bac0fd02eb03940bac03102eb2afc0bac07102eb2b340bac0fd02eb00e40bac175031f046c39c4175957e05d6333866882371c6c22e40fd958a03f62f680fd8cce03f63de80fd8f4a03f62fc80fd831214da01cc1850a6d00c6018803881332b0c04cc0fd0133078c04cc137013300fc04cc03d0133175404cc45b0133026455e4039958a00e6072873880632afc018c8cf006301c4018c6670063046c018cac3006307c4018c4b50063117c018c0310073024c01cc5fd0073161401cc0390ba90266304809882372afc08dc66702372b0c08dc1f10237233c08dc11b02eb12d40bac18d02eb117c0bac09302eb02540bac05702eb17f40bac5d502eb00e40bac5850f41046e55f811b8cce046e467811b80e2046e1c0811b9586046e0f8811b823605d60db81758a4a05d6260817585fa05d6565815f8f66057e21d815f886a1dd208dcabf0237199c08dc8cf023701c408dc38102372b0c08dc057023711a408dc533023711cc08dc9770237046c0afc7a502bf1c6c0afc3a702bf200c0afc24302bf15540afc15f02eb1024238415f9306057e0f8815f8f661b4a08dcabf023701c408dc05702371b9408dcacb0237233c08dc5330237260c08dc34d023717f408dc4690237199c08dc381023707c408dc7b30237139c08dc133023704f408dc6d3023714dc08dc0a1023710d408dc03f023700f408dc87f02370e4c08dc6330237118408dc12b0237116c08dcabd023701a408dc7a7023723e408dc25d0237068408dc48502371c1c54d40c380ae1dca051cabf01471c040514071818601c60f3807183d201c6038811b95a6046e13f811b82be046e56a811b8f4e046e388811b85aa046e55f811b8cce046e467811b8312046e38d811b957e046e0fd811b836e046e0df811b8126046e260811b85fa046e394811b9596046e561811b838a0aa2061c1e901870b54061c1e701872afc061c66701872b4c061c8cf01872b54061c07101871e9c061c8030187090c061c7bd01872b0c061c2a901870d04061c1fb018709fc061c1bf018706dc061c18f0187024c061c4c101870bf4061c5d501872b2c061c03f01871bc4061c279018704f4061c4670187030c08dc0c10237074408dc4c30237107408dc6450237133c08dc2df02371a6c08dcacd0237046c0bac0f702e90aa655f82a983f60aa637b82a9957a0aa60c282a9836e0aa632782a984f20aa604982a985fa0aa6154832981820ca62ea832995960ca60b98329858e0ca6088864485ab2b5416ac07105ab079c16ac7a705ab0b54194c1e906532b4c194cad5065301c4194c1e706531e9c194cabf0653199c194c5bb0653233c194c5ed065308c4194c44106532b0c194c24b06531c6c189c18906272afc189c1b70627193c189c4bd0627024c189c4c106270bf4189c5d506272b2c189c039062704f4189c64506270744189c3b706270ee42aa42d583e20b5656182d58bda2afa154c7a3036d0a4e15d829284ff2b5413fc07104ff079c13fc7a704ff0ec413fc18904ff061413fc5bb157d07a656981e983d209fe261827f80ae09fe213827f919e2afa0f4c2a903d309fc0f4c0e703d307a416ac05705ab2b5416ac07105ab079c16ac7a705ab1dfc16acacd05ab019c16ac16b05ab039416ac5e905ab2b0c16ac1f105ab1d5c16ac13b05ab1c7c1a842a984fe0aa656a82a980e20aa60f382a98f4e0b5213fc6f304ff09fc154c1e9055301c4154c1e70553)) (q (ReplayFast.packedGroup 6 0xd3410fc607043f1db43b141ff819207fe109816c83d30fd40f4ceef03d307fc0f4c0d50639027e55f809f813e07a60f1873883cf00c40f3c30b0949078e04481e395aa078e3d881e38166078e40181e38486078e0c2827881132b54044c0891589027e379809f860e027e02b809f957e027e56a809f8e72027e324809f9c6e027e565809f9a36027e674809f989a027e7a1809f9ebe027e7b8809f8062027e777809f9ad6027e6f1809f98ee027e08d809f812a027e046809f811e027e0d4809f8722027e09b809f959a027e733809f9372027e04f81e39586078e6c181e381fa078e26a81e38b5a078e10081e39b56078e25281e38952078e2ce81e38cfa078e18781e38612078e18881e38946078e31081e393f2078e30881e383ee078e1c481e3817a078e26281e389da078e10381e38452078e39f81e3847a078e12786e0813f2b5404fc649013f2b2c04fc137013f2b3404fc9b9013f023404fc031013f027c0f1c1e303cf128c252409f95aa027e018809f813e079e25481e78b5a079e31081e78712079e05e81e78492079e35f84c483c72b540f1c9b903c700c40f1c64903c72b2c0f1caa503c712a40e6c4c5039b0e24310409f811a027e018809f894a027e254809f8612027e188809f8c42027e1c4809f818a027e265809f898a027e0b6809f891e027e276809f8296027e128809e826f00c409bc37f0cdd046e56a811b8e72046e6f1811b80ae046e324811b9596046e68d811b9e86046e7af811b9ee2046e018811b8382046e117811b9cce046e25f811b9586046e6c1811b89aa046e2d6811b8d4e046e0cb811b81fa046e06e811b894a046e4bb839681fb2b0c07ecad501fb0f841f640dd860e037671b80dd9b5603766b580dd804e03766bd80dd8a8a03762b080dd8f6e037667480dd98ee037619080dd8f02037617280dd9a1e037619780dd9aee037628e80dd8abe037637c80dd9c5e037672380dd8cfa037600d80dd858a037667880dd9a16037635280dd9ae6037628880dd8aba037634780dd9c56037672180dd9cc203762c080dd802203762ac80dd8ab603762ca80dd8002037656580dd8062037677780dd840203761fa80dd8b3a037629580dd88de03762b680dd8db603760cd80dd9c4a03761fd80dd9c7e037634180dd9cba037636f80dd870e037603180dd8b12037624c80dd9dee037618a80dd81fe037618f80dd9de6037628680dd867a03763a086fc81131ec436b407399b60a7a018c03115a501c621a807189c61492029c07300a70e940cd4039811200e604885a6806301c4018c4e10063014c018c1fb006300c401cc449007306140294031807200c60388031870200c601880dd823603761e380dd80a603760fd80dd8e3603763d880dd9006037612180dd81ba03f6072827881bb061402940a3837e028e0ca80a38476028e32280a38e9604da01ccabf0073199c334403180e200c608d803180a600c60fd80318dee00c655e8031957e00c60188039919e00e601c80a3830a028e0db80a3959a028e13780a38126028e29480a38c1a028e3d480a390fe028e05180dd8baa037656580dd83ce037616380dd827a037603480a880a72afc029c05301bb01c406ec11b01bb2b1406ec66701bb2b1406ec38101bb103c06ec7b101bb13841e34053957e014e56280538062014e038805380a6037637a80dd9442037627080dd957e037603880dd8702037608d80dd878e0376544853e80a701c4029cabf00a7233c029c03100a703f4029c11b00a7199c029c38100a70714029cacd00a70734029c4e100a70f1c029c52500a70e4c029c05301bb10ec06ec1e301bb2af406ec08f01bb135c06ec1b901bb080c06ec35f01bb154c06ec0dd0aa1078e56681e3919e078e12e82dc839b21fc0e6c667039b06240e6c745039b1f2c0e6c4e1039b092c0e6c61b039b14940e6c393039b1abc0e6c053039b10ec3b841c5887e071627085248257092c095c5a70257134423e411b957e046e07e811b80ae046e018811b80e2046e257811b823604ae270812b8a7e04ae239812b88d604ae09581c5838a073611b81cd89a2073623e836a838b01c40e2c4e1038b2b140e2c71b038b17e40e2c24b038b169c0e2c4d108f904ae55f812b919e04ae038812b81fa04ae02b812b806204ae257812b823604ae1c0812b8c9204ae565812b8a6604ae4c1812b89c204ae239812b8bfa04ae235812b88d204ae09581c583f607160d781c5958a07160ba81c5959a071643f81c5872607160c781c5838a073655e81cd89ae073601e81cd80c207361af81cd827207363a581cd841603220e2cacd038b028c0e2c1e7038b24f40e2cb59038b1d640e2c6090a4504ae09581c5958a07160c2827482572afc095c8cf025701c4095c0fd0257015c095c031025712bc095c11b02570e04095c64902572b2c095c5330257260c095c4e1025714fc095ca29025711cc095c5fd025711ac095c469025705d4095cacd025721fc095c3930257063c095c133025700fc095c03d025716bc095c12b038b09f455e418f8312063e3a2818f93fa063e12581798d5e1a6a0bac4e102eb14dc0bac74502eb092c0bac5a702eb134423e411b81ce046e333811b958a046e0fd840a81fb2afc07ec03101fb03f408dc1750237039408d4175958a05d63d285ec823703f408dc0310237) (q (ReplayFast.packedGroup 6 0xa04083c621020f008c083c39f020f1114083c0fb020f2b64083c009020f041c14bc6ed052f088c14bc7e707e10a0656a828187120a0628f8281898a0a0624482818fce0a0633d828184421bb202cc31100b30c2402cc44300b310b402cc13700b3188402cc02300b30e7c02cc44500b303ec02ccad900b32b0c02cc0f700b3016438e40f581ea195213fc03104ff192413fcacb04ff0c4413fc30904ff0c3c13fc04d04ff110c13fc42704ff10bc13fca0104ff232413fc42d04ff027c13fc45304ff04dc13fc62104ff008c13fc0cd04ff0e7c13fc44504ff03ec13fcac304ff03dc13fc2050e3904de1c48137875204de262813789da155a08dc03102370dfc08dc30b02371bbc08dc06702370d8c08dc0d102370b9c08dc07709dd02ee02b80bb810e02ee55f80bb8c9202ee56580bb843e02ee09e80bb817e02ee22180bb826e02ee08d80bb812a02ee0d480bb84fa02ee17f80bb88ee02ee22680bb888e02ee05080bb822202ee07b80ba82372afc08dc21f0237313408dc11b04ff09e411b409d8c920276565809d884e027210fc057043f021c10fcabf043f192410fcacb043f02fc10fc443043f062410fc159043f061410fcc4d043f04dc10fc11b043f025410fc1a9043f0bfc10fc477043f113410fc447043f03dc10fc21f04fb2b5413ec03104fb1e9c13ec38304fb12a4310421f8062087e112821f817a087e31084a88277081434d405b95aa016e018805b8f4e016e210805b94ce016e26984a4801f04ec007c133001f016c00741e9806207a624881e988f207a61f1839481ab03540f4c29703d30a8417f4089806202260cb84a4810f0224043c08703d306240f4c71f0891021e02b8087957e021e04480878c92021e56580879306021e213808786b2021e46480878862021e217808783d2021e043821f8126087e04a821f811a087e047821f8352087e55e821f8b86087e0ff821f81ce087e072821f8bf2087e214821f958a087e125821f8eda191a0ffc03103ff2b540ffc6ff03ff2b340ffc9b903ff27e40ffc30f094907a64c181e995aa07a64dd81e98d5207a64fc81e98b1a07a62f58464810f2b54043c649010f2b2c043c983010f109c043c8bf010f10bc043c1c1010f0274043c0e7010f0394043cb07010f17e4043c1ff010f0634043c069010f019c043c061010f2b0c043cacd010f2af4043c08703d31dac0f4c76d03d326e40f4c63903d3170c0f4c5d703d31b540f4c42903d31a2c0f4c3cd03d316640f4c23d03d323cc0f4c20d0bc10276018809d95aa027637f809d959a02764dc809d93f20276187809d832e1292044cabf0113015c044c0310113022404ec189013b112404ec423013b1b1404ec71b013b192404ecabd013b2b2c04ec16b013b05c404ec069013b017c04ec05d013b02740f4c0c103d303140f4c62109510276183809d806202760c4809d8892027638d809d80ae027656a809d8c920276565809d87e60276025809d80aa0276566809d98ee027612e809d9a360276733809d876202767af809d9ee20276777809d9ad602760e0809d813e0276100809d87ea027604e81e98b3a07a607281e9960e07a607081e99bc607a608c81e9829a07a625f81e98c8a07a656181e99b0607a609981e989aa07a600581e9806e07a61ac81e98c5e2b6208cc0e702331e9c08cc5e9023318b408cc26102332b0c08cc4450233074408cc39b0aa5027e17d8724813b066404ecad5013b2b3404ec189013b0ec404ec031013b084c04ec4bf013b080c04ec197013b085404ec0cd013b2b0c04ec4a5013b0e2404ec383013b0ea404ec30f013b131404ec489013b16e404ec7e7013b0dac04ec221013b20543764089957e022656a808980ae02260188089813e0226073808981ca0226583808981c202260718089958a0226044809d8f0e0276324809d8bf20276565809d84960276336809d83d20276060809d816e02760d4809d82d602760b6809d82320276114809d830602760a3809d8c8a027604e821f9372087e254821f89d6087e186821f8692087e317821f87c6087e56c821f861e087e155821f806e087e4fc821f87a2087e169821f81aa03ea04ec031013b2b3404ec30b013b0bdc04ec09d043f0c3410fc349043f12a41f141e9860e07a602b81e9957e07a656a81e9806207a604f81e981ca07a656281e98c9207a671b81e99bc607a63c381e99b5607a66b581e9802207a604481e99a3607a635381e9804e07a66bd81e98ac607a62ad81e999d207a663b81e98cfa07a62b781e98f0207a617281e99a1e07a619781e99aee07a62a381e98ac207a63db81e98b2a07a656581e981ce07a62fc81e986a607a607181e981c207a658381e9989a07a67a181e99ebe07a67b881e99dde07a633d81e9838207a62c181e9958607a66c181e981fa07a60cb81e989aa07a63e481e98a3a07a610081e9803607a62af81e987ea07a62ce81e9858a07a637c81e999e207a668581e98d4a07a66b981e98a2207a62ae81e98d1e07a60f4821f9372087e0ff821f80ce087e030821f9cce087e55e821f843e09f61ac827d8c5e09f613a827d861e09f643b827d910209f61f1827d87d609f623e827d87f609f623786b084eb3d0c13ac9f904eb184413ac96d04eb092413ac1ef04df143c137c6830e85092611e82498e7e1b8210fc25d043f) (ReplayFast.packedGroup 6 0x2ee29e80bb9eea02ee2848f5e80730c1c01ccad5007331dc01ccde300732af401ccacd0073041401cce670073313401cc08d007300c401cc09500730e4401ccf7100733bbc01ccd6b00730c0c01cc25f007311fc01cc201007312a401cc3730073188401cc4b9007308cc01cc3890073141401cc0bd0073122401cc4ed0073088401ccc5b00733d7c01cc5a7007300e405dc23d0177167405dc48f0177037c05dc57d01772b0c05dcd830177101405dc6df017736ac06c40b1806202c61bf80b180ce02c603c80b180ce02c61bf80b18cea02c60c480b182e602c610980ca813b2afc04ecad5013b013404ec09d016300c4058cb0701630394058c0e701630ec4058c9b9016306dc058c1bf01630d5c058c189016309a4058cacd01630254058c60d01630204058c5f901632a04058cacb016311fc058c30b01630854058c3e30163169c058c359041d027656a809d809a02761d8809d937202760df809d86ae0276566809d82ae02761bf809d8426032a044c03b08f9021e3d8840c8103065c23e407b876a01ee187807b81ca01ee073807b8bf201ee4fe807b88fe01ee0c5807b88a61a3202cc18900b3061c02cc4c90c1d01461dc8654809b0134028cac500a3039439c404d95aa013602680518e3601463d88051957e01461a981e2809b021c026c0bf009b110c026c057009b00c4026cabf009b1924026cacb009b0134028c71f00a3260c028c43100a31364028c42700a310bc028c4f100a30d64028c05100b3039c02cc0e500b32c1c02cc0e100b3038c02cc5f900b30f8c02cc24b00b32aac02cc4a900b3070402cc18b00b3065c02cc69b00b311f402cc0f700b3085402cc21900b301ec02cc23b00b3167c02cc05d00b3058c02cc18100b30b5c02cc13105b1014621380518c9201465658051813a014605881fe809b2afc026c087009b346c026c0bf009b0164026c081009b0224026c04d00a30254028c0c100a30bfc028c17300a311dc028c11100a31134223404d860e013602b804d810e013656a804d957e0136324804d9596013668d804d80b20136040804d959a0136044804d827a013663b804d9cce0136018804d81ca01366f1804d989a0136073804d99d2013671b804d9e86013605f804d888601367af804d9ee20136777804d9ad60136008804d83820136026805180a202ee6d580bb8cfa02ee35380bb897e02ee2b780bb804e02ee56180bb9b0602ee3c080bb9af602ee26a80bb8a8a02ee2ac80bb85ca02ee00d80bb8ac202ee2ad80bb9a1e02ee16280bb8f6e02ee19780bb99e202ee2ca80bb9aee02ee68580bb8a3a02ee35280bb8abe02ee6b980bb8df202ee28880bb9c5e02ee2ae80bb9c8e02ee34780bb817603d614c80f5957a03d612e80f5813e03d610080f587ea03d635880f58b3a03d61fd80f589f203d627d83ba81770c1c05dc649017738dc05dcde3017736ac05dcd6b0177009c05dcd7b0177360c05dc5450177158405dc7b7017733a405dc67d017715bc05dc78101770b9405dcd0f01770cbc05dcd770177147405dc55f01771be405dce2f0177391c05dc0110177156405dc55b0177165405dcac30177135405dcf4301773d7c05dcf7101772b5405dc03101773bbc05dc5f9017703f405dc20101770fd405dc6b10177167405dc0bb07f50146071805181c201460728051817e0146221805180ae014656a80518f4e0146343805184c201463168051823201463a5805180ba0142044c0e50113378c044cc4d0113038c044c0e101132c1c044c0e70113015c044c649011338dc044cacb011302fc044c16301130564044c2690113060c044c74501131ecc044cd010113092c044c08901eb0c1c07acdab01eb35ac07ac01101eb009c07acd7b01eb158c07ac55b01eb33a407acc7701eb19f407ac56f01eb1e0407ac2e501eb343c07ac32f01eb35dc07ac54701eb158407ac7b701eb165407acf4301eb3d7c07acf7101eb2b5407ac03101eb3bbc07ac1c101eb19ec07ac18b01eb032407ac47f01eb2b0c07acd8301eb02bc07ac20101eb135407ac2a701eb0fd407ac6b101eb167407ace2d01eb0fec07ace47017713e405dc52b0177334c05dc76b0b910206018808180b20206071808181c20206583808181ce020602b8081810e020655f80818c9202065658081817e02060338081886e020604080bb827a02ee0b980bb815202ee09980bb807e02ee0a580bb81f602ee05d80f58d2e03d61ac862e8177070405dc2130b3d020621b808180ce0206565808186160206071808181c20206583808181ce020605f808182b202060c180818e8a02063d980818496020604080898352022605b822c81032b2c040c0c90103062c040c0af01031244040c1e9010308ec040c645010301ec373405980ae01660438059957e016632480599596016605f80598886016610f805980b2020604a8081811a02060d4808185fe020623b8081889a02060f38081888e020613e80818222020607b808080b302ec02cc21f00b3015c02cc08700b32afc02cc64900b32b2c02cc0bf00b3070402cc11b00b3022402ccad500b32b3402cc1c100b3066402cc64900b32b2c02cc13d00b3110c02cc03100b30c3c02cc30900b30c4402cc27f00b3130c02cc97700b304cc02cc03700b300f402ccabd00b3097402cc09f00b303d402cc059020f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe601c8055816201560518055959a015612e805581ce01563068055959601560188055960e015602a80a9813a02a61f184a8813b024c04ec0e7013b0d2404ec359013b0c3404ec5d3013b001404ec49f013b195c561405595aa015602680558dee015655e8055957e015601c8055816201560518055959a015612e8055837e015607380558c1a015671b80559596015663b8055816e015662d8055811a01560188055812a01561c8805581820156049805581ca01566f1805581c601560708055813a015677780558612015608380558226015623f8055860e0156187805587d201561848055989a015668d80558402015608c805582e6015609e80558152015602a811b8266046e01b811b82962b6208cc8bf023335ac08cc56f02331e0408ccad502330c3c08cc3e9023333a408cc2e502330d0c08ccd7b02330c2408ccabd02332b3408cc25d0233399c08ccf4302333dc408cc0110233062408cc7b30233128c08cc611023327e408ccdab023325b408cc6a70233117c08cc56302333d7c08ccd0f02332b0c08ccd830233156c08cc59d02330cbc08cc4d50233151408cc249023335dc08cc01b0233158408cc1ef0233143c08cc20d0233147408cc2c502331edc08cc6830233122408cccf10233165408cc3fb023323cc08cc58f02331ee411a41138bf2044e3a2811387e6044e290811382e6044e02a8113806e1b8a083c30f020f2b34083c0e5020f039c083c5d3020f1754083c5c7020f16f4083c5c1020f1484083c4a3020f17e4083c16f020f04fc083c45f020f2b0c083c72901ef23cc38a40df81020f8a051c0e701471834051cacb01470c2c051c1bf01470304051c0e501471bdc051cabd01471ad4051c0df01470f1405140df8332037e23f80df8bf2037e3a280df87e6037e08987ac81470304051c093014700c4051cb0701470394051c0e7014712a4051c3e301470d24051c35901470c34051c4c101471754051c5c701471484051c5f90147092c051c4eb014502c602681b68073013401ccabf007306fc01cc1b70073023401cc09d00731bdc01ccabd007300c401cc0b100732b3401cc105007300e4252409f94ba1c9201cc04d00731bdc01ccabd00732afc01ccad50073027401cc1b7007306fc01cc0b100732b3401cc1050073097401cc19900730c3c01cc31100730c2401ccb31007300e404fc721013f1c5c04fc3f3013f037c04fc7e7013f117c04fcac3013f03dc04fc09f020f1a64083c753020f2884083ca77020f06ec083c74f157503de1f980f7831203de04680f7812a03de01880f7895203de1b980f78c4203de11980f7818a03de0b980f78a4203de10a80f780aa03de0a580f7840603de01b80f795b203de2a980f78122089a06fcabf01bf013406fc6f701bf2af406fcad501bf027406fc1b701bf06fc06fc0b101bf2b3406fc10501bf00e406fc19901bf023406fc03101bf037c07bc621095103d611e80f5882216fa06fcacd01bf041406fc3f301bf2cc406fc30f01bf097406fc38901bf147c06fc50501bf0ea406fc4cb01bf031406fc48901bf281406fc22101bf074c06fc52101bf00fc06fc2b901bf037c07ac1d101eb073c1a340df9586037e2b980df893e037e11180df947e168a01cc09d00732b5401cc30f00730fa401cc04d00731bdc01ccabd00732afc01cc1b7007306fc01cc0b100732b3401cc105007300c401cc4c90073128c01cc9f90073184401cc4c3007300e406fc13d01bf04cc06fcc7701bf00fc06fc2b901bf037c07ac7a701eb36ac07ac0f501ef188425440f5957e03d602680f588be03d66c180f5958603d635380f58cfa03d604e80f587d203d667480f58dee03d655e80f5959a03d608280f5836e03d662680f5811a03d604a80f5872203d60df80f59e8603d668d80f5818a03d605d80f582e603d66f180f5840609e206fc03101bf2afc06fcacd01bf041406fcad501bf023406fc09301bf037c07ac6210951037e56680df820a037e59880df861e037e12e80df8712037e28f80df8a0a037e1d480df8996037e24480df9492037e0e980df84c6037e13b80df846a037e24f80df8c2e037e56180df83a20d1a01ccad50073027401cc30f007327e401cc0310073013401cc6f700732af401ccabf00732b3401cc1050073128c01cc1f70073132401cce370073184401cc3e9007333a401ccb3100730c2401cc311007306dc01ccc4d0073023401cc09500730e4401cc1bf00733d0c01ccd1b0073061401ccde3007331dc01cc03901bf1e9c06fcdab01bf19f406fc6a701bf117c06fcac301bf360c06fc0bb01bf188425440bb9cce02ee71b80bb9ad602ee01380bb9af602ee2a280bb8ac202ee3db80bb8ade02ee3c080bb85ca02ee68780bb865e02ee6bb80bb8a3a02ee2af80bb8df202ee71780bb9c8e02ee26a80bb803602ee16280bb99e202ee68580bb8d4a02ee6b980bb8a2202ee2ae80bb8d1e02ee71580bb9c8602ee73080bb8b0202ee00880bb8ab202ee2ad80bb8b2a02ee00080bb83ee02ee55e80bb9ee202ee01880bb9dde02ee1c480bb899602ee24480bb8db602ee0cd80bb841a02ee71280bb847a02ee39f80bb9c7e02ee2be80bb9cba02ee1ff80bb866602ee1c380bb8dfa02ee19d80bb8b1202ee19e80bb9de202ee77a80bb9dee02ee13380bb81fe02ee07580bb8a96) (ReplayFast.packedGroup 6 0x35dc06ece4701bb342c06ec51d01bb000406ec6a501bb157c06ecd7301bb1be406ec51101bb38a406ec55d01bb390c06ec68f01bb398406ece2501bb160406ece3f01bb397406ec14501bb0e1c06ec3fb01bb162406ecf3701bb3bdc06ec3b901bb152406ec0ff01bb188406ecef301bb0e2406ec37b01bb0cf406ec4c501bb122406ec6fd01bb074c06ece5701bb08d406ece4f01bb000c06ec2e901bb037408cc2eb0233001c089c2b705fd02ae01c80ab83e202ae56180ab95aa02ae3d380ab8f7a02aa059c307016700e4059c1f10167360c059cd6b0167346c059cce901673134059cabf01672b0c059c4d501670c84059cc7701671e04059c2e501670d0c059cd7b01671514059c05701671924059cacb01673d7c059cf7101670804059c59d01673d0c059c03101670fd4059c1fb0167378c059cad501673bbc059cdab016719f4059c6a701671584059c7b7016702c4059c0dd0167001c059c97701671724059ca01016710b4059c179016713b4059c4e901671314059c2e101670e24059c62901671884059c3fb0167150479b40b189e602c626880b1871219c2055cad5015700c4055c03901572afc055c05701571924055cacb01570c2c055cacd01570974055cb3101570dcc055ce6701570c3c055c0a901571c5c055c72101571c7c055c1f101572b0c055c723015707ec055c05501571354055cf5f0157378c055cd8301573134055cf7101570d94055c383015717ac055c5fb01571884055c0cd0157124c055c1c701571c2c055c65f01570e54055c23501570f34055c49f0157000c055c233015711bc055c0ab01630774058c1db016325dc058c81501630f2c058ca010163176c058c63d016305ec058c12906dd02ae18380ab9c6e02ae6b580ab9a3602ae67480ab864202ae63b80ab8f0202ae17280ab868602ae6bd80ab802202ae2a280ab867202ae2ad80ab8af602ae15180ab858a02ae67880ab9a2202ae19780ab9aee02ae28e80ab866e02ae3db80ab8b2a02ae00180ab840202ae2ce80ab9e8602ae01880ab87ea02ae77780ab8d4e02ae3ce80ab87fa02ae06e80ab87f602ae03180ab8e7602ae32880ab8b1e02ae2ee80ab8d0a02ae08e856481530c1c054c03901532afc054cad50153015c054c649015338dc054cacb015307c4054cac301531c8c054c1a501533d7c054cf7101530804054c59d015307ec054c05501533d0c054c03101530fd4054cc4d01531354054c3210153378c054cd830153346c054ceef015335ac054c01101531014054cc77015308bc054cdab01531e04054cacd0153399c054c67d01531a9c054c6cd01531564054c01b0153009c054c55b01530b14054cd7b01530a7c054c5450153343c054c56101530cbc054c7b7015335dc054c59501531474054c55f01531be4054ce2f0153391c054c001015302a4055c30f015721dc055c88101571294055c003015702ac058c4f30163033c058c389016301a4058c05f01630184058c4c501632af4058c4ed01630974058c22901630894058c2350163096c058c24f01630934058c14f016316c4058c1d301630754058c65f01630a9c058ce5f01631784058ce2901631604058c8150163390c058ce5b01630e1c058c58901633bdc058c34501630fec058cf3901633cdc058c68301631a24058c9e1016314e4058c23f016316cc56d40a9860e02a601c80a99e8602a67af80a99ee202a610080a98b3a02a60d280a9957e02a656a80a980ae02a632480a9959602a671b80a983f602a60f880a9958602a620280a9815202c66f180b19b5602c66c180b19ad602c668d80b18d4e02c601380b19af602c62a280b18ac202c63db80b1989a02c626a80b1864202c663b80b18f0202c633e80b1803602c616280b1853e02c668780b1865e02c66bb80b18a3a02c62af80b18df202c671780b19c8e02c600880b18ab202c62ad80b18b2a02c601880b1845e02c673380b1959a02c639180b180aa02c61fa80b19dde02c61f480b18c2202c629580b181ba02c605f80b1800602c627980b1880202c60b580b1871202c655e80b1892a02c626280b184ba1c1a054c1fb0153378c054cdab015307c4054cd83015335ac054cd1b01531a9c054c027015335ec054c54501531584054c7b701533134054cabf01532b0c054c4d501530c84054cc7701531e04054c67d0153006c054c2c501530a7c054cd0f01530cbc054cd7701531474054c55f01531be4054ce2f0153391c054c01101531564054c55b01531654054c6cd015300c4054c22f0153399c054c3f501533bbc054c12701530454054c1870153060c054cce901533344054ccf10153018c054c4f90153342c054c49901531a94054c315015335cc054c50b01530c7c054c55d01531434054c28701530aec054c293015338ac054ce4501533974054ce61015309c4054c38701531624054cef7015303fc054cef301530cf4054c6fd0153146c054c32301530a9c054c0a70153093c054c67f019d01564dc8055845e2b3201cc03900ab2b1402ac0e50e710136502863a807300e4026cabf009b2b54026c7b1009b013402ac0e503c9013655f804d80720136059804d95aa01363d8804d83ca01363d8804d8e360136401804d848601360c28278807300e4026cac5009b0614224403995aa00e602680398dee00e655e8039957e)) (q (ReplayFast.packedGroup 6 0x2d66b980b58df202d628880b59c5e02d62ae80b58ad202d634780b59c5602d672480b5816a02ee03780bb80c602ee31480bb893202ee1fd80bb862a02ee34180bb863e02ee2be80bb8a1a02ee13580bb84da02ee14980bb9c8a02ee72e80bb9cc202ee13880bb870e02ee2c480bb9dee02ee07f80bb9de602ee19e80bb8dfa02ee365851a816b123405ac30f016b06e405acad5016b001c05aca05016b25dc05ac5c9016b280405ac42d016b114c05ac137016b194c05ac13b0199016e6d5805b9b06016e6b5805b9586016e26a805b8642016e3c0805b8cfa016e00d805b858a016e678805b9a16016e352805b9ae6016e288805b8aba016e347805b85ca016e1a1805b9af6016e2a2805b8ac2016e3db805b8022016e19c805b8ab6016e687805b865e016e6bb805b8a3a016e2af805b8df2016e717805b8ad2016e7a1805b8062016e1fa805b9dde016e037805b8c52016e1fd805b9e72016e79b805b80b602d64e880b593ae02d612a82488167360c059cce901672b0c059c4d501670c84059c7810167006c059c2c5016733c4059cd0b01671a94059cd7301671444059c55d01671a3c059c2e501670d0c059cd7b01671514059c56101671edc059c01101670ce4059c55b0167343c059c32f016735dc059c51d0167157c059c6f9016738bc059c56901672b34059c25d01670414059ce6701670c3c059cf4301672354059c2cb01671714059c2c901672604059c649016713f4059c809016704e4059ca05016720c4059c06f016705f4059c62901671334059c3fb016717c4059c6b90d0502c601c80b195aa02c655f80b180aa02c60f880b1958602c656680b184ba02c600580b1837202c60cc80b18f4e02c63de80b1829202c632c80b1893e02c600180b189be02c610480b18e6602d2055cabf0157235424b40a9860e02a656a80a9807202a60fd80a9957e02a602a80a9861e02a61f480a999d202a600580a9837202a67af80a99ee202a610080a98b3a02a67a180a9806202a61fa80a9989a02a60f880a9958602a626a80a9864202a66f180a99b0602a668d80a99dde02a66b580a9802202a620280a98cea02a64fe80a993f202a663b80a99b5602a656680a99cce02a64c080a992ee02a63c080a98cfa02a635380a9832e02a636680a98ab202a608280a99c6e02a617280a9803602a601380a99a1e02a62ad80a9858a02a66bd80a9865e02a667880a98a8a02a66bb80a99a1602a62b080a98a3a02a635280a98f6e02a62af80a99ae602a62ca80a98df202a628880a99c5e02a62ae80a99c8e02a634780a99c5602a672180a99cc202a62c080a980de02a603180a989f202a624c80a987f602a618a80a99e6e02a618f80a988ae02a628680a9852602a672e80a9870e02a62c480a99dee02a607f80a99de602a605480ab867a02ae05380ab8dfa02ae18b86ea815325dc054c981015331dc054cad5015300e4054c1fb01532afc054c05501530fa4054cce901533d0c054cde3015307c4054cd8301532b0c054cc4d0153346c054c0cf01530334054c061017501be7a1806f8e7e01be36f826e80b736ac02dcd8300b735ac02dc02700b735ec02dc54500b7158402dc7b700b72b0c02dc4d500b70c8402dc78100b70b9402dcd0f00b70cbc02dcd7700b7147402dc55f00b71be402dce2f00b7391c02dc67d00b7006c02dc2c500b733c402dcd0b00b71a9402dcd7300b7144402dc55d00b71a3c02dce2b00b7390c02dce6100b7160402dc01100b7156402dc55b00b7165402dcf4300b700c402dc3f500b73bbc02dc06300b713e402dc49900b70fec02dc31500b73cdc02dc68300b70c7c02dc9e100b7143402dc3ab00b70e2c02dc68500b71adc2f8400b860e002e7af800b9ee2002e100800b8b3a002e55f800b8062002e02b800b8c92002e565800b8152002e055800b894a002e005805b957a016e030805b8066033a005c03900172afc005cad50017015c005c64900172b2c005c03100171294005c06f001712b4005c71f00170624005c1f100172b0c005c72300170694005c1fb00170154005c3f500171354005cde30017360c005cd1b00173bbc005cd6b001708bc005cacd0017399c005c25d001731dc005c05b0017002c058c0b1016711e4059c3590167093c059cb270167033c059c22501670f6c059c05f01670184059c15d01670534059c14701670e6c059c0d501670094059c6450db902ae05480ab957e02ae02b80ab8c9202ae56580ab861602ae05580b3957a02ce24980b38f1202ce15680b386f602ce05f80b3822202ce17f80b3888e02ce226847681570c1c055c039015707ec055cde3015735ac055cd1b015702a4055c71f015733a4055cc4d01572afc055c1f101572b0c055c4d501570c84055cad50157015c055c03101571924055cacb01570c2c055cacd015731dc055c78101570b94055c343015735ec055c0110157360c055c54501570ce4055c55b01572cc4055c3730157399c055c30901570c44055c30f01571c5c055c72101570624055ce3701571c8c055cf5f01573dc4055c20101571674055c05501573d0c055c3f501573bbc055c25d015702ac059cdab016702cc06ec67d01bb1a9c06ec6cd01bb158406ec24f01bb093406ec01b01bb343c06ec7b701bb0a9c06ec2c501bb0cbc06ec59501bb38b406eccf101bb) (ReplayFast.packedGroup 6 0x23c029cabd00a73d7c029c1fb00a7378c029c1f100a7360c029c30f00a73134029c0b500a71354029c32100a7346c029c09500a70234029c39100a7024c029cf7100a73bbc029cd6b00a70044029c20100a712a4029c59d00a73d0c029c0bb00a70624029c72100a71c5c029c3b100a72804029c0cb00a72b34029ce6700a70974029c10500a71884029c38900a70314029c0bd00a7132c029c48900a731dc029cc5b00a7098c029c6db00a70834029c17b00a71e04029c01b00a70b94029c2c500a70d0c029ccf100a735ec029cd1100a71514029c32f00a70ce4029cd7700a7156c029c51d00a70cdc029c7b700a738b4029c56900a702ac029ce3700a7033c029ce4700a70004029c0d500a736ac029c6a700a71ba4029c55f00a7342c029c6f900a71a94029ce2900a735cc029ce4300a71444029ce6100a71574029c58100a71a3c029ce2500a7014c06ece3f01bb0fec06ece5d01bb3cdc06ec6b101bb0e1c06ec9d701bb001c06ec58901bb08f406ec73f01bb3bdc06ec57d01bb03fc06ec3ff0ea9035656a80d5811e035655e80d584ba03563d380d584fa03563de80d58bd203560a484da819f38dc067cd6b019f3134067cabf019f1354067c321019f1e04067c2e5019f0d0c067cd7b019f1514067c01b019f0b14067ccf1019f3444067c32f019f35dc067c51d019f0cdc067c7b7019f0044067c339019f156c067ce2d019f15a4067c095019f00c4067c08d019f0e44067c08f019f024c067ceef019f131c067c3e7019f1b7c067c57d019f0c94067c32d019f0c54067c319019f0c7c067cd73019f1444067c335019f0cac067c6f9019f1a3c067ce29019f3894067ce49019f3914067c001019f3984067c581019f014c067ce3f019f3974067c387019f1624067cef7019f03fc067cef3019f0cf4067c6fd019f395c067c5b1019f1a14067c65f0e5102ae55f80ab959a02ae12e80ab899a02aa065c71701971c84065c189019700c4065c4a901972afc065c08f01971354065cd1b01973134065c09501970234065c39101973bbc065cd6b01970dfc065c30b0197019c065c6c501970914065cacb019738d4065c173019710dc065c43d0197109c065c60d01970b84065ca050197197c065c6a701971e74065cc770197032c067c67d019f0fec067c79b09ed02ee18780bb957e02ee4fc80bb937202ee56680bb86fe02ee18580bb848a02ee56580bb884e02ee0fa80bb95020c0a05ac039016b07c4561400b801602d655f80b595aa02d63d880b5807202d60fd81e48163109c058c5f30163015c058c42b0e39022e018808b86f6022e1a783d880ab0c3c1794041863e010608f846c801b1d7c27a400b8072002e0f8800b9586002e55f800b83f6002e56a800b8062002e02a800b801600362ba800d959600360068041894a0106041804180ae01060dc80418082022e04580b187460062041cac301071f2c041c0fd01071dcc041c8c90161003601c800d957e00360f8800d958600362ba800d95960036510800d8f96003656a800d83f6003602a800d80620036187800d861600361f4800d816a003655e800d80c2003601e800d802e003620a800d850a003615e800d8516003600680838312020e3c48083855a020e09c80838222020e2f78083888e020e0cc80838896020e08981b8801b2b0c006c575001b2b2c006c30b001b2b34006c30f001b2b54006ca21001b1724006c7cb001b020c006c0fd001b17e4006c4a3001b182c006ca85001b281c006c65f001b198c006c9db001b05dc006c00d0bb102d656180b58aea02d656580b5861602d656680b5861e02d63e580b595aa02d612e80b5815202d639080b58e2e02d605880b580ae02d60dc80b58d3202d630e80b58c3202d607b849e81632b54058cac301632884058c5c9016315d4058cacb016310bc058c96d016327bc058c6fb0163150c0e640a995aa02a656180a98aea02a656580a9861602a656680a984ba02a618780a9944202a62e480a98f9602a604180a981fa02a62fc80a9894602a630580a9950a02a632f80a98cc602a64ed80a982ee02a6244800d8c3a0036389849e80172b54005c00b001b06e4006c00d0153022c054cabd01530184054c299015300c4054c22f0153033c054cacd015300ec054c4c901531294565408b957e022e018808b845e022e566808b832e022e2528104801b002c006c1b9001b2b54006c0a9001b2af4006c299001b2af4006c061001b0c3c006c055001b27f4006c9f9001b124c006c59f001b130c006c981001b0dec006c3a9001b00ec006c205001b0864006c213001b029c006cacb001b15b4006c553001b1544006c16d001b0c44006c03d001b022c006c0d3001902a618380a9806202a656a80a9807202a60fd80a9957e02a60f880a9958602a600580a9837202a605480b1845e02c673380b1959a02c638b80b18e4202c602a80b1861e02c61f480b199d202c67af80b19ee202c610080b18b3a02c67a180b187ea02c662680b189aa02c619080b19bc602c66c180b19a3602c677780b19ad602c600880b198ee02c63c080b185ca02c61a180b19af602c62a280b1867202c62ad80b1816202d66d580b58cfa02d635380b5853202d62b080b5803602d668780b58f6e02d616280b5865e02d667880b59aee02d668580b58a3a02d635280b58abe))) (q (q (ReplayFast.packedGroup 6 0x2ae05480ab80c202ae14c80ab807a02ae21180ab855a02ae2cf80ab837202ae09c80ab805602ae0a680ab817e03ea048c307012300c4048c00b01232afc048cad5012300e4048c0e701230994048c1f101232b0c048c07901232b34048c10501230c24048c9b90123399c048cf5f01233dc4048c20101231674048cce901233134048c4d50123360c048c3b501233b7c048c30f0123346c048cde30123038c048c0e101233bbc048cd6b012327e4048c72101231c5c048c09101571f9c055c7bd01570bd4055cdab01572354055c67d01571a9c055ce37015702ac05ac42f016b172405ac057016b06e405ac299016b31dc054c027015335ec054c54501531584054c7b701533d0c054c0a9016b07b405ac1df016b1a0c05ac73f0ed102ae51f80ab8bca0d92048cac3012301e4048cacd012326e4048c30f012327e4048c71701231c84048ca01012300c4048cabf01230414048c30901230974048ce67012333a4048c4d50123360c048cedf0123346c048cde301233134048ceef012335ac048c5fb01231e9c048cdab012331dc048c67d01231a9c048c091015738dc055c05b0157109c055c42f01571c8c055c42d0157289c055c0ab016b02cc05ac061016b0ab405ac59f016b082c1fb40b39cce02ce56680b39e8602ce67480b3815202ce00380b3871e02ce40a80b385c202ce06c80b3853602ce2bd80b38b161682055c4e90157113c2ab40a9804e02a66bd80a98a8a02a62b080a98f6e02a600880a98ab202a62ad80a9864202a63c080a985ca02a668780a9865e02a66bb80a98a3a02a62af80a98df202a671780a98ad202a600d80a9858a02a667880a99a1602a635280a99ae602a628880a98aba02a634780a99e8602a603780a9849202a631480a983de1aaa02dcc7700b71c5c02dc72100b7015c02dca0500b706e402dc19900b70a6402d4091959a02464dc8091861e02464fc8091831202465618091989a024655f809191aa02462e28091816602462f980918ece116a03ccabf00f30c2c03cc06700f32b2c03cc8d500f3260403cc64900f30bd403cc05700f31d1403cc31b02e5014e185805380aa2b32005c03900172afc005c00b00a72b54029c7b100a707ec0f2400b8016014e029807980f2024655f809080f300c403cc37f00f3019c03c4091811a02460188091959a02460478091957a024608284a480a700e4029cad500a70c3c029c0530123049c041c3b107d1014e01c80538016014e55f8053811e014e55e805383f6014e0f88053816a014e049805399d2014e02980838122020e05580838152020e56a8083957e020e566808384ba020e51080838f96020e18780838062020e4bb808392da020e08280839372020e4f780838e42020e38b80838df6020e5988083810602f624d80bd8a8602f652480bd837602f61ef80bd8ba602f63f8850481532af4054cabf01532b34054c1fb015307c4054cad5015326e405440ab861602ae2ba8aca81230c1c048cce90123014c048c039012300c4048cad50123002c048cabf0123023c048cabd01233d7c048c1fb0123378c048c1f10123360c048cc4d012302d4048c4d501230c84048cd1b01230254048c08d01230e44048cf7101233bbc048cd6b01230044048c201012312a4048c59d01233d0c048c97701232604048c96d01232b2c048ce3701230c2c048c62101232b34048ce6701230e24048c0bd0123132c048c25d012326e4048cc770123316c048c26301231b6c048c7810123006c048c2e501230b14048c343012333c4048cd7b01233444048c54501230cbc048c339012335dc048c55b01231474048c59101230cdc048c7b701230244055c9ef01573ce4055c3fb015702ac065cdab01971a9c065c55f01970434065cd0b01971be405dc6c900dd02ae56a80ab811e02ae55e80ab84ba02ae3d380ab84fa02ae3de80ab829202ae2d480ab82fe02ae51e80ab893e02ae11e80ab82a2137a048c30701232604048ce3701232b2c048c6db012300e4048c03101232b54048cabf0123023c048cabd012307ec048cde3012307c4048cd83012335ac048cc4d01231354048c32101231e04048c2e501230d0c048cd7b01231514048cc5b0123006c048c2c5012333c4048cd1101230cbc048cd7701231474048c33701231edc048ce2d0123391c048c01101230ce4048c55b01231644048c30b01230c3c048cacd012326e4048c4890123399c048c30901230c44048c96d012325dc048cf4301233d7c048cf7101230804048c59d012312a4048c09501230234048c3910123068c048c09301233bbc048c405012327f4048cdab01230834048c6a701230924048c55f01231cfc048c23d0123342c048c2550123089c048c24f01231be4048c4f9012315f4048c6a501231894048c091015708a4055ce29015708e4055cd730157153c055c4ed0157390c055c51101572784055c4c501573984055c55d01572924055c58101571a3c055c4c7015709dc055c3ab0157170434240538072014e56a80538016014e55f8053811e014e0f88053861e014e05a80538126014e02980ab8f9602ae51080ab85de02ae21780ab91aa02ae50280ab959602ae18580ab959a02ae4dc80ab940202ae20880ab82ee02ae33b80ab82b602ae31b82da80a70c1c029c03900a700c4029cad500a7002c029cabf00a7) (ReplayFast.packedGroup 6 0x1d14041c6c501071ba4041cc77010710f4041c6b10cc9015655f805591aa0156324805585ea015602b80558e8a01562cf80558d7606e200cc307003300e400cc00b0033099400ccde3003300c400ccc4d00332afc00cc0e30033038400cc0e700332b5400ccf7100333bbc00ccd6b00330c3c00cc3b500330f2400ccedf0033006402ac09300ab023c02ac0c100ab02dc02ac60d00ab316c02acc7700ab2b2c02ace3700ab0c2c02ac30900ab07c402acacd00ab2b0c02acd8300ab3d7c02ac05501071354041c0ab01070fe4041cdab0107020c05ec59d017b080405ec7cb017b1d1405ec16b017b05cc05ec6e9017b044405ec143017b052c00ec645003b2b6400ec037003b04e400ec0fb003b007405ec0d305a5020e68d80838d4e020e67480838ade020e3c080838036020e162808399e2020e68580838d4a020e6b980838a22020e2ae80838d1e020e17280839a1e020e19780839aee020e28e80838abe020e37c80838022020e2ac80838ab6020e1a180839af6020e2a280838ac2020e3db80838b2a020e56680839372020e7338083957a020e13a80838312020e39080838e2e020e0b5808382e6020e05480838222020e0ec8083940a020e4bb80838166109a00cc083003102ae3d385e881070c3c041cad5010700e4041c1270105006601c8019801600660f8801995860066071801981c200660738019803202ae3e580ab944202ae3a280ab815602f655e80bd80c202f620080bd89ae02f62cf80bd822202f60a580bd842602f60dc80bd80ae02f605f80bd882e02f621780bd959602f626180bd861202f601e866a815700e4055c00b01570994055cde301572b54055c0e701570064055c441015736ac055c03101572afc055c1f10157360c055cd6b0157346c055c6a70157009c055cd7b01571514055c56101571edc055cce901573134055cac301571354055c321015731dc055c78101570b94055cd0f01570cbc055cd7701571474055c55f01571be4055ce2f015719f4055c01b01570b14055ccf10157342c055c6a5015735cc055c51101571574055c68f015738ac055ce4901571f2c055c5f901571d14055ca2101573d7c055c3b501573b7c055c30f0157038c055c0e101573dc4055ceef01573d0c055c643015715d4055c5c901570ec4055c72101571c5c055cacb015738dc055c30b01570c24055ce4301572b34055ce6701573984055c25d01571604055c0790157130c055c96d015727bc055c0ab017b1bec05ec49b017b167405ec1bb017b14f405ec699017b05dc05ec65d017b17d405ecf75017b06e405ec0f5017b142405ec057017b143c05ec0eb017b1c8c05ec2fb017b050405ec235017b0f3405ec50d017b04d405ec429017b0c7c05ec5c7017b0c5405ec139017b126405ec70d017b0b0405ec0bf017b100414d4079958601e651080798b9201e63e5807985de01e65008079885e01e6208807980ae01e60bb80798cee01e60ad8079837201e631880798c6e01e604882da80330c1c00ccad5003300e400cc00b0033039c00cc26500330ed400ccabf003307c400ccac3003301e400cc0bd0033399c00ccacd00332af400cc06100333d7c00ccf710033080400cc59d0033135400ccd8300333b7c00cc3c90033346c00ccde30033313400cc0e30033038400ccf43003326e400cc0130033130c00cc9770033260400ccacb003338dc00cc309003302ac00cc7bd00331a9c00cc7990041004e55e801380c2004e187801393f2004e0c480138846004e15680138222004e06580138496004e3cc80138dd2004e0a58013819e004e56580138612004e01e80138032004e322801395b2004e0098138819f2354067c649019f17cc067c057019f10ac1b540cb8122032e0dc80cb8b3e032e02b80cb8416032e10e80cb86d610ba05ecabd017b018405ecabf017b1d4405ecacb017b235405ec981017b192405ec5f3017b015c05ec42d017b06e405ec091017b0e7405ec5a7017b00fc05ec215017b005c05ec2ed02d9024614c85f880f30c1c03cc03900f33d7c03ccf7100f3080403cc59d00f333a403cc03100f3002c03ccc4d00f32afc03ccad500f307c403ccac300f3135403ccd8300f30ed403ccedf00f30f2403cc30f00f3346c03cc26500f3378c03cc0e300f3038403cc0e700f33bbc03ccd6b00f33d0c03cc07901232b34048ce6701230414048c3090123024405ec4c3017b25dc05ec981017b38dc05ec0ab017b1ef405ec67d017b1a9c05ec0bd01970184065c799004300f4010ce37004336ac010cd6b0043009c010cd7b00431514010c56100431edc010cce900430c84010c67d0043006c010c32700430b94010cd0f00430cbc010cd7700431474010c55f00431be4010ce2f0043391c010c01100431564010c55b00431654010c03100433bbc010cc770043167c010c52b004302bc010c28900432b64010c2d30043005401040bd930202f671b80bd9bc602f656180bd8f7a02f66d580bd9b0602f662680bd957e02f626a80bd8f8e02f64bb80bd820a02f605a80bd8e4202f663b80a8816b2b0c05ac4d5016b360c05acde3016b31dc05ac0a9016b179c05ac5c1048d02ae67480ab9a3602ae6f180ab806202ae77780ab9ad602ae2fd80ab8e8a02ae2fc80ab8f4e02ae39080ab8e2e02ae6d580ab98ee02ae33e80ab8d4e)) (q (ReplayFast.packedGroup 6 0x286248859e80b7378c02dc0e700b700c402dcabf00b702ac02dcdab00b735ac02dcd1b00b71a9c02dc02700b735ec02dc54500b7158402dc7b700b733a402dcc4d00b7135402dc32100b719f402dc01b00b70c9c02dc2e500b7343c02dc32f00b735dc02dc51d00b7157c02dc6f900b738bc02dce4700b70fd402dc01100b7156402dc55b00b715a402dceef00b7019c07a40599e8601666f180599ad6016668d80598d4e016601380599af601662a280598ac201663db8059802201662ac80598ab6016617280599a1e016619780599aee016628e80598abe016637c80599c5e01662b480598cfa016601880599dde01662fc805981ee016639080598e2e01664f780599cce016663b80599e720166162805987f6016667880598c52016668580ba80ab0c1c02acad500ab00e402ac00b00ab099402ac01900ab07c402acac300ab360c02acf5f00ab3dc402ac20100ab167402ac0dd00ab26e402acabf00ab041402ac25d00ab378c02ac0e700ab02ac02ac05500b3399c02cc0c700b3016c02cc24b00b31f1c02cc2f500b3235402cc059014336ac050c1f10143360c050cd6b0143346c050c6a70143009c050cd7b01431514050c56101431edc050cce9014300c4050cc4d01432afc050cac301431354050c321014319f4050c01b01430c9c050c2e50143343c050c32f014335dc050c51d0143157c050c6f9014338bc050ce370143391c050cb07014318bc050c3e301433d0c050c3f501430044050c5590143156c050c5690143038c050c0e101433bbc050cc7701430054050c061014302a4050c00701431724050c42d01431dac050ccd301b1016644080598e4227e200acc77002b38dc00ac031002b2c1c00ac3e3002b0e5400ac62f002b3d0c00ac3f5002b19f400acabf002b07c400acac3002b135400acd83002b33a400acd1b002b313400ac0e3002b038400aceef002b35ac00ac59f002b02fc00ac0af002b11e400ac125002b048c00ac115002b060c00ac059002b0b3c00accd1002b2b6400ac01501430a143c5405b8062016e55f805b820a016e583805b81ce016e561805b8156016e12e805b818e016e317805b9cce016e4dc805b9e86016e1fa805b9bc6016e6d5805b9b06016e6b5805b9a36016e353805b804e016e6bd805b8a8a016e2b0805b8f6e016e008805b8ab2016e2ad805b99d2016e626805b89aa016e190805b8cfa016e00d805b864e016e172805b9a1e016e197805b9aee016e28e805b8abe016e37c805b9c5e016e2b4805b81c6016e070805b9dde016e2fc805b8e8a016e390805b8e2e016e63b805b858a016e678805b9a16016e352805b9ae6016e288805b8aba016e347805b9c56016e724805b81fa016e71b805b817e016e030805b80b6028605480a1884e028639180a183b2028600380a18142029605980a585c202964f8878281430284052c0a501f30d8407cc6b101f303e4086c76f07f5031e55f80c786b2031e1a480c7818e04361a7810d8d9e04360cb810d84660436002810d879a1ca205fc031017f038c05fc0e1017f2c1c05fc16b017f05cc05fc6e9017f167c05fc111017f050c05fc14b017f084c05fc645017f124405fc1b9017f18bc05fc0bf017903f64dc80fd957e03f612e80fd91aa03f62e280fd901203f643e80fd89fa03f622d80fd906203f60be84cc80ab00c402acabf00ab037402ac10500ab3d0c02ac3f500ab378c02ac0e700ab02ac02acdab00ab35ac02acd1b00ab1a9c02ac02700ab35ec02ac54500ab158402ac7b700ab004402ac55900ab156c02acce900ab313402ac4d500ab0c8402ac67d00ab006c02ac32700ab0b9402acd0f00ab0cbc02acd7700ab147402ac55f00ab1be402ace2f00ab15a402ac0e300ab038402acb0700ab3bbc02ac06700ab0f1402ac05501fb38dc07ece4701fb03dc07ec24b01fb0bd407ec35901fb0f8c07ec39501fb31dc07ec59f01fb11e407ec27b01fb015c07ec46f01fb10bc07ec2e101fb10b406cc4f901b103de03380f7878a03de2fc80f78e8a03de36280f782e603de37480f78b3e03de17880f7887a03de0a180f7829603de1af80f78c8a03de24886e681bb3d0c06ec03101bb0fd406ecde301bb039c06ecabf01bb02ac06ecdab01bb35ac06ecd1b01bb1a9c06ec02701bb35ec06ec54501bb158406ec7b701bb004406ec55901bb156c06ecce901bb313406ec4d501bb0c8406ec67d01bb006c06ec32701bb0b9406ecd0f01bb0cbc06ecd7701bb147406ec55f01bb1be406ece2f01bb15a406eceef01bb2b3406ec06701bb037407bc4c301ef260407bc97701ef2b2c07bce3701ef391c07ac0f501ef0e5407bcc7701ef167c07bc52b01ef11e407bc43d051903d603380f5806203d658380f587c603d624880c881bb2b3406ec06701bb3d0c06ec03101bb0fd406ec0e701bb2afc06ec0ab01bb1a9c06ec4d501bb346c06ecde301bb313406ecb0701bb3bbc06ecd6b01bb015406ecacb01bb38dc06ec08301bb092c06ec2f501bb0d6406ec3e301bb0e5406ecc7701bb167c06ec47901bb09ec06ec05701bb11bc06ec42f01bb0b8c06ec42d01b30fec06ccf3901b33cdc06cc54102f103560a180cf8296032e32280bd81f612ea041cacd0107019c041cf43010700c4041c3f501071a9c041cd1b0107378c041ceef010735ac041c5f90107) (ReplayFast.packedGroup 6 0x11ac23c403b838200ee0db803b819a00ee235803b8076059a052c031014b002c052c381014b1884052cac3014b07c4052c031014b0e04052c4a9014b0dc4052c7790321028604180a1959a028618780a18062028600580a18702028624980a1957a028640480a18142029631080a59372029620d80a5950e02962dc80a589521cc2050cacd0143041455f4039801600e64c08039820a00e2041c00b01070e04041c30b010710fc041cacb01072604041c53300e7138429240398a66100a00cc33f01d500561008306801700e4005c00b002b07ec562400b8072002e005801584ca005656a8015802a00663d8801983ca2afa00ac039002b002c00acad5002b039c00ac073002b005400cc03100330064041cb07010707c4041cac30107020c050c3e30951020e55f80838c1a020e56580838126020e1ac80838692020e3b980838ba6020e1868083940e1282039c30700e7002c039c0e700e700c4039cabf00e700e4039c01500e71834039ce3700e72b2c039c08f00e72af4039c09300e70064039cc4d00e72c1c039c26500e72b54039cf7100e70804039c4a900e70f8c039c35900e70d24039cf5f00e714a4039c30d00e71674039c00500e707c4039cac300e7360c039c4d500e702ac039c72900e71274039c25d00e7092c0414015860e005601c80158016005613280159bc6005656a8015802a01ce38f80738f0e01ce6d580739ad601ce00880739a3601ce3538073804e01ce6bd80738ac601ce2ad8073806201ce55f807398ee01ce33e80738ade01ce3c0807381ce01ce2fc8073930601ce7a18073803201ce626807381c601ce07080739ee201ce0f88073825e01ce0908073825a01ce0938073958601ce6c180739ebe01ce668807389aa01ce3e580738ad601ce2a2807399b601ce03980a18036028610080a19596028671b80a18ac2028668780a180c602861fa80a18b3a02863db80a1865e028667980a18b2a02866bb80a19a16028628e80a18d4a02862af80a19ae6028637c80a18a2202862ae80a18d1e028605280a1957a028603080a18b3e028600b80a18922028605082d0814b260c052c56b014b2b2c052cabf014b3bbc052c5c3014b0bd4052c8bf014b0d64052c2cf014b0b44052c0a1014b019c052cacd014b399c052c5d7014b01bc052c37d056502860b580a182e6028606982a480df2afc037c25d00df127c02dc3cd0851005601c801580160056132801595aa00560738015957e00560f880159586005600a805b8f96016e3a2805b8032016e583805b8aea016e1d8805b9596016e02d806f80aa01be55e806f80c202fa02dcacb00b7039c02dc74500b7019c05f4055958601563e580558bf2015638b80558e42015651080558b92015655f805580620156566805584ba0156010805592da01564fb805593de015637d80558a86015655d805587c601560dd805586b21c0a010cabf00430974010cac3004315d4010cacb00431f2c010c5f900431694010ca21004300c4010c0c7004310bc010c07900430f8c010ca77004327c42a14015860e00560108015957a00560308015807200567af80159ee2005610080158b3a005656a801580160056073801584ca005655f801583e200565618015815600566d58015803200566f18015960e005602a801583e6005601e8015959a00567338015802e0056142801580b60056050801480b700c402dc64900b70b0c02dc05700b7075c1f14055860e01567a180558042015655e805580c2015601c80559ebe01567b88055840201562ce80558016015613280559bc6015656a805581ce01560188055957e01560f880559586015605580559b5601566c180559ad6015668d80558d4e015601380559af601562a280558ac201563db8055802201562ac80558ab601566748055989a015626a80558642015633e805580360156193805585ca01566878055865e01566bb80558a3a01562af80558df2015671780558ad2015600c8055960e015677780559596015671a805591aa01564c080558c9201562a680558be6015602b8055837201562808055812201560cb8055873a01563b58055807e01566698055802e015666d805599e2015668580558d4a01566b980558a2201562ae80558d1e015602a805b8532132202acacd00ab0a4402ac28f056900861838021807200867af80219ee2008610080218b3a00861fa8021801600866268021957e00860f880219586008626a80218642008656a802181ce008613280218156008633e80218036008619380219b5600866c1802199d2008600c802181c6008607080219e86008606e8021820a008602a8021898600864c0802192ee008671b802180b200863e3802180b6008673380219bc600865618021815600866d580219b0600866b580219a3600863538021804e00866bd80218a8a00862b080218f6e0086674802189aa008619080218cfa008600d8021864e008617280219a1e008619780219aee008628e80218abe008637c80219c5e008671b80219c8e008626180219e860086018802187ea008600880218ab200862ad80218ad20086777802198ee0086162802199e2008668580218d4a00866b980218a2200862ae80218d1e0086037802189f200861fd80219e72008679b802193da00864f7802188aa008622b8021816a008603080218042)))) (q (q (q (ReplayFast.packedGroup 6 0x22e02b808b8a2a022e234808b88d6022e281808b8bfa022e1d9808b885a022e041808b8382022e25a808b9586022e061808b8156022e0cb808b8256022e23e808b8e8a022e02885568107039c041c0c1010702dc041c1a9010705ac041c7b301071d14041c24b045100e60098039801e00e60458039806200e60058039870200e61ee803983ae00e600580398152004e56580139302004e009803983f600e601c8abe8027002c009cacb00272604009c0130107039c041cabf010700e4041c2fd010714cc041c1f1010706e4041c42701072b0c041ca89010702fc041c26901070984041c5fb01072af4041c4d701070e74041c061010702c4041c03f01071c14041c0ef0107035c09c4013801e004e00580139596004e4c080138062004e1c0801387ba004e2998013957e004e25480138372004e009808389c2020e033808380c2020e2928083959a020e55e80838c26095a01cc00b007314cc01ccacb00730e0401cc6f700732af401cc4e10073149401cc613007310fc32d401381a2004e3be80138426004e0c480138d4605b2007c00f00270394009c1fb00270614209400f801e004e0298013801e004e38f80a0801f00e4007c30f001f002c007c381001f004c007c309001f0c44007c30b001f2b34007c9b9001f020c007c0e7001f0384007c3b5001f003c04fc1f1013f2b0c04fc0b3013f01c404fc0bb013f027c069c09301a70304069c5d501a71ba4069c16b01a705cc069c03f01a71914069409f8072027e041809f876a027e009809f801e027e0f8809f9586027e05a809f8016027e05d809f8702027e187809f8612027e188809f8616027e566809f9372027e073809f81c2027e059809f80e2027e280809f8c8a027e04f80d9957a036621180d9855a036601e80d38876034e0a5866a813f002c04fc30f013f00e404fcabf013f004c04fc031013f0c2404fc311013f0c2c04fcacd013f26e404fc083013f039c04fc0e1013f0ed404fc00f013f07c404fcac3013f02cc04fc501013f06e404fc0b5013f1c5c04fc721013f0e0404fc071013f378c04fcdab013f35ac04fcd1b013f1a9c04fc027013f35ec04fcd83013f151404fc561013f1edc04fc011013f158c04fc55b013f33a404fc67d013f15bc04fcc4d013f135404fc01b013f0c9c04fc2e5013f343c04fc32f013f35dc04fc51d013f157c04fc6f9013f38bc04fc569013f3d7c04fcedf013f399c04fcf43013f3bbc04fc25d013f02fc04fc981013f27bc04fce37013f031c04fcf39013f027c069ce4701a7165c069ce5f01a70054069c58101a71384069c52501a710ec069c23b01a70b84069c2b101a7336c069ce2901a733c400cce430033342c00cce5b00331a9400cc387003335cc00cc5890033144400ccef70033157400cc34500331a3c00cc3fb0033389400cc587003338fc00cc0190a11027e0cc809f9586027e510809f8f96027e04f80d38b4a034e08b849a818f16c4063c38b0d2902fe21380bf85ea02fe54485fa816b039c05ac00b016b0d4c05a40bb81ce02ee0c480bb84d202d612d80b5951202d627080b586d60eca059c05701671454059c4690167140c059c5fd0167030c059c3b3016710b4059c36b0167063c059c02501670d84059c0370167043c09c400f876a003e070800f81ce003e185800f959a003e4dc800f8622003e184800f957e003e059800f9586003e00780b5836e02d637b80b5812602d606080b5957a02d612e8106801f00e4007c30f001f002c007c057001f1454007c469001f140c007c5fd001f030c007c3b3001f19b4007c42d001f155c007c18f001d02ce00580b388be02ce28a80b38a6602ce33684b6810700c4041c0130107002c041c38101071884041c083016702a4059c4a90167002c059c381016706e4059c77d01670174053c00b014f06e4053c197014f1404053c031014f0e04053c071014f1914053cb31014f0c44053c309014f0334053c653014f029c059c525016710ec059c0fb016704e4059c2bf01670de40b340a9806202a61c080a989e600ea041c03101070e04041c621010713cc041c03b010712a4041c4190107058c041c6530a4900ee235816680272afc009cacb002700ec009c0e700270384009c0e300270ed4009c60d002712d4009cac30027020c009cacd00272b2c009c60d002726e4009c10500272604009403b959600ee55f803b810600ee566803b8076029656580a5801602961c080a5820a02964c080a5957a029629980a5811e029603080a58efa06e2050cacb0143020c050c4c9159900ee0c484c88073028401cc0e50073061401cc1fb00732afc01cc039007700c401dc00b00770e0401dc621007700ec2544039801600e629b8039959a00e601c8aca8143020c050cacd01430c3c050c2f301431e9c050c00b01430284052c0e7014b0ed4052c353014b09a4052c261014b17a4052c441014b2b0c052c1f1014b0c4c052c503014b17f4052c4e7014b0ee42a840a18062028600580a18702028605080a59596029659880a58c42029605280a9880a02a627080a9831202a625480a9806202a600580a9870202a631080a9819a02a602380a9804602a659880a9862202a618480a98ef202a605480b38a4a02ce26e80b3887602ce21a80b382ce02ce07d80af8bfe0cc2054c00b01530e04054c0cd0153) (ReplayFast.packedGroup 6 0x13e11d804f8a76013e12c804f809e01461e58051853a01462878051823e163a01dcc4d00772afc01dc4d500770c8401dc3270077336c01dccf1007700c401dceef007735ac01dc45b0077186401dc61d00771a1401dcc770f6900e61c080398f6600e63a2803989c200e6125803988c200e60ac8039845600e623f812a806f14cc0054025801600961c08025800a00960128037878e1382012c031004b003c012c00b004b0e04012c025006f260401bcacb006f0b9c01bc031006f11ac01bc381006f00ec01bc075086500ce0f88774804b14cc005401980660342007c00f00332b1400cc0e50e71003e002800f8016003e1c0800f801e00661e384e080270174009c173002700ac064400f800a003e005800f80ae003e234800f8026003e073800f81c2003e071800f876a003e299800f8bfa003e1d9800f9306003e216800f801e00660f88019958600660618019803200961848025804a00de1ea8037886a00de27f803786d600de2ab803780ca00de05e803780ba00de0a58172804b0f54012c745004b13fc2d3401980160066299801993022b2a007c00b001f004c007c533001f260c007c057001f0ecc007c42d001f17f4007c0e7001f0014007c00f0033030c00cc019004b024c012c5d5004b174c012c03f004b1db4012c7450265006655f801980ae006623480198c9200665658019861200661da801981c60066070801980320096099802580a2009601b80258aae00962a7802589fe009200cc1c10033062400cc3d50033110c03d400f957e003e005800f80ae003e2fe800f88d2003e324800f9596003e1d9800f885a003e235800f800a003e1c0800f9586003e007801988c2006621a801989ce006604c801984961d12009c00b002700c4009cabf0027015c009c46b00270e04009c64900272b2c009cb3100270dc4009c7790865003e00584e0800b0014007cac5001f039439c4005800a003e005800f801e004e38f80139306004e1a980139512109a007c005001f003c009c0310027002c009c3810027004c00cc12700332afc00cc5370033260c00ccacd003314cc00cc4dd0033129405240138062004e00580138702004e1ee80139306004e29884a8800b003c002c031000b002c002c381000b004c002cabf000b00e4002c0e7000b0394002c08b000b07c4002cac3000b0164002c1c5000b2b34002c019000b024c002c08f000b0bf4002c5d5000b2af4002c03f000b02fc002c07d000b130c002c00500ab0c3402ac34900ab0f8c02ac08505a10066005801980720066009801987020066045801980b200660e28019959a006600780198122006600c8055957a015601e805580c2015600b8055850a075a00cc00f0033004c00cc0390033022c00cc0590033002c00cc0e7003300c400ccabf00330e0400cc1f100332b0c00cc1c500332b3400cc0910033039400cc0ab0033140400cc1b9003326e400cce67003301c400ccde3003336ac00ccd83003335ac00ccd1b00331a9c00cc027003335ec00cc5450033158400cc7b70033004400cc5590033156c00ccce90033313400cc4d500330c8400cc67d0033006c00cc32700330b9400ccd0f00330cbc00ccd770033147400cc55f00331be400cce2f003315a400ccf5f00333bbc00cc0bf003301f400cc981003325dc00cc5b1003338dc00cc5970033391c00cce5f0033160400cc09d0033027c00cc43b00330b8400cc23b00333d0c00cc0550033336c00cc2b10033005400cccf1003338a400cc3f500331e7400c409f8a4a027e10a8170813b0ebc04ec645013b07c404ecac3013b039c04ec00b013b0e0404ec189013b09a404ec123013b096c04ec081013b2a2404ec2d1013b138404ec2af013b0ecc04ec23b013b03b438e4091801602460738091806202460728091957e02460f88091958602461c0809180e2024628080918c8a02460dc8091832e02461f180918176024605a8091869202461a7809184660246002809189ca024629280918876024611d809180fa024655e8091807a024615680918122027609c809d840602763e5874a80fb09743c840598062016601c805981ca01666f1805981ce01660098059957e0166045805983e201665618059815601666d580599b0601666b580599a3601663538059804e01666bd80598a8a01662b080598f6e01666748059989a016626a80598642016633e805980360166193805985ca01666878059865e01666bb80598a3a01662af80598df2016671780599ebe0166071805981c201660058059801e0166777805980ae016628a8059835e0166234805988d6016628180598a66016606180598766016620d805992ee016600a8059885a016671b805987fa01661fa80598f3a01660ba80599c8e016666d8059959a016673380599e86016667880598256016668580598e8a01662fc805980b201f6352807d880201f61b0807d8e2e01f6390807d8b0e01f66b9807d98ee01f655e807d856201f6284807d8a2201f6031807d84ba01f6714807d81d601f62ae807d893201f6063807d8d1e01f618a807d9cbe01f618f807d8b0201f2045c031011700e4045c01301172afc045c00b0117003c045c3810117022c04ec6f7013b06fc04ec1b7013b2af404ec095013b028c04ecacd013b097404ec09d01bd022e01c808b81ca022e073808b8016)) (q (ReplayFast.packedGroup 6 0xee19c803b9aee00ee352803b8ab600ee28e803b9ae600ee19b803b8a2200ee3db803b866a00ee2ca803b8df200ee717803b9c8e00ee000803b896200ee347803b9c5600ee721803b9cc200ee2c0803b8076013e23e804f8006013e11a804f8b62013e2c7804f9cb6013e1fd804f870e013e79c804f9e6e013e2c4804f88ae013e77b804f854e013e38780fe8077160401dc62f00770fd401dcf4300773bbc01dc3e30077155c01dc55300770c3c01dc0650077280401dcad900770a9c01dc4530077277c01dc23f0077389401dc259007738fc01dc03b009f3974027c14502a500ee2d8803b8d0a00ee1c5803b82fe00ee11a803b8c9a00ee361803b8bee00ee363803b88b2249201cc1f100731dd401cc15f0073070401cc13d00730ee401cc4610073072c01cc4410aa90096005802589c200960188025800a00961ac8025801600961c0802587be00961ec802580d6009600780258e3600960c480258e3e009629b8025959a00962d5802580ae00962178025885a0096235802588d200961c98025940200960128039897e00e65618039944200e60bc8039871a00e63bc8039873e00e61268039895600e623c8039829a00e60a58039828e00e62e8803980be00e60308039957a00e655f803981960412012c031004b002c012c381004b1c6c012c71f004b0014012c46b004b11a4012cabf004b2354012cacb004b00e4012cac3004b28840124039801600e60c4803983e200e63ba8039838200e621a8039842e05c2007c00b001f1384007c031001f003c01cc0e500732b1401cc0050073039c01cc5f90073092c01cc78700730d4c01cc03b007302dc01cc09500730d6401cc00b00730e0401cc039009f037c114403b801600ee270803b801e00ee072803b958a00ee073803b8bf200ee125803b8f0e00ee1a9803b801600ee1c0803b8076013e1e3804f8a4a013e545804f9512013e4ff804f8876013e0dc804f88fe013e0bc804f885a10ba01dc0310077001401dc3590077002c01dc3810077003c01dc3530077039401dcac5007700e401dc3e30077039c01dc5f90077092c01dc7870077134401dc46b08f9003e379800f8016003e270800f801e00ee018803b800a00ee1ac803b801600ee1c0803b87b200e6187803989e200e64fc803995161182007c031001f0014007c359001f002c007c381001f0f7c007c4a9001f2b14007c031001f0014007c359001f002c007c381001f0f64007c30f001f0f7c007c4bf001f2b0c007c303001f1384007c037001f11f4007c46b001f1494007c44313f10016002800f958a003e0728738800b00e4002c0e5000b039c002c00b000b003c002c00500770e0401dc71b00770d4401dc7b1007713841e34039801e00e601c803b811a00ee04a803b800a00ee018803b801600ee1c0803b895200ee0b3803b87ba00ee565803b87a6058201cc00b00730e0401cc0050073003c01cc4e10073106401cc1690a4900de1258038801f003c01bc00b006f260c299400f801e00de2548037835e00de0498037801600de01d803781ce00de07280378baa00de01f803781ce00de02b80378bfa00de1d98037826600de2168037831200de01b85f8807700c401dc00f0077023401dc00b007711ac01dc05700770e0401dc1670077106c56540398f7a1342007c00f0073039401ccac50073039c01cc00b007311ac01cc0570073001401cc3b3007310b401cc039007707c401dc1a500772b0c01dc0c3007700ec027c4e1009f1c6c027c0e5009f2b14027c0e7009f17e4027c25b009f169c027c3950a6900e602b8039801600e61d98039801e00e62358039800a00e601c81c080772b1401dc7a50bd100e6216803981ca00e6562803981ce00e600580398e3600e62fc8039810200de270873c801f002c007c031001f0e04007402589c2009606680258d3e0096108802580fe1de2007c46b001f015c007c41b001f2b2c007c621001f0e5434f400580160016002800f8702003e0078025878e1382007c00f004b002c012c037004b2604012c4c3004b009401cc0050073260c01cc977007300e401dc4ff07a900e6073803981ca00e6562803988d600e602b8039869a00e62168039807200ee29b803b9cce00ee566803b9ad600ee68d803b88d200ee353803b804e00ee6bd803b99d200ee71b803b959600ee7af803b9bc600ee626803b957e00ee071803b81c200ee7b9803b870200ee008803b88c200ee21a803b9e8600ee170803b806600ee129803b958600ee6c1803b9a1e00ee061803b89aa00ee2a2803b865e00ee00a803b867200ee6bb803b87ea00ee3ce803b8b3a00ee2ad803b8a3a00ee1fd803b866e00ee3db803b8b2a00ee027803b875e00ee1ca803b873600ee056803b803600ee01d8051807e014609c805185a2014607d805181e61eea01dcde300772b1401dc45b00771db401dc5f900771c5c01dc7210075013e018804f958a013e234804f8066013e561804f8186013e1fa804f989a013e55f804f89aa013e190804f9b06013e170804f8a6e013e733804f959a013e674804f80ae013e1a6804f885a013e235804f9bc6013e68d804f8702013e777804f9ad6013e1f1804f8aae013e2d3804f8692013e2fc804f815a013e38b804f8e42013e00d804f864e013e66d804f99e2013e01d804f807e013e09c804f81de) (ReplayFast.packedGroup 6 0x4e5658013957e004e45f80139192004e7a180139ebe004e26180138702004e77780138cfa004e2bf80138036004e66d801398ee004e009805980c60166678805981f6016623a80598932016609c80598d4a016618a8059807e016601e8059857201666b980598a16016655e80599c36016619a80598962016671680598df2016634780599c8e016671480599c4a016600080599c86016671f80599cc2016672e8059828a01662c08059870e01661fd80598b1201662ce80599dee016629e80599eea0166284805981d6016639780599de6016619e80598dfa016672b80598b6201661c5805a807305ac01cc1710073017401cc14d0071015e0c48057801e015e4c180578016015e2348057800a015e5ba80579596015e0198057886a015e04184b4809f00c4027c025009f0394027c0e7009f003c027c00b009f11ac027c469009f0014027cb75009f2b2c027c359009f0e04027c787009f17e4027c24b009f1344027c6af009f012c027c7cb009f11fc027cac3009f08a4027c0b70969012e23e804b87c6012e2a8804b861e012e185804b88a6012e566804b872627f201cc14301790096005802588d600860188021800a00861ac8021801600861c0802187be00861c68021872a10ca007c00f00431384005400f804a003e018800f8016003e1c0800f8a4a003e221800f878e003e002800f8042003e55f800f91aa003e565800f811a003e04a800f801e00e60c4803986b200e625480398c5e00e60b3803987c600e6073803981ca00e6070803981c600e60608039861e00e656280398a5e00e61f48039887600e621a803982e600e60198039958600e6055803980760352012c005004b0084012cabf004b2354012cacb004b0234012c095004b003c012c189004b00c4012c00b004b0e04012c1af004b1124012c71b004b009401cc4ff007305ac01cc0c102cd00960188025801600961c08025804200960078025831200960d780258892009638d80258a6e009656680258726009602b8025800a009655f8025885e0096216802591aa009656580258e3e009609e802588d200960468025812a00961ac8025895200960b3802587c600960608025861e00960b98025940200960258025955a013a010c00f00430624010c021004b2b14012c1fb08910086005802189c200860188021801e00860c480218e36008638f8021804a0086028802181c60086070802181ce008600580218a6e00867338021800a008655f802191aa008671b8021959600861c080218a4a008621a8021887600861e38021807200862808021847600861588021836e00860fd80219bc600866d580218cf200866c180219ad6008668d802199d20086170802184a6008635380219a1e008619780219aee008628e80218abe008637c80219c5200867218021989a0086561802189aa008619080218cfa008600d8021864e008666d802199e2008668580218d4a00866b980218a2200862ae80218d1e008671280219c7e008672e8021870e00861a180219af600862a280218ac200863db80219c5a008672380219cc200862c080218022008619c80218ab600862ca8021800200863228021959a00861c98021917e008646480219ebe00867a1802186b20086777802187ea008631780218d6200860a280218b1200861fd80219dee008602a8021957a008602080218dfa008619e80219de60086397802181d6008628480218b0e008600a802180f20086187802080830c84020c01b00830c9c020ccdb008333c4020cd0b00831a94020cd7300831444020c55d00831a3c020ce25008338fc020ce570083146c020c5b100830c8c020c23500831434020c57b0081015638f80558e3601560c480558f3201561568055829602f2028c03100a3002c028c38100a30014028cabf00a32354028cacb00a306e4028c35900a30f64028c77d00a30174053403991aa00e656580398cf200e65618039837200e60cc8039836e00e60fd803986b200e63de8039815600e607380398c6a00e61ec803989ba00e62f88039820200e60578166804b002c012c4e1004b0014012c031004b009401ccabf0073235401ccacb0073038c01cc0e10073003c01cc00b0073015c01cc42f007310b401cc46b007311a401cc71b0073062401cc71f007314dc01ccacd00730d6401cc38100730e4c01cc03900a312fc028cac300a32884028c62f00a300ec028c04f00a311f4028c38d00a30e54028c4d100a312ac028c24d00a30534067404f87c6013e2ab804f861e013e2298a008077065401dc14700771ddc3744039806200e60058039870200e600780398e3600e60c480398e3e00e629b8039959a00e61c98039800a00e60128039957e00e646a80399c6e00e65658039919200e607280399bc600e6626803981c600e6070803981ce00e602b8039885e00e60ce8039885a00e67af803988d600e623480399cce00e667480399a3600e639080398e2e00e67a1803986b200e677780399ad600e600880398cfa00e62b78039807200ee561803b9b0600ee510803b944e00ee3de803b89aa00ee055803b802a00ee00d803b8afe00ee63b803b802600ee7b9803b88c200ee1fa803b8c5e00ee2ce803b85ca00ee162803b886a00ee1a1803b99e200ee170803b81f600ee6bd803b9a2200ee031803b8a8a00ee197803b88ea))) (q (q (ReplayFast.packedGroup 6 0x65658001957e000605580019b5600066c180019ad6000668d80018d4e000667480018a4a000621d800180e20006170800184a600066878001865e00066bb80018a3a00062af80018df2000626a8001989a000619080018cfa000600d8001864e000666d800199e2000668580018d4a00066b980018a2200062ae80018d1e000671580019c86000601680018312000601d80018476000615880019c4a000671f80019cba00061c3800193de000679c80018e42000638b800193ee000601380019af600062a280018ac200063db80019c5e000672380019cc200062c08001802200062ac80018ab600062ca800180020056566801581c6005607080158886005645f8015919200564bb801592da00567a180159ebe00565218015898600561ac80159dde00561fa80158c5e00560a280158b12005602a801587f6005677b8015957a005602080158dfa005619e80159de60056397801581d6005628480158b0e005600a80378f9600de37d80378b4a00de55d8037951a00de0dd8037891200de2fa8037839200de08080378b9e01ba016c005005b003c016c00b005b260c016c025005b039c016c031005b0e04016c021005b2b0c016c013005b0f1c016c0e5005b021c016c1c5005b399c016cb75005b38dc016cde3005b2b2c016cabf005b02ac016cdab005b360c016cd6b005b1a9c016cd1b005b009c016cd7b005b1514016c561005b1edc016cce9005b1494016c43b005b01c4016c2e1005b094c016cd0f005b0cbc016cd77005b1474016c55f005b1be4016ce2f005b391c016c4d5005b3134016c321005b19f4016c01b005b0c9c016ccdb005b33c4016cd0b005b1a94016cd73005b1444016c55d005b1a3c016ce2b005b390c016ce61005b1604016c011005b1564016c55b005b1654016cacd005b22fc016c8c9005b25dc016cf43005b3d7c016c359005b3bbc016c5f9005b092c016c037005b1f2c016cc77005b1abc016c015005b08ec016c04b005b0fd4016c79d005b0ac4016c095005b0cc4016c52b005b3894016c285005b161c016ce3f005b0104016c2730a1100960098025806200960058025870200962928025800a00961ac802587be0096012802d82d200b62548418804b00c4012c005004b0d64012c00b004b0e04012c3df004b12a4012c013004b002c012c381004b1494012c00f004b260c012c051004b058c20c40218902004e005801389c2004e005801388d6004e2348013801e004e4bb801392da004e002801396ea004e56580138062004e1ac80138702004e00980218e360086231802180420096073802581ca00963c38025810e00962fc802588c20096125802589a20096012802d8f9600b6025802d88fa00b612c802d87c600b62a8802d847a00b64e884a2804b2b0c012c1f1004b063429340218016008623580208027002c009c469002700c4009c0050027003c009cb7500272b2c009c98300272afc009c4c300270d64009c38100270094009c0e700270384009c0e30027013c009c1890027015c009cac3002718bc009c013005b00e4016c093005b12a4016c1af005b0304016c0b7005b10d4016c3f3005b04cc016c173005b18cc016c0fb005b03cc016c0f1005b00fc016c02d00b310a402cc36d00b3189402cc3470619004e0028013801e004e5ba80139c6e004e0188013804a004e07280139bc6004e6b580139a36004e4bb80138016004e23480138d4e004e01380139af6004e0088013809e004e02b80139b06004e2a280138672004e2ad80139306004e67480139586004e1fe801384a6004e6878013865e004e6bb80138a3a004e19b80138f6e004e2ca8013989a004e5658013957e004e26a80138642004e0c480138a6e004e7338013959a004e4f780139e72004e39080138e2e004e071801381c2004e073801388d6004e45f80139192004e7a180139ebe004e52180138986004e1ac80138702004e777801387ea004e31780138072004e28a8013886a004e7b9801380b2004e33e80138afe004e3de80138026016e00d805b99b6016e63b805b87c6016e678805b80c6016e23e805b8006016e11a805b8b62016e2c7805b87f6016e2ce805b802a016e536854280b3001402cc00f00b32dd402cce3700b300c402cc0e500b3378c02ccd6b00b3346c02cc6a700b3009c02ccd7b00b3004402cc54500b30ce402cc55b00b3260c02ccce900b3094c02ccd0f00b30cbc02ccd7700b3147402cc33700b31edc02cc59500b3313402cc32100b3002c02cc18900b314dc02cce6700b32b3402cc9ef00b33ce402cc0e300b3038402ccacb00b32afc02cc8bf00b3232402ccf4300b33d7c02cc4c300b33bbc02ccdab00b300ec02cc67d00b3015402cc55f00b308ec02cc01b00b31be402cc2b100b30c9c02cce2f00b338a402cc04100b3336c02cce4700b3390c02cc6fd00b333c402cc00100b3398402ccd0b00b3160402cc6a500b335cc02cc51100b3157402cc68f00b3389402cce3f00b3397402cc14500b30e1c28b4013800a004e007801396ea004e71b80139bc6004e6b580139a36004e3538013804e004e6bd80138022004e2a280138672004e2ad80139306004e674801384a6004e6878013865e004e6bb80138a3a004e19b80138f6e004e2ca8013989a004e19080138016004e29b80139cce004e56680138062) (ReplayFast.packedGroup 6 0x36391800d8a6e0036566800d8c42003600f800d95360036006801586b20056464801587b200562d58015861200561888015802a005e55e801780c2005e01e801789ae005e0688017802e00660158019808e006615e866a802b2b3400acad3002b18fc00ac489002b088400ac1d3002b08d400ac01b002b1cb400ac96d00910036310800d871a00361ca800d801a005655e801580c2005601e80158032070a006c001001b2b4c006ca09001b07e4006c3b3001b1ebc006ca9b001b2b34006c01f001b0974006c00d002b122400ac5ab002b1244066400d844200360e9800d8a5a00360068760800b004c002c027000b2b2c002c021000b002c002cabf000b0094002c02d000b003c002cad3000b0004002c7af000b0da4002c4ed000b2824002c5eb000b1c2c002c483000b1884002c01f000b19bc002cacd000b23f4002c0cd000b124c002c419000b008c002c047000b2af4002c05f000b0574002c63f000b1244002c3d9000b16ac002c015000b0c24002c031000b22fc002c235000b006c002c041000b130c002ca43000b12dc002cac3000b0e14002c005006f092c01bc7bd006f00fc01bc22b006f069c0994031800200c63d7803180620be2016c00f005b0004016c7af005b2b4c016ca09005b007c016c667005b010c016c8cf005b0114016c4c3005b0ecc016c467005b0b34016cac3005b08c4016c76d0ba5009e55f80278002009e569802794121922009c00b00270084009c013004f14942704013957e004e56980138016004e0108013804a004e00780138802004e55e80138002004e3d780139412004e0b5801380ce004e566801384ba004e009802791e6009e034802780ba009e02f8027804e00b60168037819a00de3108037806e00e645f8039846a00e6001803986b200e61ec8039861200e62d58039808e00e631f8039803e00e61b48039803600e6261803980720a0a00dc42f0037280400dc207003707f400dc52d0037006c11e40418e42010638b804195a6010632f80418fda010631e80418082012e521804b896e0e12020cad300832af4020c63f008310bc020ca010083081c020c1fd008314b4020c39905b500de5668037800200de5698037941200de3d78037802600de479803785f200de018803786d201ca018c00100632b4c018ca09006307e4018c3b300631884018c04700632b34018c25d0063007c018c49100630f64018c5ab00630c24018c4b700632b0c018c00d0063127c018c761006309dc018c52d0063164c018c2210bb5004e00985ea805b0004016c7af005b1144016c1550027004c54d402795a6009e55e8027820a2b32007cad3001f0624007c001001f1ebc007c185001f16ec007ca09001f1924007cacb001f1884007c0cd001f1064007c163001f01cc007c369001f0054007c34f001f0224007c359001f2b4c007c189001f0004007c7af001f0614007c5bb001f2824007c649001f2b2c007c34f001f13b4007c419001f055c007c0cd001f1884007c09b001f097c007c3b3001f10b4007c0e9001f01fc007c4ab001f101400740258762009600080258f5e0096378802593720096566802580ce1cd2010cad300430004010c7af0043282428f401b8e6e1d82009c4ed0a490046569801183d600464c1801187b200461ac8426801f2b0c007c189001f0614007c25f001f061c007c4a7001f1554007c023001f0334007c251001f01b40f0400d9452003639682348017002c006c001001b06cc006c185001b08dc13c400b8022002e569800b8002002e0d9800b801e002e005800d805e0036504800d958a0036009800d95960036310800d80360036006802186b2008603b8021869200862fe8021876600860008021957e008600f80218312008650480218e3e00861d880218266008624180218bd6008601f802184ee00861178021812e00860d08021959a0086119802191fa134a006cad3001b006c006c189001b1884006c001001b2b14006c1b3001b002c006c02f001b2824006c3d9001b1bbc006c309001b014c006c311001b2b34006c13d001b0ec4006cabf001b0334006c493001b008c006c483001b17ac006c01f001b011c006cabd001b23f4006c445001b18fc006cac3001b0034010c2350043000c010c72d004311f4010c761004311bc010c69100431c34010c0fb0043088c010c0090ae1006e310801b8002006e0d9801b8016006e017801b802a006e04b84b2802b188400ac001002b282400ac3d9002b1bbc00ac30f002b0c2400ac311002b2b3400ac611002b108400ac9b9002b2afc00ac4a3002b27e400ac0cd002b124c00ac023002b007c00ac1f7002b081c00ac047002b2af400ac23d002b14b400ac4b70435004e56980138002004e50480138c922afa008c00100232b4c008c1b30023002c008ca090a3d003e000800f95a6003e0d9800f8016003e017800f9412003e228800f8bd6003e007801195a600460008011941200460d980118016147a007c3b1001f0d5c007c1570831002e3d7800b8e4e2b12000c00115a5001655f80058c2a0016300842880030004002cac5000b039439c4001801600062708001800a00060078001801600064c18001804a00060738001806200061c08001804200065618001802600061e3800181ca00060438001838a0006733800196ea000671b80019bc6)) (q (ReplayFast.packedGroup 6 0x26000800994122b4a003c001000f1ebc003c009000f003c003c305000f1e4c003c009000f0004003c00f000f2afc003c0e7000f1ebc003c305000f09a4003c011000f1ef4003cac3000f0014003c359000f1924003cacb000f0d4c003c0e3000f0384003cb07000f07c4003c3f3000f0424003c103000f001c006cad90c5d001e00080078f5e001e0078007957e001e1a980078016001e00f80078012001e182800784d2001e00880078f7a001e56180078c92001e565800783e2001e1f98007852a001e56680078216001e1d880078ec2001e569800781ce001e00280079192001e0da80078e42001e3df80078f82001e120800780ba001e2908007883e001e0068007807e001e01e8007800e004e1b480138906004e06d80138852004e55e8013846a004e2e680138a5a004e56d801392da004e43b801a800b0014569401194122b4a007c00b000500360b5800d8876107a004c00100131ebc004c009001b110c006c9b9001b2b34006c00d001f1b141a9400d8016000a004c00100130024006ca0915a500260058009800200263d780098a3e00260098009802e0026073800986a60026134800984c2002618280098d6600260728009801e002655f80098c9200265658009802a002600880098076002600e8009831a00260d68009834e0026561800987e600263a580098012003655e800d80c2003601e852080130034004cad3001314b4004c01900130024010c483004308ec010c43b013d0076565801d81c60076070801d8f1a0076114801d8456007605c801d892200760a6801d828600760b5801d8c5e007200cc00d00332afc00cc64900332b2c00ccad3003314b400cc0090033191400cc13300331af400cc5770089005607380158016005600080158f5e00563a4801588fe005600a8ac2802f002c001401395a6004e00580138002004e3d780138026005e073801786a6005e134801784c2005e18280178d66005e55f8017803e005e32480178ec2005e0da80179596005e00780178332005e00a80179586005e3958017801a005e39680178eca005e1808017869a005e2e580178022005e4f780179192005e11e8017833e005e11a801794c6005e0a780179536005e0de85de802b07c400ac029002b04f400ac62d002b042c00ac7190c65004e0058002801f0004007c1ab001d0046276801189c20d92007c0b7001f0304007c229001f05ac007c4ed001f141c1b2400d8b362b4a005c00100171ebc005cad300172824005c51f00171c6c005c3530017002c006c00d001f1064007c001001f1a74007c06115790036000800d8016003634e800d811e2af2005c00d0017002c007cad3001f0004007c237001f1ebc007ca09001f147c007c0e5001f1064007c165001f07ec13c400d80160036000800d846e0036072800d957e00360d8800d802209e2005c0010017002c006c61f157d002e000800b8f5e002e569800b9412002e38d800b86aa002e005800d8a3e00364dd800d86060036006800f8832003e117800f80d2003e030800f959a003e384800f957a003e325800f8b6a003e026800f8db2003e3c7800f8f2a003e1d6800f8796003e3b0800f9536003e4b6800f8326003e302800f86ea10ba006cabf001b12a4006c649001b1884565400b8002002e005800d8c3e2afa005c00100171ebc005c71b001726ec005cad300172824005c3030017092c005c3550017147c005c00b001b1064006c069001b019c006c75d001b2b34006c367001b2afc006c19f001b007c3b0400b8e36002e1aa800b957e002e046800b812a002e324800b9596059a001c7390007003c001cabf00072b4c001c00100071ebc001c00300172824005c64900172b2c005c00b001b0044006c00d0027004c00ac6210951004e56980139412004e32480139596004e33380138086004e4678013808a004e2618013836204ca005cad300170004005ca0900171924005cacb00171ebc005c51f001500465698011800200460c48011830a004601080118f5e00462dd80119412004632480119596004631084a8801f2afc007cad3001f0004007c7af001f2824007c649001f26e4007cacb001f2b34007c6ff001f0be4007c9f3001f0084007c3b1001f0614007c5bb0cdd00361c4800d818a00362f5800d8a3205aa001c73900070004001cad300072824001cabf00070084001c003001b189c006cacb00172b4c005c0530021001634082f88007002c001cabf00070084001c0250007003c001c00100071ebc001cad300072824001c01f0007004c001c02700072b2c001c02d00071884001c005000714dc001c4350007141c001c43b00072b34001c03300072b0c001c72300070034001c70b000723cc001c8fd0007127c001c23500070334001c49300071064001c0230007000c00ac72d002b011c00acabd002b017c00ac15d002b1d8400ac015002f0d6400bc3d9002f16ac00bc309002f03ec00bc13d002f069c00bc0170033290c00cc3850033092c01a4017959a005e5698017885e005e5008017944e005e296801788fa005e1068017884a0cc200ac2f9002b130c00ac39b002b09dc00ac0fb0b9d003655f800d80260036013800d95960036005800d80420036012800d805a0036002800d80020036569800d941200363d7800d801e003621a800d88760036019800d9586) (q (ReplayFast.packedGroup 2 0xc000c0e50003000439c4003958a0006001800195aa00060008005805e0016001800595aa00161c08005878e1382001c0010007001c001c0090007000c002c0e7000b2afc002c01f0009000e0058002800b1ebc002c6f1000b2b4c002cabf000b1f14002c8cf000b17ec002c3b3000b0014006c62b0ba5) (ReplayFast.packedGroup 0 0xac10003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002000000000000010000001000000181010002000000001820221001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000000000000010000001000000181010002000000001820221001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002000000000000010000001000000181010002000000001820221001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 36, 41, 45, 53, 59, 60, 97, 112, 120, 127, 128, 156, 184, 241, 256] 0x10002000000000000010000001000000181010002000000001820221001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 63 ≠ false
    have hv : Q7.OrbitH7.ext p d 63 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
