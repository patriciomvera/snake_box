import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x15687c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b886))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11318d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23846c8c9)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1161a5) (leaf 0x139e6c4d6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1b63346588b)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c23746c861)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x820e418829)) (.fork (leaf 0x1e230458891) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1ca32462885)) (.fork (leaf 0xf21a432829) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc748d1)) (.fork (leaf 0x115197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e234464891)) (.fork (leaf 0x1f21e43b869) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13222442809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2dc53897) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x2b9)) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbc571238))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c49817) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1d22a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d232462849)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13a26c4988b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1021fc3c861) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10e1e9)) (.fork (leaf 0x1962ac4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(start h 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x18c7112ae)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c61ac31823) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346588d)) (.fork (leaf 0x102175) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1d639c71863)) (.fork (leaf 0x14a23444885) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae32463887)) (.fork (leaf 0xda1ac3182b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xea15429845) (leaf 0x9211404805)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1f22043c869) (leaf 0x12681c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23c4748c9)) (.fork (leaf 0x115189) (leaf 0x108609264))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x1e23a4688c9)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1766e52a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee19c31847) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x16e2644b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x6604c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1c22844e899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de39c718c7)) (.fork (leaf 0x14e25c47887) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1ce38c33863)) (.fork (leaf 0x17e2dc59897) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1de1fc3786b) (leaf 0x121892))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ea3545a875)) (.fork (leaf 0x17626c4988b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14621c42883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a452885) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xb4561234)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x188f0a2ac)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622844888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f43d875) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e29c51827) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c4584b)) (.fork (leaf 0xf21d432855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x113183) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x820fc1c837)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21a424829) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1b22844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622b45582d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e43a869) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1141a1) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1922a44c889) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x63e)) (leaf 0x1822c450841)) (.fork (leaf 0xd219c31827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2644b887) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f636c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x60040)) (.fork (leaf 0x1d22a444829) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14e23c44887) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f23643c859)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d236464849)) (.fork (leaf 0xda1942682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1021f43c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15e23c1780f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a23445885) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xb355f2bc)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(finish h)⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082101201401802003) (leaf 0x18ff182b0)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xea1b432863) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622a453829) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1e43b857) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x18a29442805) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf21a42c849)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19231c43847)) (.fork (leaf 0xf61ac3184b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10f1dd)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x9a11406805)) (.fork (leaf 0x15a2944682d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f21e42c839) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10f1fb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a464869)) (.fork (leaf 0x13623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x119802)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 33, 65] (by decide)),(inc h 63 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x114a27)) (.fork (leaf 0x16e25c43817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x7c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f21e43b875) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x12ee5627a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19226444887) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1fc3784f) (leaf 0xce595242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1151df)) (.fork (leaf 0x14624c42883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1c628c31823)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d452885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a2344280d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xb5d642c6)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1887092ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c899)) (.fork (leaf 0x104a07) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1e43a855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237450861)) (.fork (leaf 0x110a1f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a424829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b22844c897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x10d1ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e238468851)) (.fork (leaf 0x1f21e43b859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1101a1) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15226448889) (leaf 0x106605408))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1c236450899)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x2bd)) (leaf 0x1822fc58841)) (.fork (leaf 0xee1a433863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1fa1f43685d) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5b036)) (.fork (leaf 0x1d22a452829) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e22443883) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1d2364688c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a26c4981b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1021fc30841) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12223c0880f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424845) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15a29451885) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1111e9)) (.fork (leaf 0x13a23445885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xb255d2b8)) (.fork (leaf 0x1f62ec598ab) (leaf 0x17d6f32a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x158880)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xea1a432863) (leaf 0x11c888))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b45686d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1141d9)) (.fork (leaf 0xfa1ec3685d) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15229c52829) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1a23346288d)) (.fork (leaf 0x10a175) (leaf 0x123816))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d638c51863)) (.fork (leaf 0x18a29446885) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x19231c24847)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce32463887)) (.fork (leaf 0xde1ac3184b) (leaf 0xc6585308))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3a05406805)) (.fork (leaf 0x1622b45282d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1f21e434859) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23c474869)) (.fork (leaf 0x13623c4688b) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1e23b4688cd)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xce18c23827) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e25c49817) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214424811) (leaf 0x73)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c23045089d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13222443885) (leaf 0x131832))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1021f43c875)) (.fork (leaf 0x17e2dc59837) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x10e1f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fe37c6785f)) (.fork (leaf 0x14622c42883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x1f61f43d83b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a27446885) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xb4d622c2)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc5f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15787e)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1a626c4b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464859)) (.fork (leaf 0x1021f43d85d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ce2dc53887) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1d432855) (leaf 0xd259d244))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d639471863)) (.fork (leaf 0x14a23442883) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61b435863) (leaf 0xc458123c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x10a20c02803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e43a839) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3103205409011221842008) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1a2334648c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1702c050040)) (.fork (leaf 0xde19c31847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x13225c43817) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc3)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23d474879)) (.fork (leaf 0x1422744c891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e23c43883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1021fc3085f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1da1f43682d) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1762744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1021e430841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x3a06c0a813)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x135e6427e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11a884)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x2b5)) (leaf 0x1101bf)) (.fork (leaf 0xda19431825) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c49887) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fa2043e86d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x42004)) (.fork (leaf 0x1622a452889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1181f7)) (.fork (leaf 0x17e2844f88f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x3105209411821441004) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xc21742884d)) (.fork (leaf 0x10f1b3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ae31c43847)) (.fork (leaf 0xd618c2582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3e861) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd212414809)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a4648a9)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xb0559232)) (.fork (leaf 0x17e2ec5589b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(start h 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xd219c24829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc768d1)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x106151) (leaf 0x7f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1f22043c877) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c230450899) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15226444885) (leaf 0x105603404))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x19231444885)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x10d19b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c237c6c861)) (.fork (leaf 0x14621441803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x720dc14827)) (.fork (leaf 0x1e2304588a9) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464899)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1111a5) (leaf 0x13966b280)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xb6d662ca)) (.fork (leaf 0x1822fc5d8af) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 39 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1568fc)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xb7567236))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c236464899)) (.fork (leaf 0x10317b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1e43a865) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c237468861)) (.fork (leaf 0x10ea1b) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf21a41c829)) (.fork (leaf 0x1e230458831) (leaf 0x15a6ad558)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231442845)) (.fork (leaf 0xd219424829) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234464851)) (.fork (leaf 0xf21dc2c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1922a444885) (leaf 0x106605262))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x2bb)) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1a433863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1be36c6989b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x5a034)) (.fork (leaf 0x15229444829) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231444849)) (.fork (leaf 0xda1ac2682d) (leaf 0xc958b240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1021fc3c841) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c45788f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1101e9)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1762cc5589b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(start h 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x18c711620)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1a432863) (leaf 0x11c808))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x3b03e0700d91ac35064058)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1622a4538a5) (leaf 0x13d6734e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ba344668c5)) (.fork (leaf 0x108175) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18220420821) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c51863)) (.fork (leaf 0x18a29444885) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xa213424845)) (.fork (leaf 0x1762d459893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ae32463847)) (.fork (leaf 0xf61bc35863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605009912c25044018) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11221404805)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f22043c839) (leaf 0x12689c))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13265d27c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23c4748a9)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1ae2644b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x78070)) (.fork (leaf 0x1762b45582b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1422744c821) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de39c718a7)) (.fork (leaf 0x3185309611021c41006) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1d638c35863)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfe1bc3384f) (leaf 0xccd92242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x17626c4981b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x12622c42883) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xc21741081d)) (.fork (leaf 0x1e2304588af) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a2b452885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xb45612c0)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x188f0a612)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c619431823) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x340580a012223044010) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f236464899)) (.fork (leaf 0x1021f43d86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ea1e43a855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce39471863)) (.fork (leaf 0x114a27) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf21dc1c837)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x19a31442845)) (.fork (leaf 0xde1b435863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4688b1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2a04c02803)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1f21e43a859) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c629c528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 61 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 9 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee1bc33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1ae2644b887) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x124818))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d239c718c7)) (.fork (leaf 0x18e23c44887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1021f43085d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1d232444849)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f430841) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x19e23c2780f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15369f53c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12781e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16a2a452885) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15a2744688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc216428821) (leaf 0x11a804)) (.fork (leaf 0x1f62ec5983b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x2b3)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xda19431845) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021f43a86d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15229c44829) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1161f7)) (.fork (leaf 0x14227c4d88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042804) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x19a32c2684b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0xf61ac3182b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1121dd)) (.fork (leaf 0x1021fc3e879) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e21c07807)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x110a1f)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a454869)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1c22043085f) (leaf 0x119882)) (.fork (leaf 0x17e2ec5983b) (leaf 0x179eec2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(start h 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 112] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x104151) (leaf 0x7e07c)) (.fork (leaf 0x1762ac5182b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1021e43b869) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1822844c891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13224444885) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1fc3782f) (leaf 0xced96242))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x116a2b)) (.fork (leaf 0x12621441803) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x620b414825)) (.fork (leaf 0x1e22c456831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x128820))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b446885) (leaf 0x10de14426))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xb65652c8)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1847012aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(filled h 61 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x188709610)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1a224447889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1f23846c859)) (.fork (leaf 0x10817b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16e2a453827) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d63346584b)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234450861)) (.fork (leaf 0x112a23) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1131b1) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1aa33462885)) (.fork (leaf 0x1d21e434829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1131ab) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d434859) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1121a1) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19226448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 61 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2bf)) (leaf 0x1822fc50841)) (.fork (leaf 0xd219c31847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2644b817) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5d03a)) (.fork (leaf 0x1622a444829) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23dc74879)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12e23c44887) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1021e430859)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464849)) (.fork (leaf 0xfa1b43282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d45a875)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1021f43c861) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x152e9e53a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c69897)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a29451885) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1131e9)) (.fork (leaf 0x15a23445885) (leaf 0x133836))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762cc5583b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x158900)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xd219431825) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622a453889) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1e43b867) (leaf 0x123896))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d1f7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14a23442805) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc216428849)) (.fork (leaf 0x16a2cc51893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x10e1dd)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5a09406805)) (.fork (leaf 0x1da2b45288d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f21e434839) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1c629c51883) (leaf 0x132e5e4ba)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15623c4688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xf3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc3a839) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15226444887) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1021fc3c877)) (.fork (leaf 0x16e2cc53897) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1fc37867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10113f) (leaf 0x10f1f5)) (.fork (leaf 0x17626c4581b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x11621441803) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10218420821)) (.fork (leaf 0x1e2304588ad) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ca2b452885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19a27446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xb55632c4)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1578fe)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c619c31823) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b23244c859)) (.fork (leaf 0x1fa2043e87b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16e29c43827) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ca38c51863)) (.fork (leaf 0x18a29442883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1021e420839)) (.fork (leaf 0x16e2d459833) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19e32463847)) (.fork (leaf 0xda1ac3184b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba15429815) (leaf 0x5209404805)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae34c49853)) (.fork (leaf 0x1021e434839) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x113189) (leaf 0x132834))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1c2364688c9)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xde19c31827) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426849) (leaf 0x64048)) (.fork (leaf 0x15a2ac5188b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x101177) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844e899) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14e23c43883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1ca38c32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1da1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12621c42883) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a624c29813)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2a452825) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xb3d60234)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x180efa2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 1 1 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b7)) (leaf 0x1171bf)) (.fork (leaf 0xea19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1be36c698cb)) (.fork (leaf 0xfa1d43685d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x4c018)) (.fork (leaf 0x1622a452829) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc33857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3105209411021441004) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1141b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1021fc3e841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11e22c0780b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x15626c4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc768b1)) (.fork (leaf 0x114197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x107151) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762ac4582b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2384688c9)) (.fork (leaf 0xf21dc34859) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1822844c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444885) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x19a31446885)) (.fork (leaf 0x1ee2dc59837) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10716f) (leaf 0x122814))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1422744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746c8d1)) (.fork (leaf 0x14624c45883) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x15229c14827)) (.fork (leaf 0x1e22c454891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23646a899)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1131a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11b806)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f419fcc3f067f034419fc67f1641007e169801f803e33e2169cceb05a70b4c676401f803e0cfe194833f80620cfe673833f99d20cfe668833f99a60cfe640833f99120cfe652833f86560cfe665833199720cc65b88cba865732ac65a4031865200c60188c8e86530ca4195c32318f10ca6194832b85a231a2194c32506530ca462c401f8642007a192c321064b0c94623432186420cae1938c3286430c84195c31f06570c74195cc1d0657307c195cc1306573054195cc0506572fc4195cbeb06572d4c5f6401f803e0cae192832b86520cae018832b86460cae168832b999e0cae655832b996a0cae623832b98b20cae634832b98f20cae647832b994a0cae6408c88806300c4195c32318f500c6018832b85a231aa018c329006300c462d4329864a0ca61948c4a864b0c94195c32718690c961908325864a308a190c31f06430c84603431f97fe0c7e1648c00803f007c18fccab196d007e00f831f86520c7e018831f86460c7e168831f864e0c7e653831f99520c7e64b831f863e0cae61a832b98960cae62d832b98d60cae63d832b9902323218fc325063f0c8418fcc21063f308c18fcc15063f301c18fc18f1801007e18f801f8646007e168801f8062007e194801f864e007e192801f8642007e18e801f9922007e649801f98fe007e63d801f98d6007e62d801f9892007e625801f987a007e61a801f9842007e611801f9826007e604801f803e0cae5f58bf086530c9c194c329186d0c9e6158327859630b218fc323063f0c7c63e432398de0c8e0018c70863f0b4418fc31f18d90b4662f82d185a2318218fc031063f0c7c62e4031866200c61948031989a00c66278031987a00c661b8031985600c60188c2c863f0c7c191c33118a10c7e191831f863e30ea191c32706470c8c614432786560c9e1938c1086570cfc195c32b17f90cfe813833fa04a2fa2198c31f06630ca461c431f86460c7e18f8c2686470c9c191c323181d0c9e1958327864e2fea195d0250657408c5f34329863e0ca61928c24863f0c8c18fc31f18190c8e193832386462fe2193d023064f40845f24325863e0c961908c0a863f0c8c18fc31f17ed0c8e8108323a03e2f8a190c31f06430c745fa431fa03e0c7e80e8be0863b407418ed01b17bd0c361868fd486370c347e9430f9fa20c3659a8fce8017002c736430b801639aa184c00b1cd10c1e0058e668607002c73243019cc6002e5958e6080130024005cbb300150bfe00482ff9762002a003c009000f2ebc0054005800a001e5d2800685f3001417ccba3000d0bb600282ed9742001a171c00905c72de40054003800a000e5b7800680030004001cb6b00050b5600082d596d2000a169c00105a72d9c00142d180020b465b2800285970004165cb5f00050b2600082c996b6000a162cb37058b2cb45a442c3966a0b0e5958b46857f2cb415fcb3716890af659582bd966a2d0a15ac9f900150ace4fb800a852f27d4005429393e6002a146c9f100150a064f7800a84ff27b4005427b93d6002a13cc9e9001509de4da800a84eb26c40054273935e002a138c9a9001509864d3800a84bf268c005425b933a002a12cc999001509560058255932a0022129c00b04a7264c004424f8016093e4c88008849b002c126c98f001109260058249931a002211ec00b047b262c004423b9252001a11cc925000d08de48f80068467247400342319236001a116c919000d08ae4788006845323bc003422791da001a106c8e7000d082e472800684132364003420791a6001a102c007040b23440024203800e080e46780048403001c100c8cd000907fe00381ff919600120fec00703fb232400241f7800e07de463800483eb229400141f38ed6000a0f7c7630005079e3b0800283b71b4400541d98d9e002a0ebc6cd001507563518002838b1a8400141c18c2e001a0dec615000d06ee3088006836b183c00341b18c1a001a0d7c603000506b62ef80028357176c00141a58b5a000a0d1c5ab0005063e2d3800283131174004418388b600220b8c457001105be22a800882d711440044167889e00220b1c44d00110586225800882bf10d4004415d886600220adc42f0011055e216800882a710ac0044151885200220a1c427001104862118008823f107c004411d883a002208dc41b0011046620c8008822f105c0044115882a0022081c413001104060048101881a002a07fc00901ff102400540fd801203f6203800a81f70e2400240f9870e0012072c383000903761c0800481b70dfc00240d786ce0012069c363000902fe1b08004815f0d7c002409f86b2001204dc355000902461a98004811f0d44002408d869e0012045c34d000902261a58004810f0014043c349000d02160028085868e001a041c00501070d0c0034081800a02061a0800680ff0ca4000407d8642000203dc31f000101e60ec800080ef075c000407582420022032c11b0011018608c800880bf0404000405d81fe000202dc0fb00010166047800480af0234002405581160012029c0890009011e04380048087021400240418102001201fc07f000900f603d80008077000401dc077000500e602f8000806f0174000403580b60002019c059000100c602b800080570154000402580a60002011c03f0001008601e8000802f00e40004013806e0002007c0350001) (ReplayFast.packedGroup 6 0xe74076454b8906152e15784328a1b11b4286c46b0a1b1434526454987762cfa263c4c7164913ee27d8b3c8a872cec2a1c9fd15ed15064e9854188222aea014c0290a832d44017453d882214f624d8aba80532c74014c0410053015c01440f581ea2c8229cc655163d08ee11d82be8a6f2c9429bc2150a6f1e5429bc1ed164d14c648684fe8a53135c1f44527917a2cc210ac2151649147e3c4851f8f1e146e1218b268847108c59d432b82560caa28cc7770a331e0c28cc12b038d143645c8b308a131ddc41a45079662141e1978317854e0c42189cb3106270c4c18bcb9d062d140659e850184ae140624d83e082d7071c0b5c1d102d701840b5c16b058513fe4e88ab289fb03b459044f5966213d650184f5852e228a277c6e709df1e443d742f385e62cba272cb2109cb1a4c272cbc30d2d138e235852a8427084c59244e18cb613863338b4089bf094414e44dd9652136e3bb882a89b3157c26cc2510535135e51584d794460b12269cb2509a709bc10844cf84ba133e12884cf88de131e3c48b26898704bc3d1421184222c9217cc2f91e65130617c8f2e897f0be479844af895e3e5a25ec4af1f3112ee17c8f34896b0be479b44b3895e3e6a17ccf2b05f30be479644af9f2612be17f8f94895b2cec256c38d095b14b4256c0dd07fd12ae1d584ab871a0ffa223c4471e9d129e2238f4a894b111c7a644a3888e3d4224fc4471ea512767b1849d877a3d92249c7fb0927200c249cb2509272cf4249c49b042112460f284918efa0602247c1e10301122e1288298890f157c59e40c38cca030e06184878856121e17c82bc8843001c2104481967612061ab84818a5a120607d82bc88ff157459e447d8efa2932237c7f3164d086610c8b24874b254c1d2c951074b2cec1d2c3a5166111961768465890a0d5a17dc2fb165d030e33680c381862c9a22fcb2908bf1abc415445d8a4e2cea22dc4ed0a55116617b8b2e88af1fec418445593a611564ea817a88a72ae4229cab308a709c4229c9c7058911462968b3a889f14a459d444d8d5e20aa225c1950897118c0e44449925e112649d82be888f3d1c223c0051e9110d635e882a87cf1cec1f34433887e1082218c257054105860b0843182e2073a217c163085f060c0e74279949e09e6526827984e609e613c82c4885b04bc3d1442b926a10ae4a482be824f049c215c139030110a659187a8884f251c46f442580d22c72046cb3b011b0234211c4850a4d106e003841b9412106a20fc251167910760ad82c2883721244d24419949e2cca20bc10d082f1acc5904415825e1e8a209c5a1163910465438411964a10462558b3c881f0e74207c399081f2c84207c5fd1661103637a840d8dc60b12205cb3b15ed102657b8b3a826b04d40e344078d7a2c7a1fac4ef16790fce0e783f1831a0fc60ca82c284470354111c22303a10fbe59083ef928a0fbe49f83ef81e20fb60388b3087d72c7c1f5c61f0ca10fa62ab8b3c87cf1d041f3c19107cf0b141f3c2ff05850f961b983e586da0af21f1cb1f07c7014432543e18aaa2cf21efc10b07bf043c1edc82b16510bf617e8b2e87b34064814400180023bda1ebc0011de90f4e0008ef2879f000477843c980023bba1e3c0011dd90b5616a8da287870b546d043c185aa367a1dfc2d51b390ee616a8d9a876b0b546cc401f803e34c219fc33f1a390ece19f8d1a875f0cfc68c43ad867e345a1d4c33f1a290b4e1698cf687470b4c67a43a185a633ca1c8c2d319e10e2e1698cee806300c467243898062338a194c32919910e1e1948cc6864b0c946504385864a327a1c1cc8119090e066408c8286470c8c63a437f864631ca168c2d118c90df61688c6286430c8462a407380e6310a1bdc07318810c9e1938c3086df0c9c617431f863e30121b4c31f18050c7618e8bf286cf0c745f84365a0362f721b1cb3715250d8659b879a86bf2cb42c0435d966a13f21adcb35091d0b0659582c080332cac00c43598d7e2c7a1aac831165100be0178b1c86a71e241a9c35106a7126c59241f1964e07c627681f1831a07c60f8824486a31e241a8c795069f085c592434d96460d2e37487a286932c8c1a4c257069309441a4cb2506932c9c1a4c7890f510d1e59e834796760d1e2968347879615521a2c3f9068b027c1fe4341965e0d061538341865e0bca195c1e1038d0006774800180023baa16acd9505ab0b546cb4031865200c6666803180620caa194c32506530ca41a04031865200c60188ca4864b3204192c325190d0ca619283298652322a1a0cca3068332ac6594325864a0d061918c76864b0c941a0c2d118cd0c961908325864a315a190c07306430c846224073987a01ce61f806f80e601be590806f8bf201be0378b1c803f0cfc00fc01f1a3d0cfe688833f85c6344a00fc031003f0ca400fccab003f007c19fccb5067f329419fcc811911007e169801f803e0cfe190833f864a0cfe168833f86520cfe191833f9a1a0cfe655833f9a1e0cfe67b833f86860cfe671833f99960cfe19f8341988a0d0662b834186820d16633834598ee322a1a1ccfd068733ec1a1ccd106872dd4669434186420d06192834185a20d06191834199960d06666834199660d066518341867e0d06622834198ae0d06633834198ee0d066408c86867f32ec19fccb9067f33f419fccfb067f)) (q (ReplayFast.packedGroup 6 0x7760ee82458d5e2c7a0f3c4c3164507762d581dd83ca077659481dd853207761a48b3c8227044c0eec6b7165105667f0815988223f8a09dcb3b027725342d4410f8f12165a066c5210811014e1228b26803b043c00ec1dd003b16c400ecb33003b0a4c00ec27f003b0ccc00eca57003b274400ecb2f003b2e5c00ec01d00a70acc029cafb00a70e7c029c3ff00a70cbc029cb3100a7251c029c93300a71024029c2b500a716ac029c13b00a70794029c5ad00a72f1c029c9d500a7079c029cb2300a71ea4029c26b00a72cf4029c053019b04bc3d140538776014e5978053865e014e5988053866a014e1968053972e014e2d680538666014e13f8053856a014e0048053849e014e0e7805383a2014e23380538a2e014e037805380d2014e03180539142014e58e805380a6033642580cd819a05661618159826e05660be815980a2056658f81598956056615f815991ee056655c81598c9e056610f815889571e4c255c78d095717e4592426b964609ae598826b954a09ae13584ab83a212ae03784ab80d212ae45084ab963a12ae3d184ab8b2612ae17b84ab857e12ae0dd82d685ef08ac16bc64f163d09ae591826b825e1e8a0eec27f03bb2ccc0eec33303bb0a4c0eec5ab03bb043c0eec13b03bb07940eec5ad03bb00740eec1dd04d71474135c1cf04d704bc135c7a31645077613f81dd8566102a0acc5c3164904ee13f813b856604ee398813b8ef604ee3bb813b964e04ee594813b8bb204ee14c813b8ad6102a00ec01d164504de09d8137826e2cfa066cb2f019b03340acc2f702b3057c0be40cd85c203360ac80cd808a033659f80cd88ea03360ee80cd8a8e10da029c17700a705fc029c04500a72cf4029c3bb00a72cfc029c14100a704dc161401d8526007613f801d96660076199801d8b5600760f3801d94ae00765e3801d8e9200760f2801d8b5a00764ea801d93a20076597801d972e0076197801d865a007619a801d803a014e0e88414803b0ad400ec27f003b149c00ec7a9003b2cc400ec06f003b228400ecb2f003b16b400ecb3b003b0e7400ec10f003b16c400ecb3d003b157400ec4ab003b14ac00ec3ff003b1f9c00ec789003b1e5400ec7e3003b006420a401b85ae2cfa00ccb2500330eec00ccb3b0033157400cc39d0033002400cc2550033073c00cc1d10033119c00cc0690033018c00cc58700332c7400cc17d0033011400ccb3f003309ac00cc1dd003311d400cc53b0033151400cc2c3003314b400cc20f0033048c00cc05300331e8c00cc59f0033163c00cc09b0033006400dc0f30037006c00ec0c5003b0074066452b964e14ae597852b967614ae1ce852b8aba14ae276852b87fe14ae29585ff8a5a17fe1d885ff877617fe2fc85ff964a17fe3c785ff848a17fe11f85ff84ce17fe05a85ff8b3617fe59f85ff813617fe04785ff808a17fe27e85ff85ee17fe0df85ff804605f22fccb270bf3098c2fcc1ed0489149e34485278d0e169a0a7c58702fd04f609e814f829e0b0a199c3330a4d17c623382c28bdf174c2f7c3791565174e2b385d28bcf2ccc2f3c9d30ba9179664a85e58c62325a2f0c1d10bc32d8c0e745df9a66177e3838d348b4316840e7455780e2155a2eecb330bbb27542ea45db96aa03c21cbc38f072f0e5c15e45d984a22cf217ec2f505fb2d4417e45d7864e01ca2eaca551665174e1bb83f8884f211c21345d1827e173e59f85cf808a05f22e6ce6f0b9b212c73842cf9d020b3e74182cf859e173616d8b3e8aaf2cc42abc06f0aaf01a42abc8a10aaf20ec58e44f38aae2cca120cb2104832c9c120c59b048303cc120c24109e7091c279c4f30b9b010c15e45c787fa171e1fc85c786e2167a2e2c5c50b5516be2d785a68b8b0cdc2e2cb330b8b155c59745c38c3e170e31782be8b6309fc2d8c2b30b6326142d8c5b10b5116e603785b980e2169a2d9c36b0b670dc42cd45b18b6216ce0f285b384fe16ce4c385b3852616aa2d8c2b50b6309fc2d8c9850b63261c2d8c5b10b67169c2d9c46b0b6716b42d9c2930b6716cc2dccb210b7301c42dcc1cb0b731d242d545b38d622c7a2d8c9870b6326142d8c27f0b630ad42d8c74f0b6316b42d8c5b10b6707942d9c06f0b67072c2d9c1d10b6711ac2d9c12b0b6716bc58e45b1930e16c613f85b1852616aa2d7cb310b5f2efc45145ad8e8216b60cb8b268b57294459945a995e62cea2d3c89f166115f63268b1e8aeb15f42ba45a58d5e2c822d1caf5167516865ab81ca8b3f0eac2cfc3b10579167637587a2821b20c4086c835021b043415044ab8aba12aa1acc3590b3b0e74079459b8162166e05c82bc8b3324142ccc4111571165e59285978ff61f3a2c5cb270b1709042c5c0590489161e0a3858782720b0a2c2c52b1675160e11085838aee2c7a2c0cb290b030d64417457f90f615fe4428b408afb09942bec803164d15e6325857987c615e62e58b2e8aef2ca42bbc6af105d09be357826f873a13f212ec25d04df09bc2bbcb290aeb202c592457380e203b20a2c8f5028b23f415f413f827e05160a28b3e8ae3090c5934217964a085e0f682168adf2804162431186222cc22abca550aaf2f44528434b86962c8a2a9c0610aa706342a9c351164d0fbe4a183ee8aa31a5c590454f963e153e2e4854f9216192a2a6c6af0a9b2c842a6c0690a9b) (ReplayFast.packedGroup 6 0xf1e35a83c79dfa3c4a1e1ced3078d0c06725830087831a1432f43bf8d0e19fa1dcc68b0d050ed636186b887531b14304438b8d6e0e2e70986c0870737ac36342d585aa198a1c0c3c30d2d0dfe1e0869a86fb0efc366437b87721b3a1b7c60b06df35fc1da436999fe0ea2191ccd507150b46168838286430c841c042d185a20c8a190c36906fd0b4619082d086d30df41b4cc5306d30dec1b4cc1706dd0d961b4836586ca2fba27dc4fb0bb10de61bc872d8c6e2cba395d0130e57405c1ec463180e218c2390c7a916450436086829c8a8f01042a34367974e0d9a17bc20b05ed153635f854c84df1afc137435986b22c822bcc579163d09e613c8b328ca7283c329447d88fa2cca2a5c0070a95109e17684268e3f1ea4591459d8b3a2c8a2c0c10b0b01137e26f8b288867001c219445788ae2ca221ac4351651136626c8b28848f091c593412385c6048a107c20f16491c764178b288e37295c5994719905a2ca238bc7ef164d1c563f88b2685eb0bd459746938d262c82016c02d16391c4e3e48b248e1f1fd4593470d8f4e2c8a385c7d116491c1e3e78b248e0b1f2c59247038f562c8a380c7a916451bfe5778b3a8bc70b2c2f14005800a24aa37ec00913f5186600186188df721c4597423f847e2c9a2acc55916791bde4508b308de3228c59846ef90ee2cba372caf116750d8e2088362853f0a7c594429d853a2ca214ac29516510a6e14d8b288a5f14bc59d468d8d1a2c82078c0f11641192e3258b1e8dbf1e8c59140f381e62c8218ac31516610d5e176835686330c6459840ef81de2c82328c651163d009e0138b1c8dbb21d459746db90de2cba1f3c86d165d06760ce83e6822f072c08bc1c7022f065408bc18d022f045c16146d98b822c7a36bc89b16611b5617688de8da7095c59e46178d1a185e2a88617840e185e1198616886f0bfc21b46d18f1214da169c2d31831182e3058da88d9f182c6d546cd8c1636b2365ce011c091b267008e068d8f380470146c59c5238b2361ce291c5d1b067148e2a8c13182471e46b98c1238fa35bc6091c75181e3038f248d6b181c79046b38c0e3c8a302c6051eb91ac63028f588d5b18147ad46038c063e32355c6031f1d18063008fa08d4f18047d145ff8bfe3eaa352c5ff1f591a8e7ec8fda8d433f647ee415982b23f9234fc1591fcd16c62d88ffa8d3b16c47fe469b8c1636ba34bc60b1b611a567008e088d233804705468f9c023832345ce291c611a1e7148e328d0b38a471a46838c12390233fc6091c8519f63038f268cf7181c79446778c0a3d7a33ac6051ec119c63018f908cd318047d246678bfe3eba331c60b1b65197e3048e448cbb16c47ff4031806234ba32dcfd91fbd195e0ac8fe8803f007c6a441478876051e0a3817e88ef241455c447188e211de23b82c28cab284432aca0d0cab0fb40e446539422194e506865387da071a327c0710c9f11ac0e342438b36090a326cb330c9b283c326c7771499191e37586478dd2191e58e864780d204d231dc6f90c771b9c162463993aa2cca31bc90f163d11f64e9847c8c6b2934599463180de18c631386318aa218c649b86168c2b253430a462780de189e038868c8c4716745914617837a0afa30aca0d15f5184e5068b308c231bac308c6e90c231bbc308cb1d0c2301a40e4460f967a183e2768b268c1b23cc2244555964615563c687a888df06c4237c1bb08dd0e2633183898cd60afa1b3c37306cf2cf41b3c3e506cf167c1b3c4eb0aa90d0e3d68b22867f2c7419fc027067f2d2c01643278d6a0c9e35c8294863f2c7c18fc64b063f195418fc8f7063f23fc18fc1b1057d0c7605e82bc80e732ac658401f803e00c619f8031806201ce1928073870601ce191807385a201ce190807380e60c76193831d85a60c7660c831d982a0c7618e831f963a0c7e0258c12863b00c418ec325063b0e0c18ec323063b0b4418ec321063b01cc18ec327063b0b4c18ecc19063b305418ecb1f063b1704609403180620c76194831d995632c2018c031063b342c18ec3a3063b342418ec34319bd0b4e18f82d3863a0b4e1b282d397b60b4e5ec82d386ce0b4e5f582d3969a2fb2018c2d3006300c41c4c387071332ec1c4ccb907130e24306ccd10c1b2dc4669460b9b4a182e0f28da68c132cf4304ce390c13097471b46079e3a181e1768f1e8c0b1814303cb210c0f3d5c303c39f1ea918167ab8605874a3d52301cf890c07001c7c546019f3e1806599860193aa3e722ffcfa70bff00247d445b18b6217fe59d85ff9ff217fe1fa8ff68b633fdc2d8cff90b6316c42eccacd164d16c67fc85b189f63fda076cb2101db03c4076c0ed0b632db42a345979666165e4e88a568a8f0fe42a3c3fd0a8f0d142a3c08b0a8f039415e454584360a820a5c41107c105060a5814182822cfa295ce6f0a5720f473845278b0e05e2261cb250987034c261c0bf041d0ad63e68b2485672c9c159c67305671e4c237429985322ca20eecb2703bb1fec0ee427f800a0afa135c229057d093e3c7824f83da2c92122c7ad164504ee8079010822702cc089c0bd07c90076149801d84fe0076599801d8666007652b801d8566007600e81139642044e4e88113965e044e19781139662044e09d8113822609162b58245965209163578b1e83bb1e2423741138226077614981dd84fe))) (q (q (ReplayFast.packedGroup 6 0x1cb6097872d8d5e1cb635f872d8e361cb6177872d89ae1cb6597872d967a1cb6276872d8a6a1cb6397872d8e5a1cc61618731887a1cc60be873185c210da397c06f0e5f1bdc397c28d0e5f0b14397c27315751cb6593872d81e21cb60e8872d85661cb60c8872d8e2a1cb633c872d95661b3e47b82be85e32ccc178c78305e304bc178c21f05e305fc178c63905e31114178c2ef165d021e59980878d7e021e35e8087868a021e04382f181020bc617886cf93a21b3e59786cf972e1b3e1ff86cf8b3e2cf2178cb3305e31af4178c6bf05e30d14178c58705e3021c178c08105e30bbc178cb2f05e32e5c178c3ff05e3167c59e42ef8f060bbe19982ef825e0bbe48582ef8d9a0bbe17782f185e205f2366c12f0d9b0f9c366c5cb0d9b1244366c21f09fd1b2e2cf869587ca0ffa2f9c5f316811a3e34a8efe8d173a8476046579d423aea1d4ce751d0d0e2e73a8e8c860f0e2c183432187520c82320c38b064112fe6e98656870712fc1c146099ba60e0a1bdc37b1b750dbe1b78dba8c0f0dec6e04391872235a2302cd4f1ad1175e1c88d6e8b13353c6b743c99a4e34e21b4cd271a7d0b4e169836886470c8c1b443c387860f2634783c98792130634584c18c820c06304830186020c0e18183a98752130630384bf8c0a12f62eb837b86f60eb62c4839189820e4625f8391897a0e4616983ac86b31abc1ac42d3864a0e42168c2d305a11a8e16986ca80e70b4c039469185a61b321e1c2d307851a3e16986a287930b4c1e4468b85a61a42320c2d30d1d1826169868a86030b4c180430385a60c0a1d4c2d30751181e16986088c0b0b4c30345d785a618121bdc2d306f5162616985d689830b4c26044bf85a612fa25ec2d309790eb616983ac87230b4c1c844b385a612ca192c2d3064914164108a9c8a0725ec32044b1947216221e2cadb0f3902661e28098858f12c416340a9896202a2194c5050a05032628280c880e701cc19446cd80e6330a1c2c38506511b2e1c286ca896712cc65f42d185a232fa365c2d119890c9616883248d4f1a9c805465d8cba4022364c6a720110c367e2830c8d633f0c18644af895e3ee2352c6a51f71127e24f86b0878f0f1c35846c7893e3dc2362c3c71ee1000676680008d433b3435046c39d961a82360ce991d611ae674b8eb08d0f3a64759400b801639fa338c6871cfd0f0633883c08cfb19c433e46698cd219f235bcdcd1bc51ad66e58de28c07372c6f242d59af60b5225dcd7b0c05007e00f8d608747007c6af4387870e0e8a194c329097512ce2598cae85a30b44657436597d60d92359cbed06c90c6e5f5831a894f2fb418d44a5894e3eda251c4a51f69111e22384a28d63111c7b946ab888e3db217cc2f90d551ab617c8f6889470be47b743c389460f0a355c4a31ed50b461688c9a80e70b4403944b385a212ca32ecff50cb91a9e7f9865c8d3b3fc434e45b19fde16c2186cfcd06190c3e7e5830e82b33f240ac44af9f0212ba352cf7f095d0f0e1e18f66893f3c4424f43c79e1e127a1e1c3c3078d1a8e1e18f0080033b9c00046a19dca00021ebcee307ad1a7e77083d687a73b7c1e9469b9dba0f4a1e7cedb079d1a5e76c83ce87931a5c1e446959daa0f221e1c69507851a5e34a8ed68d231a4475e46958d223ae2347c68f1d451a463478e9e8d171a2c744468f8d163a12180c3011ced1a2e1808e728017397c00546879cba002a185ce5b06151a1672c830a8613395c18446839caa0c22183ce53060d19fe7288306860719fc18143219c9a0c0a180c321060119fe1908e4e8783389c1e0467d9c4a0f021dfce23077d19ee71083be8773387c1dc46779c3a0ee21dace1b076919d670c83b4875319d41d4438b9c2a0ea2190c321071519d61908e168ce337fc34746699bfa1a3a333cdfb0d21198e6fc86908cbf37dc34a465b9bea1a5232bcdf30d91182e6f886c88c13182436543839bda1b2a190c321070518266f7832186423742303cdd506430c846dc4605864236f216acd9105a9180e6c982d48703363c1c046019b1a0e021bfcd8b06fd17fe6c4837e86fb361c1be45d99b0a0df21bdc5d906f50dbe6c0837a86430c841b745d99b060c861908d668baf35ac190c3211a9913066a88321864234da25fcd3b06430c8469244bd864234a21d9cd0707650ebe68283ae875b12f41d643699a020eb2190c32106d112f61908d02874733841d144bb99be0e8a1d0ccdd074112d666d83a0872312d41c8432399ae0e42190c321064512d666c8321864232f2192c321198101ce1928072870b0e140394321995a0c861908c9889670c8464e42d385a6175a1ecd01707b10d965ec836486372f6c1b2430d861a195a187c31b0d3d05661878158861b0c3432d431b86361a82187c30f0d4512be2578666894f129c35244a5894a17fa257c4af0cd1129e25386a6894b129430044af896a12ca253c4a70979129625284ae896b3e1c33844a79f0a1aaa252cf830c05127e24f8674888f111c33b42f985f21812251c4a50d590f1e1e386b0893f12d424f44478976128a17cc2f9088d129625f84a4878f0f1c25344b5896a3d1225dc4bb1e850be617c8f40897f12fc79f43c7878e3cf225ac60b096912ee30484ba85f3181c17c44bf8bb212fa1e3c3c70981182e78d867a8c133c6433e46079e2e181a2eccf150d65) (ReplayFast.packedGroup 6 0x13c05bc049016f2c7405bc6e7016f1be405bc6f3016f02dc0d5c06f035510de5998437937a10de2ea843784e62ad205bcb21016f193c05bcb31016f2ccc05bc39d016f03c405bc0ed016f074405bc333016f171405bcb97016f0b8405bc635016f098405bc4d7016f0ffc05bcb3d016f14d405bc0b7030b10dc0c2c1850585134e2ae8b3c859715fc37e408b80a2022e097808b8d7a022e357808b9642022e1ce808b8d76022e35f808b8d52022e0f0808b83c6022e0ef808b86aa022e39c808b8e86022e592808b8e8e022e2c3808b81160b2e10f82cb8ace0b2e25682cb965e0b2e22282cb82f60b2e165850a895b2ccc256cb21095b2744256c63508ab0ccc22ac8b708ab0fb407642cb8ace0b2e59282cb843e0b2e59982cb86ee0b2e2e982cb87fe0b2e19982cb8b8a0b2e19682cb8c6a0b2e165826587762cf2045c05101170784045cb3301170d54045c74301172c94045c7470117161c045c7390117077c045c1e301171af4045c6af01172c84045c39d01171aec045c6bf01171aa4045c3f501171d14045c26501172cbc045c08b08ab190c22ac4ad08ab11ac22ac1b908ab2cc422ac0f108ab03b422ac33308ab171422acb9708ab18d422ac26108ab0ffc22acb3d016f017405bc32d016f171405bc041016f0fd405bc4ed016f097405bc535016f167c05bcb27016f025405bcb1d016f18ec05bc74b016f007405bca1f016f17a405bcb41016f0b2405bc62d016f2cfc05bc20f016f02dc22ac7950e2d0b2e13082cb825e0b2e22a82cb80920b2e02282cb963a0b2e59f82cb8c760b2e16584d3943e134e59e84d39682134e29a84d38c5a134a256cb25095b04bc256cab9095b2acc256c271095b08ac256c1ab095b01bc256c749095b03c4256c0ed095b00dc256cb97095b0cb4256c3ff095b0d8c256c05d095b2a6c256cb3f095b1c84256c503095b0b24256c0a1095b06ec31e41ab956606ae59081ab8e4206ae0ec81ab88a606ae3a581ab81da06ae03481ab80e206ae20981ab966206ae0d281ab895a06ae37b81ab948206aa045c26501172cbc045cb250117161c045c1e101170d54045c12f0117022c16b4265966613fa045cb3301170994045c1b90117069c045426596660996590826581e2099607682658082099619982658b8a09965cb82658c6a0996130826587fe099613285b5963a16d604a85b58b3e2cf2132c59104cb1d2c31d408b964a022e590808b9572022e559808b8e42022e208808b83b2022e229808b8e92022e3a5808b81da022e1fc808b87fa022e1a2808b80d2022e038808b8116099606e8265963a09965988265857a09962da82658afe09960218265807e099637b8265841e0996520826591620996132873d8dfa1cf65a0873d8e7a2c9a3a5c3330e9717143a5c32f0e970a3437b474980de1d263ac81c88e8f13a459e47458aba2cf20d5c8b103572d040d5c1ab0df91d0e3fd860e8e7f1d640e347398ffa183a39ac7890e1d10960e7842583a6109637984248e5f161c397c21f02fd1cb636b872d8dee1cb6103872d845a0afa36cc17d0db32e0c0c046cd80922c72178c5bf07cd014602882f08bdf1e242f7cb270bdf13b459e4515916e0f9a285c04b05ad0bc659282f18e020bc63c482f1964e0bc62768b3c85df0794177c49105df2d740bf41c1964a070638581c18f12183a043c4ed1679012e02580878db22c72028c051010f157459e4051825e01463aa805183ca014621780518b0e014659980518ee6014635780519642014632780519662014635e8051873a014635d80518d7e01463548051810e014602881c187fe07061fc81c181ba070619981c185e2070617781c18e6207060e381c1963a070638081c180de070637381c18dae070637b81c1845a070625681c18c92070647f81c191ee070620981c183820afa256cb1d095b114c256c57f095b16d428a4051825e01463aa805183ca014621780518d7a01463578051964201461ce8051810e01462c38051966601463b980518c9e014659880518d76014635f80518d5201461bc8051895a01465cb805187fa014606e8051811601461bc80519642014609780518eaa01460f280518c9e01465988051873a01463988051857a014658e805180820146078805180de014628580518c7201464de8051949601460be80518c76014637b805180a217be2bf8515882614560d282d68a172e5c2f744ad966612b659784ad916e12b64e886cc85df058c177c50b05df1454177c6af05df11b4177c08705df161c177cb3305df1dcc177c78305df208c177c46b05df2cc4177c6bd05df2c84177c6bb05df1afc177c6a905df1444177c51705df0bc4177c72f05df0bbc256cb2f095b2e5c256c4ad0e5b0ffc396c7310e5b2c74396c6e70e5b1be4396c72d0e6b23fc559473181261cc604a82bc8e5f2ccc397c12f0e5f0fd4397c6390e5f290c397c9d10e5f26f4397c17d0e5f2cbc397c0490e5f0144397cb970e5f2c74397c4ad0e5f0ffc397c63b0e5f0074397c6fd0e5f21fc397c57f0e5f2cf4397c3f50e5f13b4397c5350e5f14fc397cb270e5f1c3c397c7890e5f1e54397c7930e5f083c397c03f0e5f18b4397c2bd0e5f0b5c397c2ed0d9d1cb61fa872d8a2a1cb60b1872d8b0e1cb6236872d85e21cb6599872d86661cb63c1872d90461cb63bb872d88d6)) (q (ReplayFast.packedGroup 6 0x32612980c985fe03264de80c9941a032616180c9957a032613c80c988ba032609b80c9899a0bba045c033011711b4045c75b0117096c045c12f01171af4045c6af01172c84045c39d01171afc045c0c901170de4045c90b01172cbc045cb330117022c0a7c3ff029f0fe40a7c333029f0cbc0a7cb31029f27fc0a7ca0d029f11740a7c09b029f1c040a7c1d9029f0b140a7c9bd029f2aec0a7c279029f10440a7ca83029f07940a7cb25029f2cf40a7c42f029f161c0a7c53f029f167c091c043024700fc10740c98066032623680c98d7a032635780c9964203261ce80c98d7e032659980c98116032627f80c99572032655980c9965e032613880c980a203260628b3c80a301a4028c07100a1031607880c581da031602080c5865e03165cb80c5966203161ff80c5941a03162cf80c581361172045c55d167901465988051963a01464ff863a80671af4019c6af00672c84019c39d00671afc019c0510067022c019c379006700cc062c567018b0fe401d40a7807e1b4201dc90b00772ac401dcb2f00770cdc31a40338d7a00ce045803386f200ce02880338d5e00ce5908033873a00ce35f8033966600ce019803b8c7200ee31a803b866600ee1fc803b8aba2cf2019c6bf00671af4019c6af00672c84019c39d0067022c019cb3300673f1c019c90b00672cbc019c8f7006723fc019cfeb00671924019cc1500670de4019c64500670144019cf7500671aec019c6a900670fd4019c14f006706b4019c3ff00670fe4019c33300670cbc019c5c5006718d4019c259006726f4019cb3d006713b4019cb2700671c04019c1d900671e4c019c2c500671cb4019c2bf006701bc019c0f1006700cc01dc293007719e438a4033964200ce1ce8033965e00ce1978033866600ce2768033964e00ce38080338f2600ce396803380de00ce078803381ba00ce1d880338e6200ce58e80338de600ce3ca80338a6a00ce1dd8033964a00ce64b8033995600ce0978033904e00ce39c80338e8e00ce72380338b0e00ce12e80338fae00ce1078033835600ce01f8033859200ce0528033814e00ce0648033818a00ce01d8033806e00ce0e880339a9600ce09780339a4200ce018803399f600ce6698033870a00ce1d980339a5a00ce6a380339ab600ce3518033896a00ce1d780339a5600ce6a180339aae00ce6bb8033964a00ce2c380339a6600ce69e80339aa600ce6b98033870200ce5978033865e00ce7678033966200ce19980339df600ce2e28033866a00ce06e803380f600ce6f4803387b200ce74e8033874600ce25d803386f200ce79c80339f6600ce7388033964200ce1ce803387ea00ce24e803389da00ce12e8033877a00ce1dd8033876200ce29d80338a6a00ce59380339c1e00ce09d80339b9e00ce38080338e6200ce7dd80338d6e00ce0ec80338f2600ce3ca80338fae00ce3ea803386a200ce58e80338cd200ce16280338e5a00ce15f80339b6a00ce1078033997600ce6b2803382d200ce37980338b1a00ce0d580338ce200ce146803380de00ce6e38033807e00ce6b680339afa00ce18d8033859200ce75b8033800a00ce07880339bbe00ce15e803386fe00ce2ec80338c0e00ce59f8033926600ce3318033812200ce6e180339bba00ce01b80338066048e80181238cf6048e22c81238cb6048e09182b58d920ad634282b58cee0ad616182b58d620ad673e82b58d060ad616c82b58d820ad673d82b59d060ad636182b59d2a0ad674781d79d5a075e75481d79d8e075e76181d78d3e070634d81c19e16070678381c18d8e070635581c19ef61a920d6c55d1679053e35f814f8d7a053e357814f9642053e1ce814f9666053e1bc814f8c8a053e097814f816e053e1aa814f8ad6053e0f0814f87f2053e199814f8c6a053e4de814f954a053e0e0814f829e06b62f782b4821b115459040b78ff6183a045c051011704bc045c6bd01171abc045cb2101170e74045c6bf01172ccc045c08b016f02dc086c567021b12b4086cb2f021b0ddc086c5d3021b1114086c3ff021b0ccc086c5c5021b18d4086c261021b0704086c72f021b2c94086c743021b0d54086c221021b04340d6c53f167902de05b81ad8c722aca05bc12f016f022c05bc051016f10dc05bc1c1016f02dc0d6c355035b06b40ebcb25029f086c0a741ad80a206b605b81ad825e06b604581ad886e06b60e081ad89a606b60d681d782fa075e28581d78b6a1c020e0c0090383103421741ad966606b621b81ad825e06b635e81ad8d5e06b659081ad873a06b635d81ad8d7e06b635481ad87ea06b62c381ad827a06b60e081ad8c5206b62da81ad967a06b627681ad964e06b60ee81ad8e1e06b60eb81ad8e9a06b60d685038c9e140e59885038a0617a639b84528a0712b4281cb2f0a072ccc281cb210a07140c2f4cb410bd301a42f4c8b10bd32c742f4c5ab0bd3287c31d45b58f762ae2281cb210a0703c4281c0ed0a070104281cb970a070ffc281c1ab0a072c74281c0950a07167c59e41ab865e06ae59881ab8b8a06ae31d81ab8e9606ae50f81ab8bd22d0205bc051016f2ccc05bc6af016f1af405bc6bf016f2c8405bc39d016f134c05bc4ad016f2cbc05bc08b016f04bc05bc6bb016f1aa405bc3f5016f1ce405bc743016f1d1c05bcb25016f161c05bc17d016f012c05bc50b016f) (ReplayFast.packedGroup 6 0x35f40ebcd4b03af04bc0ebcd2103af00c40ebc3a303af33ec0ebccd303af0e140ebc3b303af34b40ebcd4703af356c0ebc2d503af1a8c0ebc4b503af0ebc0ebcd2b03af350c0ebcd5703af35dc0ebc60103af1adc0ebc32503af0c8c0ebc36903af354c0ebcd7303af17fc0ebcdc903af377c0ebc67d03af2cc40ebc5cd03af0ccc0ebcefb03af0de40ebcf3903af3b3c0ebcfb303af17140ebc63503af26f40ebc63b03af1c840ebc01d03af0a340ebc78903af1e4c0ebc79503af35940ebceb703af169c0ebcb2503af37a40ebc2bf03af36d40ebcd6d03af161c0ebc66303af08cc0ebcdc303af17640ebcd3303af0d440ebc67b03af32ec0ebcddb03af36fc0ebc4bd03af086c0ebc00b03af196c0ebcdd703af12fc0ebce4703af19dc0ebc67503af1a140ebc68303af19fc0ebce7d03af39ec0ebce7903af1b040d5ce9503573a440d5c6c303ad00665998019803206ae59784fe80332ccc00cc033003306ac00cc7550031094e2cf83fe835b0ff40d6c5c7035b14d409140198142006623580199662006628b801989da0066593801997720066274801989d60066599801980660066053801984be006609780198d7a00663578019964200661ce80198d7e00661fa80199572006655980198c7200660d5801983ca006652180198ee6006652580198e0200660ec80198f1200663c980198f2a00662298019964a00662c3801982fa0066025801980920066027801985ee006658e8019908e006615f801990fe00662d780198dfa00661198019833a006600e801987fa00661db801883572acc0d5c9bd03572ae40d5c411035713b40d5cb2703572ee40d5c0a703571afc0d5c0c503570d540d5c1e103571c040d5c7890355031627680c5964e03165dc80c589d2031627580c58d7a031635780c5964203161ce80c58d76031635f80c58d52031639c80c5816e031612e80c5964a03162c380c5824603162e380c5972e03162e280c587fe03161d880c58e62031639080c5963a03163ca80c58fae03163ea80c58b2a03162c980c58b1e031631d80c5841e031616b80c5851a031650f80c4814313b4050cb2701432ee4050c4e90143029c050c6bd01431abc050cb2101430e74050c6bf01430fd4050c0a1035b0de40d6c90b035b23fc0d6c8f7035b0ffc0d6c3f9035b2cbc0d6c535035b14fc0d6c32f035b1c840d6cb31035b1e240d6c793035b2c940d6c2bf035b161c0d6c123035b167c0d6c09b035b11740a7c93315f5028635e80a18d5e028659080a1873a02865dc80a189d6028659980a18d7e028627f80a1965e0286050814f8de6053e58e814f8126053e04a814f8e62053e2cf814f86d60ffa050cb3301431af4050c6af01432c84050cab3014326f4050c63901432ae4050c411014313fc050c4ed01432c9c050c0330143029c050c25f014304bc050c6bf01430fd4050c0a1029f10940a7c1c7029f193c0a7c19d029f01bc0a7c069029f2cc40a7cb1d029f164c0a7c58f029f18ec0a7c847029f0b5c0a7c22b029f053c0d6c823035b290c0d6c46f035b1bf40d6c87f057d053e599814f9572053e208814f89fe053e597814f9772053e276814f814e053e35f814f87ea053e0a781ad8e1e06b61aa81ad8b6a06ae5928169843610c20a7c4ed029f2c9c0a7cbb9029f13a40a7c6bd029f1abc0a7cb21029f0e740a7c6bb029f1afc0a7c6a9029f1ce40a7c0b7029f09740a7cb25029f161c0a7c123029f171c0a7c721029f17140a7c795029f1f5c0a7c28d029f287c0a7c20f018b178c062c62d1681028659780a189da028659380a19772028627480a1825e028659080a1873a02860f080a183c602860f280a183be02861aa80a1816e028612e80a1964a02862c380a18042028603480a180c6028658e80a18b26028609180a18b8e028619680a1972e02861ff80a18776028659f80a18e42028616b80a18f2a0286050820e80432cbc010c0f1004303b4010c1c900430104010c03700430cb4010cb9700430ffc010c3bb0043167c010cb3f00431c84010c09100430114010c79500431164010c021041d029e59e80a788da029e35e80a78d5e029e59080a7873a029e35f80a789d2029e27680a79772029e59380a79666029e05380c586f2031648580c587fe03161fc80c5965e031629a80c58a7e031619780c58e42031659880c58f1203163ca80c5941a031659280c588ba03162c380c58136031610780c5807e167a053cb21014f13fc053cab3014f2cbc053c9bd014f0144062408d843e2c92045cb27011704bc045c22101170784045c43101171094045cb250117067439a4033966600ce35e8033811600ce2b3803380660236236808d8d5e0236590808d873a023635f808d829e02361bc808d921602361ff808d87f20236597808d865e0236598808d941a023604680a788ba029e26680a78972029e38080a7967a029e27680a78a7e029e2cf80a7814e2c9a0a7cb33029f00cc0a7c08b029f2cf40a7c6bd029f159c0a7c6af029f2c840a7c39d029f1afc0a7c4eb029f13a40a7c0c9029f2cbc0a7c9d1029f04340a7c3e7029f16fc0a7cb1d029f024c0a7c0950d95032659080c9873a032623680c98ace032612d80c9825e03261bb80c98ba6032606280c987fe032619680c98666032619780c9866a032603180c980a203261dd80c99662)))) (q (q (q (ReplayFast.packedGroup 6 0x12b60ee84ad964a12b62c384ad957212b620884ad828212b629f8b3c886f2cbc21bc83b086f274421bc5bf0a290506059814183ba0ad209bc137028305041614185967a06165908185873a0616079818589fa061637381858df206162818185866606160978185885e0616038818596620616037818589da06160c284378a2e10de288843788da10de25684378c6a10de5978437937a10de5cb8437858a10de1ff8437803a10de3a584378a6a10de1d884378a7e10de0628437908e10de4258437964a10de2698480830b13b40c2cb27030b2c840c2c39d030b03cc0c2c4fd030b1b9c0c2c6f9030b140c0c2c333030b04bc0c2c42f030b073c0c2c46f030b06740c2c639030b27440c2c9bd030b03140c2cb2f030b01440c2c2c5030b2c940c2cb97030b17140c2c587030b05a40c2c3ff030b288c0c2ca21030b05f40c2c355030b14d40c2c2e1030b061421b4503825e140e59e85039642140e1ce850387fa140e1fa850389da140e29a85038a7e140e281850b88da142e256850b965e142e2e3850b8166142e02c850b808e142e0ee850b842a142e107850b96fa2c92281c4ed0a072c9c281c3fd0a0714fc281c5350a070fe4281c42f0a07073c281c5310a070674281cb2f0a070314281c5c70a072c94269c587056912f62a684bd963a12f637c84bd8dce12f604584bd8d7e12f635784bd8d7a12f659084bd873a12f635d84bd8d5212f60f084bd83ca12f60ef84bd86aa12f639c84bd8e8e12f605b84bd964a12f62c384bd88aa12f61bc84bd921612f61ff84bd87f212f659784bd866612f623784bd937a12f616284bd967a12f629a843688df09e455d4455816e115639c84559572115627f845588a611562088455965e115659e8437964210de1ce843789fa10de0388437966210de4ff843780ce10de0798437804a10de037843789da10de12e8437964e10de15a84378b8e10de2e284378e9610de00e8437865a10de5cb8437943e10de14684378b1e10de1ff843780ba10de59f8437859210de390838596820e163eb85e2856b016415ac047041d094e0228b3e8193012c0be40c5964e03161fa80c5816e1cd2045c55d167900ee590803b873a00ee1b5803b967a00ce5dc825280332cf400cc6af00331af400cc6bf003300cc00cc0190077159c01dc12f00772c8401dc39d007713ac01dc4e9007713b401dcb270077031401dc37900770ffc01dc3b100771cc401dcb1d00771bcc01dc03b01170794045c64f01172cc4045c83b01172cbc045c44501171cbc045cb2501171e24390403b8d5e00ee590803b8d7a00ee1ce803b8ace00ee35f803b86f200ee1fc803b811600ee236803a811713b4045c5670117097c045cb2101170fd4045c0c90115031627580c58d5e031635e80c58d7e031601980c5803203162b380c5825e031659080c5873a031606282b58eaa0ad60f282b58c9e0ad659882b5870a0ad659782b5856a10de41d84378d9610de04a8b1c870b13b41c2cb27070b13a41c2c12f070b11141c2c72f070b2c941c2c7890e01031627580c58d5e031635e80c58d7e031601980c5803203162b380c5825e031659080c5873a03160628385965e0e1615a83858d960e1604a8385963a0e16379838590760e1659883858c9e0e160f0838581920d5215acb21056b024c15ac041056b2c7415ac0f1056b20ec1f6408b81160d52064c4ed01932c9c064c4e9019302dc064c25d01932c94064c21f0193161c064c3530e01031627480c58d5e031635e80c58d7e031601980c58032031659980c58ace031659080c5873a03161bb80c58ba6031606480c587fe031619980c58a6a031629f80c58c6a03164de80c5818a0ad61aa81d78442075e0f082a08033006459e40a7825e029e17180a78dce029e16180a7963a029e21e80a7809205f2050c61d057d0066599801987b200660198019814e00667d980199fd600666a58019825e00666908019806200661d180198d7a00663578019964200661ce80198d7e006667d80199eea00666698019893a0066275801989d2006627680199772006659380199c1e006605080198a2e00662358019a00600667e380199662006676780199956006600c81d78c8a075e1bc81d78c92075e48581d791fe075e47b81d7992e075e79c81d787fe075e1fc81d7982a075e74e81d7870a075e35181d78a76075e29a81d78a7e075e1d881d78666075e1d981d7896a075e09d81d79f76075e39881d79b9e075e77d81d79a5a075e1d781d78d92075e58e81d79a8e075e69581d78d62075e37981d78b9a075e2ca81d78b1e075e6ad81d79a86075e6be81d78636075e16a81d79aae075e19281d79aee075e19181d78c02075e1b481d78d6e075e6a981d79ae6075e2ff81d79b92075e6ef81d78cfa075e0eb82b590520ad672382b58ce20ad638082b58f120ad63c982b58f2a0ad659282b59bd20ad615f82b59b6a0ad62c382b58cc60ad66e182b59a660ad633d82b59bb60ad61e482b58d0a0ad632d82b58b120ad673e82b58cee0ad62ec82b58d820ad634182b59b7e0ad673d82b59bae0ad674a82b58c160ad675682b58cea0ad635082b58cfe0ad673c82b59d220ad675482b59d920ad634f82b59e160ad636382b58d4a0ad67bd82b58d560ad678382b58d360ad676182939d6e0a4e4418eb483af373c0ebc6f303af) (ReplayFast.packedGroup 6 0xce034803380ce00ce58e80338dce00ce21b8033834a00ce59e80338d7a00ce35f80338d5e00ce5908033873a00ce0c28033888600ce23380338a6a00ce1db8033877600ce29f8033818a00ce5cb8033835a00ce5928033827e00ce0be803385ce00ce0198420835b2c9c0d6c7890e01048e155835680671234019c03302470ad4091c12306b1031659080c5873a03160c280c58a7e03161dd80c5876e031629a80c587f203162e380c586f2031622980c58b5a031606281ad964a06b609f81ad835a077615a80f2834b13b459e418587fe06165cb83fc8283157459e40c991fe0afa028c8ff0d9d0076599801d80320076003801d8d5e0076590801d8f06007600e80518de601463718051963a0146010805180d200ee045803b81f600ee35e803b8d5e00ee590803b873a00ee35f803b84de00ee076803b808200ee04a803b8e6200ee199803b80760146597805193a20146485805184f22ad2010c55d16790076064801d964e0076599801d8f06007600c801d800e0076097801d8d5e0076590801d88ce00760f0801d83c600760ef801d86aa007605b801d967a007612e801d803a008658e802180d20086010805183b21c8200ec6bd003b1abc00ecb21003b0e7400ec019003b119c00ecb33003b1e0c00ec0c9003b2c9c00ec1e1003b2cf400ecbb9003b0d5400ec25d003b02dc00ec739003b077c00ec1e3003b001c00ec12f003b1aec00ec6bf003b1aa400ec6e7003b008400ec06f003b018c00ec071003b2cc400ec437003b050400ec333003b0cb400ecb97003b11bc00ec3ff003b26f400ec3bb003b014400ec2c5003b2cfc00ec5ab003b00740c2c74b030b0b240c2ca1f030b0a340c2c58f030b0e1438f414184ba05065dc8141816e05065928141964205061ce814187f205061fe81418b8e05061bc81418a6a05061db81418776050609f814182461152010c6bd00431abc010cb2100430e74010cbb900432c94010c6bf004309bc010c0f1004303b4010c1c900430ccc010c037004311bc010c63900432744010cb2f00430cb4010cb9700430ffc010c53500430174010c13f004103262768b3c815722dc598408b8d5e022e590808b873a022e35f808b8bb60d6200cc0190117022c055c6f30157153458e408b9666022e35e808b811602ae2b380ab8d5e02ae59080ab873a02ae35f80ab803202ae07980ab89fa02ae01280ab81f602ae09780ab87ea02ae2a680ab80e202ae03380ab963a02ae59880ab819202ae19980ab830a02ae21780ab834a02ae0558141964a050610f81418b0e050639781418302050631c8141888a05060258141965e050641d814187ce05061bc814187fe050603d81418452050619c814188ca050619d8141865205061ae81418066050629f81418a6a0502055c33301570e74055c0fb0157159c055c0ab03bb0fd40eec1dd0567044c159c0b305670ffc159c07b056704dc159c6d9056708a4159c46505671b2c59e4229966208a658e8229909608a61738229858208a619c8229858e0cf20d2c4ed1679061635781859642061603881859662061607d818583c206160f28185830a069659381a5834a08a611482b3967a0ace59282b3843e0ace24d82b386aa0ace35e82b38ace0ace35782b396420ace1ce82b38d7e0ace24982b384ba0ace02382b386ce0ace36582b3890a0ace27382b3888a10da114c0b706a906963a381a58b0e069659281a5816e0d520c2c4ed1679032658e80c98df2032637380c98d5e032659080c980e2032659880c98d7a03262b380c980de03261ce80c98d7e032635480c98ba603261fc80c9868a032659780c986f203261b980c987ca032608980c9916e032641d80c98b7e032616b80c98b36032600180c9808e032602b80c983ba032636e80c987ce032620980c9845203260d280c98c7a03264df80c98c7e032602880c9858a032625880c98aae0326442835e81570174055c0ab0d29022e00c808b8116032637980c98a9a2c72045cb3301170064045c08b01931af4064c6af01931afc064c12f01931aec064c6a901931534064cb1d01931b9c064c6f9019312f4064c185019312b4064cb3d01931af4064c6af01932c84064c39d01931afc064c54d01932c74064c4fd019301c4064cb31019310dc064cb9701930ffc064c823019310bc064c0f301930fd4064c4ed0193134c064c3b1019314d4064c53f01930504064c03301930bb4064c0c90567145c159c51105671204159c2e705670b940be40c987ea032635780c99642032627680c98d7a03261ce80c98d7e03265cb80c987fe032629a80c98a7e03260a080c99046032615980c9964e03260e780c9833a032606280c98e2a032638780c98cf203263ca80c8886f2cbc21bc90b086d032635e80c98d5e032659080c9873a032635f80c9972e03261ff80c98066032629a80c98a7e032617680c9841e032615f80c991ee032631980c99566032616b80c98c720322269cb2709a7161c269c13d09a72c94269c78909a70314269c70709a70074269ca83058912b635784ad8d7a12b635f84ad803212b604584ad966612b62a684ad963a12b609784ad964212b61ce84ad81e612b627e84ad897a12b621784ad80e212b659884ad81f612b61fa84ad87f212b61fe84ad868a12b61bc84ad886e12b62d984ad86e212b615e84ad8166)) (q (ReplayFast.packedGroup 6 0x16341c1c35d07050c861ae83218b1a0c821bdc35d06f716341bd470f8b1a34aa384c58d1a5900c60188d468c270e6c309c613073f0e7c384c39d0dfd06c60d8870984660afa37bca0f0def11b40e346d184ba2cf21c4cb2107130e2434946c791ee1b1e5428ab88d6f1df441a441d82e2107234acb230d2b1e24380467380de19ce2fe81c685630ac4339c83d165d0b6658f82d982560b6616c8b1c8cdb3adc336c8871d69195e0928657825a0b0a2d4c8370da90e8e34b83a3879e0e1e2bd8656866324dc198cacb0b51007e018801f8746007e6a5801f803e0cc6699833196fe34d2039c35d00e701cc198ccd306633344198c331070d15ee767857b8af63b42332cf390ccb0de479d4661966619867d9866188da3ec2018c0310b1b34842c6c12f1a45007e6a2801e870f1a441c342a9855216362c68b2e8cb308c415f464982fe19265ae8180833b065c0cec19d164d190e4828643922217ba31fcc950c7f027464b463d9cde18f61588e708487090c593402589fa009601280f28c4b1fec41a461d808e085230dcb1d0c370a9c01346079676181e1ce845c88db11b4303ca11167517be19785ef87360fe22f4ccbb0bd319cc65c45e38b860b5a0a9c153069d176e12e8b3c8bab12841a7454d8f261c02238c4410a9911be23883e883d32c9c0f4c1e908dd04a64a6812982522cc22e9c19500a516d674185b5972a3a022d6ce6f0b5b0aec73845a79976169e3368cb88b2b36fc6eb419d9aca06760ce8d628b1f07242c7c44b0b1f06341614129865e04a6285812992860fe208bc1170253118c094c2c302530634094c12903a115ee75b857b97363ad218dc31b0af715ec1b2458d9cde16364218e708ae70bd42b9cb9308b1153621d82c28a9701ec59f453f8a1614fe49f853f928614fe2b98b308a772b2424045278dda149e37082c48a2b0ac40134505916e1412285c3a50a17253c285cb210a0b0e6c59841c18716070675581c19d92070634f81c18752070675381c19d8a0702281c9bd0a072a0c55d416782ce0c62269c2a5062112c638884b0860b3adc182c3051d690d8e40f83638a0a0d8a05fc0bf0429130e0dd84c3841a0afa25ecd35097b04f469944b18e120b12256c83b0dad124e7de849388e23eea240cb3d09030944593447f8cde11fe33282be88df063402944558cb21152232c6b10d910aa673782a9855239c20cbcd65032f065c6b144558cc22d02221cac90887280c2044425964610963c584258dc21c0a10bc351042f085c593441b9642106e2cd80f2883304b420cc1250833161c20cc0c502f10fb61528420870b1d041c2c73b05890bf617e8b2e86cf01bc1b3c0e306cf2c841b3c3a50d190ce64e9833882632d3c098c1310a4d0a3e14783da86bf2c841afc38909c90d76609835d809630521accdb506b3093c6db43439d6e0d0e75a834385720d0e44183438c360d0e31282be867b1e4419ec0a706850ae675b82b99d6a0ae615c833d90fa2d0219dcfbd0677135c7dd43398c720ce64e8833985e20ce61f18b2e86531ffc30741499a6a05260a48d32862f0edc18bc32d08050bc60bb82f196fa05f2173c12f0dbd0b9659382e5831a0b960f48246859b1234166c2ab0841048e246812280370b3400d4229832608a216cc5bf0c950b1e59282c7841e028e328809d8146027604e82bc85830ccc31a42b589860ad615a82bc85672cc4159c06d056502ee65d80bb817632e215cceb70573222475a42b79d060ade16c8e8085670c5c598401980322c8a015c02b0ba90a36199828d865e0a3631a828d93a22cba138cb2104e301c4138c32f01d908a603181c88423161c10841df80de1cfa0eec9c303bb273416241ad93fe0b120d2cab3034b09c455c414194362bea086c90b09fd006600c86de818b110c062c43d058502364de82c481170b0c045c587011710f40be403b809600ee2df84588067271c20d402b97aa106200ec5d3165d006635e80198d5e00665908019873a006635f801980320076375801d963a0076045801d8a9a007607d801d8126007604a801d803a00ae2b3802b8d962cf200ec019003b1bac00ecb1d003b1abc00ecb21003b1afc00ec6bd003b0e7400ec069003b1bb400ec6e1003b11fc00ec0ed003b2ccc00ec9d3003b1df400ec33308dd006659980198032007600e802b888200ae241802b8d7a00ae2b3802b825e00ae357802b964200ae1ce802b8d7e00ae233802b884200ae22e802b805600ce58e80338a9600ce15b803380d200ce5978033966200ce28c803393a200ce0868033941a18d2015c019005704bc015c01d00571104015c4830057119c015c42100572ccc015c6bd00571afc015c6af005700cc015c333005700ac01dcb3100770cbc01dc2b900772cbc01dc9d10077242c178402b803200ae00e802b966600ae35e802b8d5e00ae590802b873a00ae2b3802b890600ae015803b8d7e00ee220803b886e00ee59e803b86ee00ee0c2803b8a6a00ee0d6803b811a139a019c56700672c84019c39d0067174c019c0ed006710dc1f6402b89da2cf200ec019003b001c00ec6af003b2c8400ecb33003b050400ec01d00571bcc015c6e300572c74015c06900571ddc01d401d8282007600e802b966600ae00c802b825e00ae357802b964200ae327802b88ce00ae212802b966200ae0e3802b8056) (ReplayFast.packedGroup 6 0x1a623e2c4610f8b13c42c247c1963e1f0647b87c18ca21f061158ab88f7f094459e4707920a2aca10cc70706bd084e59282138432084e5c682128f7b064416147b988da1ee650685848f6f0e943dbc39d0e81011e072804781a6011a147c417051f079414747ad8b0e19223d5c32f07f11e9e55c87a7882208523d2c1e50f4b078438c47a1836608fa3cfc55d0f3f0ec41ff425d84ba2cf210acb25042b028c10a46d180921d9a00ec333003b22e400ec8b700390026004813c85070a0c368c1e50da31b441aa479d85061e760f283da850b105c142c2850e39054e20e8152872f2c7c1cbc905072d1e6e037879b80e21a322e0c5c10a711e6635788348f0f274405545f3967617ce50784088bdb0ddc2f6cb2f0bdb172458f43a78bda17ca055c46d01550e961d283a7874e2c82258cb1f0963170c3284009801212c23c2c42b0d1903ae03780ea8f071fec592477f816e014a3bdc06d16611de60f98b408eeb07943bac1e107b503ae1d280eb81d61a323b8c3f103a11dbe74e876f8b6a3a6a3b6cb3b0edb11ac3b6c39908b91dae20b876b904e1dae2ed829a8ed316fc3b4c5c10ed32cbc3b3c44502ed1d964258b1c882f105c58f476389d62cf2055c0ab0c691c262358b3088db11b459946bf96421afe1d28388894b2c7c252c8f7094b18bc32844a389463efa19ec33d16450b1e20b82c6861b1294186403180623572285c0311ab501ce0398708874f142c1d3c3a71675105e35f8417882e2ca208bc06d022d0ad607282b485df1df417740a78dc2029a30bc61716411d063a08b20843b158c10e44db89b62ca239fc73f163d0cc61988b3a858311b41604655941e1952002cac70009077e09781de805700ac59940338df200ca3b0c24f00a503761c680dd8b0a037606e83fe8ebf2c9c3afc2510ebf13b4029475793a62cca0d6ca0903591d562fc8b3c8ea7283437f427f9d4a09fe753827f84fe3a72105c20b15751c1e59287078ff61c1e3c487068e9f1d3c59447518bee1a623a7c77d07b51d0e0958b1c8a570aa4295c52b16611d06357868c8df705ac37dc119038d144e28986fb89f61022326cb290c9b1af430ecb290c3b1fec38e440d9652103635e83da873f07841cfc2e702ed0e5e35e864a866f2cf419bc25d07c10c7659d831d88921bfa108c211164909ae205826b84621bfa0eecb3b03bb1abc0eec6bd03bb1afc0eecb2103bb0cdc0eec90b03bb2cf40eecb2303bb1d0c0eecb1d03bb0e5c0eec40b03bb18740eec31d03bb1b7c0eec09303bb1b8c0eec40d03bb0774135c1a504d71584135c26b073f1cd4326431d8d5e0c7635f831d96420c763a1831d963a0c761cb831d873e0c7627e831d80d60c7618e8b308c3b0e5c30ec2810c3b13cc30ec7771665131620884c5898a2ae21fec1dd15790e5e5078b3284ff3a6c13fc5b5075109b659e826d877609b613683e084132a04104c27704130afc104c2090df509ae13f826b872e09ae200826b87fa09ae1d583e4836b06d4135405980b2187218ecb33063b274418ec8b70c9902ce059831c866f2cec19bc3370e83283c59943378d5e0cde35f8337866e1d064888741965e1d061bb874186d61d061b887418e821d3e59d874f88121d3e564874f834a1d3e591874f881a1b7a3a6c3d70e9b10c43a6cf070e971a6c3a5c3d30e9715ec75f474196421d061cf874196421d0659387418b361d063a18741963a1d0603480f0866f2cbc19bc6bd066f1abc19bc6bf066f2cec19bc741066f2cc419bca1b066f2cf419bcb21066f2cec19bcb23066f102c19bc39f066f100419bc3370e9719343a5cb330e971ddc3a5c9bd0e9717143a5c2810e97103436f440188021d2e5d683f88e93170c3894745809e04fa3a1cb230e871bcc3d147418d7e1d06357874196421d0635e8741965e1d062f7874187361d06197874188021d065d68b3c817f034c05f473f8d5e192a023c04705791c1e383873f84561c2a0adc15d02b7056c1f443c387862cca399cf790e1f12947e043af875e1c3a15dc2bb1639127e6b2849f8e66358a218cf0b0863127c218c6ab08611cf6741873d90ae3a0239dc90b163d16b60258176855316b4154c2a9163910c67bd86a486b334d41acc4b11a650d3e6da834f9b6e0d3e1ac834f8f2a2c9a02ac055069d0016499800590fe0012055c46b015702ac599409d8c4202721fdc24b054109fe1b6827f87620fea10ec21d08610276319809d84fe027239bc9dd0e6f242c559473586662cca38bc7fb0e2f2c9438bc49b167917c623085f08e2b1a3438ac1b10aa11c4641a86a38bb60a8220ec0610839199631c866589922aca330c25d0cc3095c38e452d8a5a2cea2c6cb3b0b1b02dc22844c187560ffa1e1c333078722e41fc41c18cc2070633281c0835719840d5c66503550d76332835d8b1a0d761ae83c2888f199422342f98cca0be21d6c35d075b163426043018b1a0c061ae830086071634181c35d06050b561ae82d58b1a0eb200fc01f05a912ee00f84ba85a30d7416845d786ba1a8a259c35d09650c961ae832487670d741d9c58d0bad0da62c6836885a70d74169407380e60eca348c35d0d210f1e33283c6893f199424f44af8cc212ba1e4c58d07911a9633086a4894b198425244a38cc2128a362c6650d891aae33286aa8d5b1994356439186ba0e462c683908707))) (q (q (ReplayFast.packedGroup 6 0x18141b747d38c7218d2372cb3b0dcb2b2c372c9330dc91ef61c587bd9d561ef613f87bd9d861ef63a587bd9d7e1ef633c87bd8d2e1ef635587bd902e1ef67bd87bd8d5a1ef67bc863c8d8b009c362c2ad0b3d18f67e3830c8b2b07942cac12b03a101d64e98706805f2c74017c049005f00bc03ac07501150aa6154863c875f0aa42ca438585520e1213fc2a904fd0d763de83ae83830aa40e0c7d303810d3e154834f869e0d763de835d8fa60d721d6c2a9075b0d3c1d6c7bd07590c061a783018f7a0c06154830086070d3c181c7bd06050b563de82d487671ef41d9468f8fa61a3a169c7bd05a50c8e3de832280170aa400543a985520ea21e3c7d3078d0e2e154838a8d6b1f4c36243918f7a0e421c1c7bd07070d3c1c14321869e0c863de83208ce30aa4338437b8f7a0dee1a7837a86df0d3c1b7401f803e1ad61a786b48c070d3c301c01f0c05207e1a78dbe90330aa473c48178fa63c0a018c0311ae901ce0398d42902b00c46bb4813869e370a408c34f1b8d203e1548e7a8feb0aa473e46798fa63c1a2e6c7d31e150abe0398d4084233b242e64055964a01562418055890a015610880558b0e015602a82bc826732ec099c0bb0cf1015e2418057887e015e157805788ce015e099842080532c74014c0570051136e0ee84da8fdb2cf43f6c0b10fd91d3664a82d088631c5c218c3f1164d0466228811982321612195cb3b065713ec195c409065711b4195ca0f06550cce59187f483571f4c0d5ce9503573a440d5ceaf03573b1c0d5c69f035700040d5c431035706ac199cf0706671dbc199441988322cba2b7ca0b0add13fe48084fe8b9b3a94295c7d30a550e8e34583a28ae701cc2b9c7bd0ae70d3c2b9c2a90ae71f4c2b9cd410ae7355c2b9cd710ae717fc2b9cdc30ae7376c2b9c65b0ae7175c2b9c4b50ae70ebc2b9cd3d0ae7354c2b9cd6d0ae717642b9cdbf0ae7375c2b9c60b0ae70ee42b9c6830ae739ec2b9cb270ae738442b9c0bb0ae719d42b9c2d10ae719fc2b9c3230ae739e42b9c3c90ae73a442b9c6050ae73aa42b9c36f0ae73b242b9c6090ae700042b9c6410ae70e2c2b9cea50a573b143a6450b964e142e058851a8977179425dc63f1649127e2b98b2e803f00c400fc4bb003f142c00fcb27003f007c24fc49f1af9142e018850b832e12ea018c073006300c4285cd410a17142c295c1491649142e039850b8062142e6a0850b8a1614ae2ef8d4a869f0d3c59142a98a560aa659782a9855217362e68b30897735d425d480d8aba20362cf818490170bc4405c12708e11c9e393880b80960bc2404c77d07bd116e59d845b8aba116a403c46d100f11ac20543fd92160ff209ac06d026901ce03987bd99fa1ef620b8cfa8c7b1f4c31ece9d0c7b3a5431ecead0c7b2cbc31ecb230c7b0d3c31ecdcf0c7b1b0c31ec1ab0c7b39e431ecec70c7b19fc31ec69f0c7b19d431ec4310c7b182c31ecf070c7b375c31ec69b0c7b36fc31ecec30c7b176431ecea90c7b35b431ece8f0c7b359431ecd630c7b0adc3de45958fa616565918595869e16566e785959ada16561bf85959b8616566ed85958cb6165633b85958d06165673d85958356165673c85958cfe165633a85958c0a1656305859586fa16522e6c5cd0c7b18f458e4801964620063c487008fef1cc43fb43858fa60e1674a83859d5a0e16350838596460e161a783859b9e0e160d583859d8e0e1673c83858d3e0e1633f838588620e1633a83859e0e0e1630583858d360e166eb83859d860e166df83859d520e162ec83859d1e0e166b683859d060e166b283859ac60e1613b8384825304a4400cb231003086c400cb2510032cf4400c4ed10032c9c400c7890e011dee30684b08037064c00dc1870037006c1f84129967604a627d8129900204a65978129970204a61108129843604a659281298dbe04a658f8129964604a63bd8129963a04a63738129825e04a659d8129881204a62d18129885204a62368129966604a60ef81298a8604a632981298d8e04a62298129964204a630b812986f204a620b81288ef704bc3bdc77b167520163dd86508ef71f343bdc4090ef71dec59948038f121c023bdc77b0ded200658f8801844220060868b328ff32d5407947f7873a03da3fac78d0e01178e0fb85e38402178a00ac6b3002b005425347f3873613f233cc679164d1fc61bf87ef832e35b22dace950b6b3ab42daceaf0b6b3a6c2dac5b51d1d178e58f85e3828a178a399c6ab0e671ab4399cf7b0e651fb605c87ed8b3e1fb615e849989320f823f4c70f0fd31cac3f4c30f0fd31a7480247e3812a1f8e049859e8f6f0a04162448195961202207c40f0f6d1f862c387e188c61f860e687e183061f860b883e88e7f16fc39f47dd96661f7645b87dd941a18d2237c46f1679062618a81898312073215dc84305751f4e77d87d38e6a3be23e8c77d10691f3e2fb87088e932c943a4ca850e9308043a4c1f70e910a361468b3282cf059c188427b8dfe09ee13d85a28f9b2cec3e6c5a30f9b2f5c204444388862cea3e5c1510f97071c3e5c10302d5172e2e58b1e86673a2c199c69b06673aac76140c3874a030e4c180c386661002060c4e501831a34060c0c101851f263bb88348f5724143d5c3790f57242c3d5cb2f0f5715ac3d5c3990f551b3647b8b1e8c371b3430d47c78856) (ReplayFast.packedGroup 6 0x19e64858b2e8c4b1e64312c6a30899129e33684a78676129a1c0cd71070101ce69e8072879f1a2c1e746018a1a2cca257c71706a908de59882378c0208de2578237931208de5df82378daa08da300c92d0c0324e4300c5c30ca112be4c484af8c021b5a237c7770c490e1e7bc8387870e1ab21c5cb3d071712bc2374161885e05860b083e885770aec187427f871609fa05ec691017b175c05eccbb017b32e405ec0bd0c7d180642382378b5e08de11b84b08bff1cd42d543cf87a60f3e2ff83cf9ef60f3e2238387907e0e1e1c383ce895f12a416142bb85761c3a17cc68f05f10f1e1e384ae8bff0f1c35245cd8d6a1a921e7c3cf102d0e0640a8380806300c42ff43c9902a17fa039c0731ab10da60398d56855f0abc6ab432386460da2169c2d307910c1e183881887af0f5c2e643d387a619e2185c30b0fe90c26184880e87030e0440845ff8c0220421bfc37f10250e862ff881286bb0e841ae44f789ee2c9a060c0c11641049e10f812681bb037459d480b90162cca3f9c7f31641178e3bb88508b2b1ddc2ca42038406178a0a9c0fd02a517062e08b1e8f8b1f1459d47698b7a1da21b3c41706cd033623680cc903f04bc3d1461b8c362c7a123c247164d1ace3598b3a87470e8c59d472783ca1c9a014c04100510a162ba82849017271c405ca090c691d4e59d8753929a1d4a3d3c187167d12463be84918eee12460f28491809612463b4849182ee124624887a7963a1e9e03487ca8013352c004c74d00130024425476380461162050c29301411a86506847c884f23fc213469f96621a7e1cd869f96621a7e038869f865e0c422dacead0b6b16d474e437d86fa207a342c39b0d0b0cbc20046218d3e17321a1c6850fe90286050834286373a94420413186362c72093c1270263202c098c4710261186e16b861b978a14e22eacb250bab161c2eac5d5058517a6176857b992a15ee64b857b906e15ee31082be826732e4099c5e9026512ce65584b280d72c74035c06b0c3500063508001800215ee2bd8ec68e972cc43a5ced110a91cce051820e8d2f01bc188462b871618ae13f862b9d5618ae762862b9d7e18ae3a5862b8d2e18ae33c862b902e1cca26ecb2909bb1af426e40858f4e0216042862b8aea18ae15e862b8ec6090a050c62b0141216e496885b92720afa3a6c4930e9b0b8c19d44b58d8220aa0fcc69103f312d40fcc35d03f334f40fcc36903f334cc0fcc32303f307e43a6450f89f6143e287840886af0d5c20d437585560dd242cc9d31579091e05a82478326091a15dc2bb1ef11fce03887f289ef0fc427bc2c309ef13dc02947f186461fc21b1c3631035036e06d885981ca03ca108c65b0421002669a8009801234ca42bc4b506b91bbe3778857977a1b6a42ac30503551f7659987dd93a21f7241ec83d0791214e6b688538bb2375a2e9c0690a3113c627885d290a301a42ca417b82f205ee5bd817a909f11a4427c4630b0d009e59780278db6009e01386ee909b10ec426c441109b195c3b842bb907e1ab2013cbbd004f0aec013484b8ae61ac20a0c93f028113061c784c08ec31d8432047f187921d8641086088d370d7434dc4b50d370e8434dccd30d07169c168467f8d3619e226dc323079112663b08b26889f136c59443b3967a0ece276849886eb0dd41ab430d861a2ca21d1c44f07472ed42c2430d8d7a137216dc59f08050b5623182d588d21cba0c8cd65032306446b14189966206262318188856b04fc15a419f855e067e6ab819f902a067e2eb819f896a067e1ae819f9a7a067e6a9819f9ae6067e1c0819f9022067e6ef819f8cc6067e3f8819f9026067e6ed819f8cb6067e1df819f8d0a067e3fa819f8766067e16a819f86fa067e40f819f9bae067e305819f8772067e341819f901e067e74a819f9d5a067e33a819f8cfe067e40c819f9d22067e754819f9d92067e34f819f8b9a067e00f819f8782067e338819f8d82067e350819f86de067e304819f8c82067e0d0819f8716067e13f819f9d8a067e34d819f8cf2067e355819f9ef6067e186819f9ef2067e356819f902e067e1d1819f8752067e180819f9d06067e740819f85b6067a1fdc21b07f51ace1ce845a894f06ac35842ad857a0ab62cf82ad86d6100a008c2ad004d003658e800d894e0036359800d801a00460088b3e908b0e2c422ceab108b09fc420cec91081005600a8b1c9087354c421c4b510870d7469e4841800214aa099c133057d0186030884180ca014a41fc697102d084633b81dd8d06203a059ccbb016702cc65c41c1965207060ee83da834307040d0c38b03431dbc0d0ceab0421067e6b2819f9ac6067e0d0819e8bb3176440f4131843e04c241ec2d1064520ce41983e4906f325441bc633192d20ce072883381f60cda418c67f1031067e0cf8b3e905f0fc43b044c78da6131e12884c6875f373c1d7c5d7075f12d41d7c35d075f01cc1d7cd57075f20541d7cd3d075f354c1d7cd73075f0e041d7c811075f377c1d7c01f075f198c1d7c3c1075f19c41d7cb27075f38441d7c0bb075f065c1d7c67b075f0b441d7c685075f0c8c1d7c7f5075f0f241d7c6c1075d20b60998cb890571624415c5d91057207c415cdd71057182c415c3b910571a0c415c80f105706ac415c819105719fc411c67510470ed4411ce0f10471824411c1971043)) (q (ReplayFast.packedGroup 6 0x2cca072c94b013f039404f42b58f861942054cabb01531c6c054c281015309cc054c63b015302a4162409f9646027e1b8809f813e0ad62d982b5857a0ad659382b580060ad627786ce81131bfc044c08915f5032e0f280cb83c2032e3ba80cb889a032e1aa80cb89fa032e0dc80cb87b2032a114c229056b20645974229963e08a60868b3283c72ccc30940cb8506032e20580cb89f61a22057c2390b5d02a63cb87ae811b02a4065408987ea14ca002c00501132054594407f965201fe14a807f853201fe20f807f971201fe593807f90062c9203ac07500ff274c03fc3f900ff0de45594005966600165918005963e001638080058dbe00160ec8005903e001641080058a46001628980058f96001659780058e3e00160c28005800a01fe044807f86f201fe559807f8cca01fe55c807f88a601fe4e9807f86f201fe591807f898a01fe1b5807f8e0201fe03f808d964e02362d9808d849e023620d808d8a360236357808d8aea023620f871c80ff2c8c03fc70100ff153403fc78900ff1e5403fcac900ff2c9403fc40b00ff2bec03fc07f011b193c046c2f1011b2cc4046c04b011b24cc046c9470fd101fe592807f83ca01fe0f0807f850601fe0f1807f889a01fe1f4807f804a01fe079807f84da01fe03f82b4800b1f2c002cb2f000b2c8c002cb1f000b207c002c71f000b2084002c523000b0fe4002c335000b0cb4002c6a1000b1cd4002c5ef000b2cc4002c185000b1c04002c513000b0014046cb27011b17ec046c65f011b1484046c229011b073c046c1c7011b0654046c187011b0634046c0c5011b0234057c94d015f03cc057c05d015f173c057cb3f015f1234057c11f015f0114057c41b015f02bc22c408d811a1526592854985e2152659e8549808a152232fcb230cbf208432fc5130cbf148c32fcb1f0cbf1c0432fc0050cbf17ec32fce110cbf373c32fc01f0cbf35f432fcb270cbf065c32fc0310cbf377c32fc67d0cbf02ec32fc6910cbf1f2c32fcb2f0cbf207c32fc71f0cbf0fe432fcfc70cbf1a8432fcd4b0cbf0cd432fc32d0cbf17bc32fcb310cbf061432fcf750cbf1b7c32fc1d90cbf3a7432fcfeb0cbf400432fc6ff0cbf09ac32fc7530cbf251c32fc57b0cbf334c32fc4fd0cbf009432fc0f30cbf215c32fc0690cbf017432fc3690cbf2c7432fcd710cbf00cc32fc3a10cbf0cec32fcddb0cbf199c32fc67b0cbf002c32fccab0cbf0b4432fc3230cbf354c32fcd6d0cbf176432fcdd70cbf197c420c67710830c2c420c6c110832104423c8f7108f0afc423c555108f04c4423cb25108f37a4423c149108f0fec423c60b108f0c0c423c383108f391c423c675108f0c1c423c301108f0774423ce91108f09fc423ce95108f3abc423cea9108f3b14423c001108f3b24423c3d7108f0f3c423c6b1108f1b2409d4841964e210655c8841906e21064078841808a21065928841967a210659f8841830e17e241bc665106f2ae441bc2f10f17203c59245fb83ca17ee0f085fb850617ee22685fa800b1f2c002cb2f000b2c8c002cb1f000b207c002c71f000b2084002c523000b0fe4002c335000b0cb4002c6a1000b17bc002cb31000b0614002c701000b1b7c002c1d9000b144c002c54d000b1e24002cb25000b20dc002c521000b00143c5c1c70f17018c3c5c0690f172c743c5c4270f171b3c3c5cafb0f1718543c5c9330f1703cc3c5c2bf0f1701743c5c8f70f1704fc3c5c6650f172ae43c5c17d0f17012c17b46cf95921b3e565878a800b1cd4002c1e5000b0784002c283000b1714002c80b000b18d4002c355000b2cf4002c261000b14a4002c7d9000b1f5c002c3bd000b0b14002c411000b2bec002c0050d9f2ae4367c9470d9d20de37f883784d620de2218837928e1e2e36784528e3f1c0438fc6bd0e3f1c1c38fc9050e3f1dd438fcab90e3f0ce438fcb250e3f1eec328408d80d2023658e808d80de0236598808d9646023657d808d8b72023636b808d8472023614b808d90920236423808d8e3e0236407808d8f1602360468aba90431f2c410cb2f10332ccc40cca0d103327f440ccb3110332c7c40cc64310331b7c40cc7011033076422948178eea194a40acb23102b078440ac295102b0a6440ac21b102b107c40acb25102b200c59348138f121c02291c3a50a47148c37f481180e220460f381c6901f2a143fac78d057d1fa615f87e984560b5a3e5cb330f97043458f45fb8bf613f2344cb230d131bfc344c40b0d131a243e5c7210f9713f43e5c7d90bf7069c24c44ad966212b62fd84ac8a0305543e54337967a0cde24d83378a020cda351c3ff0d47167c59e4337866e0d5210ec1e104391a2e7bc87e88753175c1d4c2d107530d741d4cd3d0753354c1d4cd6d075317641d4cdd70753182c1d4c675075320c41d4ce8b07533a941d4cebf07531a2c1d4c29307530ea4351c2bf0d471904351c1310d4500a601480f6896b0d0c25a40ef80c603be0e880ef806e03ba1ecc0190a650f4e20883d38e2e2ad209dc13b07b10e1e345838787a60e1e35583879ef60e1e1c3863c8037071c00dc1d10037046c00d46b596661ad645d86b58f0218d22e7c1370b9d1a9659f86a5808a1a960be86a5826e1a9601186a582361162350c32f0d432cc4350c7350d431a8459946a38c121a8e16988208d1f0e6c347c07101ed) (ReplayFast.packedGroup 6 0x2aec0f1c1e304e31c6c138c41104e309cc138c271052f102c14bcafb052f24cc14bc80f052f0afc14bcb25052f153414bcb27052f0a5c17bc24905ef2cf417bc4ed05ef098c294429796460a5e16282978c760a5e0038297963a0a5e02482978bc60a5e1788297887a0fc2138c27304e32c8c138c28104e318ec138cb3d04e31f8c58e4229963e08a65918229821a08a65978229800a08a60448229882a08a60738229834e08a60728229848208a674e82299fd608a65598229957208a636f82298e0208a60ec822988a608a61388229966208a6114829785ee0a5e14b836b967a0dae414836b82d20dae328836b8f762c9217bcafb05ef24cc17bc94705ed0a5e591829789f60a5e140829795920a5e29d82978b8a0a5e59382978a8e0a5e127857084532cc4114c9c704532c8c114c70104531b7c114c1d904530cec114c63904530614114cf7504531054114cd4b0453391c114c229052f292c14bc349052f2bec14bcfc7052d0d264998349928e0d264078349964a0d263938348852f2cc414bc66d052f3b3c14bcb23052f2b1c14bc29706d72b241b5cb3d06d704ec1b5c49d06d70ec41b5c3ab06d71cc41b5ccab06d72c741b5c42706d716bc1b5c57b06d7203c1b5cae506d725341b5cb2506d737a41b5d00106d7334c1b5c14906d70ebc2324229964608a620a822986aa08a62ba82298f6608a6114836b964a0dae57d836b85e20dae499836b928e0dae025834985ae0d16115834884e32c8c138c00504e32c7c138c10d04e32cbc138c08904e3039c138c1a704e31054138c0e504e30904138c70104e309c41a2c64f068b09ac1a2c6ff068b252c17b4241882a1c7a044c10d01132cbc044c6130111069e59181a78506069e0f281a7821a069e59781a783c2069e3ba81a78c26069e20681a7889a069e1aa81a784e2069e59881a783c6069e4e381a7937a069e0d3824186f2090647f824191ee090638082418dbe09060ec8241858a09061148241967a0906205824195f6090600c82419266090615f82418006090625582418d4609060d4824181360f620d3c1e5034f07840d3c613034f10340d3c44d034f04340d3cb2f034f09c40d3cb31034f078c0d3c9c7034f0d540d3c775034f0a0c0d3cab9034f10440d3c6df034f1c040d3c1d9034f114c0d3c229034f102c0d3cafb034f00640d3c529034f16ac0d3c5c5034f0f0c0d3c88d034f0d140d3c0ed034f0dc40d3c6fd034f069c120c7d5048108a659182298fb208a61148239849e2c9a114c4fb04531f64114c281045315c4114c5c50a8d078e55981e38c6a078e1bc83c281cf2ccc073cb1f01cf2c8c073c10d01cf2834073cb2f01cf2cc4073c64301cf2acc073ca4701cf1054073c1e301cf194c073c1e101cf1034073c44d04e103961d280e581ce039637f80e58a4a071a002c005019720545944005963e00160f18005800a032e39b80cb965e032e59980898d4201d2002cb33000b0014044cb1f0113078c044c22901130dac044c3f501130224065cb2301971b7c065c7010197032c072c2e701cb039411ccb310473131411cc517047308e42a4c9330a93251c2a4c94d0a9313f42a4c1b30a930bdc2a4c8f70a930afc2a4c4ab16790bde55982f795720bde31c82f7901e0bde59282f785e20bde02582f785ee152616b834983760afa11cc08904732c7c11cc1e3047308a411cc6df04731c0411cc36b0473001411cc3f50473039411ccb310473131411cc4670473118411cc1850473076411cc0cb04730b9c11ccafb04730d2411cc379047323fc11cc8f704730fe411cc3c3047308e42a4c9c70a9326f42a4c2c50a930a5c2a4cac70a9316e42a4c5af0a930afc2a4c1d10a9300bc291c555164908e60ec8239964608e655d8239858208e638d8239850208e61398239858a08e631d823984be08e658e82398de208e603482398bc608e611c8523805e1e2a1a4c51706932c8c1a4c6df06931c041a4c1d906930b9c1a4cab306932ae41a4c45306932b241a4cac706932cf41a4cb2706930ec41a4c24f0693148c1a4cb2506931ecc1a4c80f06930bb41a4c41b0693090c1a4c3490aed148e19c85238bf2148e0d9826e898b0764262cb23098b1bfc262c26b098b102c262c753098b251c262c4fb098b13f4262c1b3098b1314291c8f70a470afc291c4ab1679131627d84c59572131622984c5901e131622184c58eaa2c92072c18501cb0b9c072c06b01cb11ac072c80701cb09c4072c5ef01cb1a3c072c0e50dfd0fd617383f58e3e2cca04fc453013f23fc3674089800a022658f808983c602261148089819602261b580899646022659980898e0202261738089838e0226044809f839e027e408809f80c6027e034809f80ce027e598809f963a027e499809f928e027e4a6809f81e6027e04f83f58a660fd61ec83f5846a0fd659383f58a9a0fd63c483f5857e0fd659283f591ee02a619c8ab2813f2c8c04fc3f5013f061404fc05d013f2ccc04fc033013f1b7c04fc701013f076404fc2e7013f102c04fc09f01530fe4054c3c301530cb4054c521015323dc054c2bf01531554054c54d015302a4262cb25098b2c9c262c6390989148655985219572148622985218c7214864078521888614865928521964e13161788253830e094a1fac2e707eb1c7c599436b963e0dae597836b821a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c72042cb27010b2c8c042c093010b0254042c701010b2c7c042c24f010b1af4042c905010b1f24042c7c1010b2ae4042c651010b1ecc042c1bb010b2c94042c31d010b086c042429784e20a5e26e8b1e84e32c9c138cb2304e31b7c138c6f304e32c74138c12f04e303d4138c77704e30f7c138c61304e309c414bc29705a70c34169c0f705a702c4169c32b05a72c7c169c10d05a72cbc169c04905a70044169432b8aca2cf2186cb23061b1bcc186c06916390a5e593829781ea0a5e591829784e20a5e20f82978c260a5e3bb829787be0a5e36f82978de60a5e58e829796aa0a5e0498297812a0a5e58f82978e020a5e0868297849e0a5e5978297852e0c36169830d81e20c3628d830d89f60c36195830d8a2e0c3630a850685a716cc35142978aca2cf2138c61304e31ddc138c3df04e31b7c138c271052f0a5c169c4fd05a7117c58f429796460a5e379829780d22c72138c77704e303d4138cb2304e3184c138c3df04e31b7c138c6f304e32c74138c09304e30254138cb1f04e30434138c44f04e32cbc138c80d167908562b28b3c83832c8c0e0c021038309c43d740fb84c21eda07acb1f01eb03d407dc56d01f71ddc07dc567038103d63bb80f587be03d658f80f581ea03ee18680fb8d7a03ee3e480fb8aea075a07ac0f501f72c8c07dc61301f71ddc07dc6df01f71bcc07dcb1d01f703ec10ac221042b085414bc1e10c49085610a8297812a0a5e04986a2842b01a427e40fb8eee03ee22680fb8dbe03ee07a80fb8c2603ee59180fb8de603ee58e80fb81f6085604a821581261a8a07dcb2301f71bcc07dcb1d01f701a427e40f5963e03d616980f581ea03ee18680fb8d7a03ee23780fb967a03ee10e8b2481eb0de407acb2301eb0b4c07ac77701eb0ddc07ac61301eb0dcc07acb2f01eb1b7c07ac6f501eb1b8c07ac6f301eb2c7407ac0f501f7085407dc79901f701a407dc36d01f72c8c07dc0ed01f703c407dc4fd01f70f3407dc73101f71c0407dc0fb052f1e2414bcb25066d08561108215941e08563bb82158aea08563b582158ff6085638b8215967a085614b821589f608562f9821589d6085610a834f8f2a1c0207acb2301eb1b7c07ac6f301eb2c7407ac37701eb2cbc07ac36d01eb184c07ac2d301eb283c07ac77701eb0d5407ac45701eb12bc07ac44d01eb15d407acb2501eb087c07ac05901eb1fe407a405980b220ca17cc1d505f32c9c17cc24f05f31ec417cc1bb05f3206c17cc36105ef0f1440e42e1871e0b8605c80f085a72c7c169cb2705a70de4169c2d305c3283c170c37705c30db4170c37305c32cbc170c1b505c3166c170c22105c308a407a42d3963e0b4e3bb82d386ee0b4e59782d38c6e0b4e50782d3889a0b4e1b682d386e60b4e0da82d38b3603d607a82d381e20b4e1d282d38a0a0b4e1cd82d3871e0b4e25682d38e622c7214bc52909e5043e0878b2484e31f64204424190262c920dacb2f036b01bc0dac071036b01a40dacb31036b2c740daca0d036b22dc0dac5bf036b20ec0dac557036b0b5c0dac6d7036b104c0dac6dd036b08b40dac947036908a635782298eea08a6325822985b208a62488624834f170c0d3c1a70961056658f815982b208a6038822980d208a65988229963a10da0accb1f02b32cbc0acc00502b30564114c21f04532c94114c61304531c04114c4fd04531abc114c58304531ec40f1c651034f2f0429c4159963e05665978159800a056617381598c26056627e81598d5e05663ba81598c4a056624881598c96242a098c5010301039e28980e7896e0fa2072c07101cb118c0e340cb8c26100204fc6ef165d001600280ca8113022404fc409013f2b2404f4089821a02265978089941a02264fe8089966202263218452800b2ccc002c0e7000b2c7c002cb23000b0014044cfeb011335f4044c10d01132cbc044ce9d01130224072cd4b01cb1054072c1a701cb0394098c24102633dd4098c185026308a4098c3790263190c098c8ff026323dc098c3f902632cc4098cecf02633f1c098c73502630cb4098c33502631c04098cdcf02631b7c098c01f02630764098c1e3026318e4098c9c7026326f4098c33b02630b14098c66d026309c4098cafb02631854098c9330263334c098c57b02630afc098c55502631534098c1bd02632c94098cde902632c9c098ce11026332ec098c14902630bc4098c3fb026319a4098c19702631a44098c2af02630124098c2e10263391c098c671026300c4098c857026335c4098ccab026304c40acce8102b30c840acc30102b3377c0accd3d02b30e840acc2d302b30e440acc37b02b30e0c0acc3a902b31ae40acc3ad02b3198c0accd5302b3376c0acc58902b30df40accdd902b312fc0acc3b502b320fc0acc6c302b319ec0acc65b02b30ee40acc30902b320c40acc34f02b30d0c0acce9502b33a3c0acc27f02b33ddc0accead02b33aa40accec502b33b1c0acc3d702b319fc0acc3cf02b3111c0acc2f902b31ac40accf7b02b33de40acc70f02b3128c0acc30f02b3056414bc69d052f16c414bc6a7052f401c395427189f609c65648271958e09c659e8271964e09c615f8271877609c625582718aaa09c60c98271830e09c62e88b2483c72c8c0f1c6df03c707640f1c10d03c72cbc0f1c08903c7069c0f1c24103c706140f1c41503c7) (ReplayFast.packedGroup 6 0x5c012c77d004b0bbc012c177004b0114012c02500a7146c029c49900a702b43d3402580f206a2011c063004702d407b40178bf6005e1bb801787f2005e19a80178e6a005e0c2801780f6005e2228017964e005e31a80178c4a005e59e80178e4a005e01280178282005e1dd801782ee005e1298498801f2c8c007cb27001f2c7c007c701001f093c007c6df001f0764007cdcf001f037c007c029001f0b9c007c613001f014c007c1e5001f1df4007c773001f1e04007c00f002f088400bc21f002f2e0c00bcb25002f379c00bc555002f2cf400bc13b002f085400bc01700470744011c1c70047033c011c1950047061c011c1930047146c011c50b00470364011c547004702e4011c0ad00471fb4011c06b00470f94011c73500470bb4011c09500470244011c07b00472c74011c02300ef2cbc03bc5bf00ef080c03bc2bf00ef00ec03bc46b00ef1bfc03bc231081100ee598803b926600ee0578afa80470b9c011c5ef00470cd4011c5cf00472cc4011cb3f0047119c011c04500471bfc011c6d9004724cc011c02300770afc01dc459007700ec1014017893a005e72380179c22005e01480179afa005e5938017832e005e01880179bbe005e33180178cf6005e1a180178c06005e33e80178ce2005e6a580178176005e34880179956005e2f2801785a2005e1ae801786d2005e6b880178742005e6ed80178cb6005e33b801783ba005e74a80178d0e005e7ba80179646005e074801780d2005e038801781aa005e033801780c6005e111801799a6005e58e80179662005e76780178a36005e11f801787fe005e1fc80178786005e19180178df2005e2ba801780ee005e1348017832a005e0d9801780f6005e6a980178676005e38e80178352005e6b680178d52005e16480178bb2005e15c80179bae005e30580178cea005e41880179d22005e0d580179d5e005e76380178c42005e07a80179f8e005e358801681eb01c407acb3101eb01a407acb1d01eb01bc07acb2f01eb06d407ac5bf01eb20ec07ac2030e59005e6a580178b9e005e02280178db2005e0a68017802e03d669a80f586ca03d618180f58c5603d618780f58cba03d680080f5890614ca007c053001f0794007cb23001f2c9c007c24f001f037c007c029001f2c7c007c2e7001f184c007c491001f003c07ac4fb01eb102407acafb01eb193c07ac01901eb2cc407ac64b01eb14e407ac93301eb251c261400f8052003e593800f8922003e3be800f83ca003e138800f81ea003e0e8800f832a003e0c6800f830e003e0c9800f88e2003e0bb800f82fe003e01e800f801e0a5e14b82d38a360b4e28582d381b20b4e05682d38a9601aa14bc1e5052f074414bc193052f061c14bc0cf052f06a414bc829052f0de43254271964e09c606a827180ce09c603182718a3609c611f827180ee09c60ca8271831a09c6238827182ee09c60bf8271801e09c60d4822386ee088e1bc81b483530ffc0d4c3f9035301ec0d4c05f167d014e5918053964e014e12780538dbe014e0ec805381be014e17380538c26014e02981a9844206a65c181a986aa06a62ba81a9967a06a610a81a98a3606a624c81a98a8e06a63f681a9831a06a639a81a9813606a604a81a9812206a658e81a98df206a631a81a98b5606a613081a98a5206a616281a9892e06a614081a989ee06a620481a988ce1082029cb2300a72c9c029c24f00a7037c029c6df00a70b9c029c61300a72cf4029c14100a7075c029c35500a70854029c0530353146c0d4c50b035306540d4c18d0353151c0d4c0b903531fb40d4c47103531cd40d4c3e50353026c0d4c0910353139c0d4c497035313dc0d4cb27035306340d4c195035311c40d4c1d9035318d40d4c5ab035307cc0d4c9d103532ac40d4c2f903532cbc0d4c2d7035310cc0d4c1a904471c942d6421589f608562768408828315d40a0c25106a903d61fc80f581da03d61bb80f586f203d61148b2e81bf158459e40cf8aea033e11180cf8aee03c2044c0cf0113037c044c51b0113071c044c4fb0113145c204406b87fe01ae0c2806b87ca01ae1bc806b836a0b82014cb230053283c014c0f500531b7c014c6e3005301ac014c02901130c34044c45301132b24044cafb0113101c044c70101131f04044c793089100a659180298dbe00a63798029963a00a6097802981ea00a63bb802987be00a63098029828200a610a8029811200a61388029963e00a60868029965e00a60248029830a00a601482978d8a2cf2138cb2304e31b7c138c6f304e301a458e4089964602263bb808981ea022603580898282022610a80898c2602261ef80898dbe02263798089963a022637180898126022604a8089963e02263808089821a02263c98089965e02260448271901a2cf20a0cb23028303d40a0c61302831ddc0a0c3df02831b7c0a0c6f302832c740a0cb3d028302140a0c14104e313f4138c45f163d050659181418de605060348b1c810b024c042c095010b2c7c042c10d010b113c042c80d165d01ae591806b8dbe01ae379806b963a01ae371806b825e01ae07a806b941e01ae593806b84e201ae27f806b965e01ae024806b852e01ae20f806b810a01ae0358141966205060a082d391720b4e49f82d3861a0b4e22982d385a60c7628a84f4861b241458f42d396460b4e37982d380d2)) (q (ReplayFast.packedGroup 6 0x99201bc07b006f1cd401bc0f1006f074401bc05d006f00dc03bc47d00ef1f7403bc17f00ef05dc03bc745165d01ae3e9806b850601ae0f0806b8b5601ae405806b86aa01ae38b806b89ce01ae289806b8a5201ae3c8870080a7158459e400f801e014e029806b851e01ae32982e680a7003c029ca0d00a72cc4029c39b00a701c4029c46d00a72c9c029cb2300a701ac029c37900a7014c03bcab300ef274403bcb2f00ef16cc03bc0f100ef2c7c03bc41500ef1abc40b405386f2014e1bb8053974e014e1b6805386e6014e58f8053965e014e2cd805381e2014e39f8053963a014e2e9805280d7003c035ca0d00d72cc4035c39b00d700a4035c07100d727f4035cb2700d701ac03bcb2f00ef01dc03cc00500f32c7c03cc3ff00f3056403cc6df00f304bc03cc65300f3195403cc44b00f3079403cc28300f3063403cc47100f3078403cc07901130d54044c72101130764044c7b307f901e6592807983ca01e62368079964e01e60f08079843e01e622f807981e201e61178079846a01e605f80798baa01e61218079813601e6048842080ef01ac03bcb2f00ef01dc03cc10d163d01de2b08b3c80d7003c035ca0d00d72cc4035c39b00d700a4035c07100d727f4035c46d00d72c9c035cb2300d71a7c035c50700d70a94035cb1d00d71b7c035c12f00d718ec035c2ff0b1d017e0f18b1e80a72c7c029c22900a7088422f40258b36008e11480f0802f1b1c3fa400f801e005e59180178c26005e0148017964e005e00b8023800a008e20b802387be008e1478023850a008e08280238212008e2c080239012008e3b98023963e008e08680238852008e17380238dbe008e597802383b2008e1278023848e008e59e802385f2008e10a80238ca2008e29c80238932008e28d802386f2008e0258023832a008e0c68023830e008e0688023862e008e0628023838e008e59f802380a6173a00bc00f002f00a400bcb27002f2c8c00bc50f002f1b7c00bc701002f04bc00bc1d9002f093c00bc0170047105c011c3df00470a3c011c28500471604011c7c100471dcc011c4990047146c011cb1f00470654011c18d00470344011c10d0047071c011cb2f00471474011c0c5004709ac011c2f900471944011c539004723fc011c72700d5005e5918017964e005e3808017849e005e36f801783b2005e09780178a1e005e00780178c26005e58f8017821a005e5978017967a005e2ae80178aca005e37f801784d6005e012801783ca005e3be8017802e008e011805f80be01de24c80778a3601de0ca8077831a01de0c38077815a01de2d98077818a01de3428077819601de5988077866a01de1968077928e01de59f80778a4201de022807791ee01de178806b8a460afa02fc57500bf098c02fc57700bf2c9402fc7f300bf1b1c02fc55500bf2cc402fc947057d005e0868017965e005e5918017964e005e12780178c26005e0148017802e017e123805f8932017e28d805f832a017e0c6805f830e017e056805f8b66017e06a805f818a017e065805f838e017e19a805f865a1a92029c11b00a71d8c0be40178052005e1318017819e005e592801780d2005e03880178d8e005e2aa8017963a005e00b8b30804b1574012c409004b1bfc012c50f004b2c9c012c02500a7146c029c5b300a71a14029c0cb00a7030c029cb3100a71714029c63500a7202c07d403b916e165a012c575004b0a1c1aa400f963e003e36f800f81be003e00780258e0200965918025901200962c08025850a00961478025882e0096014802585ce00963098025964e0096127802581120096012803b843e00ee5c1803b964a00ee3d8803b967a00ee29c803b8ca200ee10a803b809600ee5e0803b893200ee28d803b82fa00ee597803b832a00ee0c6803b81a200ee3f6803b82b600ee37d803b86ea0b0a012cb23004b0764012c3df004b1dcc012c581004b0a14012c417004b0b9c012c491004b14e417c4017884e0afa007c0df001f1b7c007c029001f2c8c007cb1f001f0b9c007c613001f2c9c007c701001f093c007c00f002f056400bc377002f111400bc5ef002f061400bc3f9002f2cc400bc07b002f0cd400bc023002f009400bc5fb002f005c01dc2210077014c01dc77d007700ec02fc51b00bf126402fc0ad00bf065402fc18700bf173c02fcb3d00bf1fb402fc3b100bf048c02fc48900bf0aac02fc75306ad00ee591803b805200ee593803b8c2600ee58f803b8dbe00ee06f803b8e0200ee007803b82b200ee173803b86ee00ee2f7803b966200ee012803b802e00ee110803b80a600ee3be803b843e00ee592803b8aaa00ee2fd803b804600ee1fc803b866a00ee39a803b830a00ee03d803b8aea00ee02f803b8b0600ee27e803b81e600ee06d803b80d200ee058803b963a00ee01d806b967a01ae133806b8d9601ae59f806b85da01ae022806b857e01ae36c806b829a1d22029c37700a70fe4029c73500a70764029c5c500a718d4029c35500a71134029c26100a70964029c57500a713f4029c2c500a7135c029c49900a706cc029c28100a7039c029c5330811009627d80258812009630a80258032009628b802581e600963ba8025846a073a00bc029002f2c9c00bc023002f056400bc377002f0fe400bc335002f061400bc07b002f111400bcb23002f093c00bc5fb002f) (ReplayFast.packedGroup 6 0x8401bc645006f242c01bc8ff006f23dc01bcb2f006f0cbc01bcb31006f283401bc7cd006f1b9401bc443006f202c01bc635006f070401bc7d9006f1f7c01bc2bf006f26f401bc619006f076c1624025964600961aa8025804a1c02013cb23004f008c013c029004f0014013c00f004f0de4013cab3004f18e4013c9d3004f009c01bca47006f00dc02ecb2500bb1e24380403783ca00de59180378a6200de597803785ce00de1bc8037957200de178803785d600de0248037963a00de277803788a600de5648037881600de57d80378a3a00de34f803786921c02013c379004f0084013c355004f1c04012c791004b1f64012c54308a5008e5918023806e008e5d38023967a008e011802583ae009626387008047003c011cb230047008c012c7890e01008e0148023806e008e58f8023804600961aa80258efa00961bc802586ee00965978025836a0096309802585ce00965928025804a009e00380279392009e36f802784be009e26a802783ca009e59780278e4e009e397802787ce009e39a8027916e0622012c037004b0ddc012ce9b004b391c012c029004b35f4012c36d004b0dcc012c0b3004b1a44012cb23004b2c7c012c023004b15dc012ccd3004b215c012c355004b1df4012cd4b004b0da4012c3c9004b180c012c379004b2e9c012cb2f004b06d4012c613004b003c012c053004b0094013ce0f004f37a4013c669004f19c4013cb25004f0524013cd3d004f354c013cd73004f0e84013cde1004f198c013c67b004f0d0c013c6c1004f2cf4013c05d004f04ec013cacb004f2b24013c2e7004f1274013cf75004f1c04013c791004f1e54013c793004f1f94013c33b004f0b14013cd65004f26fc013c73d004f35b4013ce93004f1764013cead004f3774013c65b004f19dc013c1dd004f3a3c013cea9004f3b24013c077004f4004013c06b004f2834013ca49004f2cc4013ced1004f373c013cfc7004f1884013cdd7004f009c03cc60b00f30c1403cc67500f33b0c03cc83100f319fc03cce8b00f31d2c03cc6ab00f33a9403cc6b100f33dec03ccebf00f30aec32e406b964601ae01b806b86f201ae1bb806b965e01ae014806b963e01ae0da806b85ce01ae007806b80a601ae02e806b804601ae1aa806b964a01ae380806b8efa01ae564806b8f2201ae162806b937e01ae3c9806b83ca01ae0a3806b959601ae03584d480ef079403bc77d00ef2c9403bc14700ef2c7c03bc02900ef2b9403bc64f00ef016403bc49100ef2cc403bc21300ef0b5c03bc5a9013901ae0f2806b8e4e01ae0bf806b80b201ae37f806b965e01ae10483fc80bb00dc02ecb2300bb184c02ec00f00bb014c02ecb3d00bb0174035c37900d72c8c035c37700d72c7c035c1b500d72cbc035cba700d70874035c22900d703c4035c1d700d72c94035c113099d0176011805d806e01761bc805d86e601761bb805d9646017658f805d836a0176007805d80a60176173805d967a01761aa805d83ca0176380805d8f2a01763c4805d8ca601760f2805d8efa0176592805d828e017658f805d80520176204805d95f60176327805d80b20176248805d96620176109805d85ae01764a3809c80b3071c02cc46702d5008e5918023801e008e01b8023963e008e02980238c26008e1bc802386ee008e0da8023965e008e5d380238aea008e3fd80238e2e008e02c802380462c7a029c21f048100960128b1e807b04d458e40378dbe00de0978037806e00f6506803d966200f61cd803d807a014e1fc80538e6a014e2f78053965e014e503805393fa014e380805383b2014e02e805383ca194a013cb2f004f0514013c3fd004f09dc013c6db004f027c013c5cb004f2c74013c731004d00e60e68039964a00e610f8039842e00e62a98039827e00e60298039833200e601c806b89ce01ae397806b823e0c4a02ec2c500bb26fc02ec27900bb0ff458f405382aa014e23880538332073201ec561167900de0078037964600de01b803d8f121c0201bc701006f2c8c01bc00f006f1e4c01bc037007b1df401ecb25007b087c01ec6df007b04bc01ec053007b184c01ec3f9007b0ffc01ec07b007b1cd401ec1e5007b00a401ecb1f007b124401ec05d007b2b2401ecacb007b2cf401ec4c1007b126c01ec3b1007b0eec01ec03d00d718e4035c44500d72cbc035c15900d71c6c035c14500d71cc4035c6db00d72c74035c2750c7500f610f803d828e00f6273803d85e200f60bf803d807a01ae03586fa80bb1b7c02ec12f00bb00dc02ec02900bb1df402ecb2500bb087c02ec05300bb2c7c02ec49100bb2c8c02ec00f00bb1e4c02ec1e500bb051c02ec61300bb0fe402ec3ff00bb01ec02ec73500bb102402ecafb00bb193c02ecb3100bb251c02ec93300bb0afc02ecb3d00bb126c02ec3bb00bb23dc02ec05d00ef139c03bc2f100ef05fc03bc48300ef00f403bc16b00d7018c09f405d8c720176222805d957a017611386da80a7158459e4037801e00de5918037806e014e59280538f121c0201bc053006f184c01bc3f9006f00dc02ecb31051900de10f8037805200de5918037801e00de0298037963e00de17380378c2600de1fc80378e6a00de3e9803787fe00de03d80378dbe00de03580378c4a00de01b805d80d20176033805d80c6017658e805d8dd601760bf805d827e))) (q (q (ReplayFast.packedGroup 6 0x157459e40b9964602e63d180b9964602e604880b9967602e659980b98efa02e639280b98c8e02e623680b081670064059c0b7106902c61ce80b187be02c600e8634815f087c057cb33015f2c7c057c21b01570244055cb3b01571df4055c39d01570f7c055c3db01570064055c0750157157459e407593a601d62c28075858201d2054cb27015307ac285409f93ae02aa04ecb27013b2cf404ec263013b0f8404ec7ed013b167c04ec1eb0a3502460028b32811304bc36f40798af20bc203bc71707d101ae4028ab880bb2c7c02ec57900bb012433c40598216016612881d680a700c4029cddf00a7198c029c67b00a70da4029cd7100a70e84029cddb00a7196c029c67700a70c2c029c01f00a719a4029c00b00a70774029ce9500a71a1c029c32300a7354c029cd6d00a71764029cdd700a7182c029c67500a720c4029ce9100a706ac029ceaf00a72114029c66d00a71904029c3590fe100a61bc80298bda192a007c2d5038d001658f8005800a003e007802985ce1c7a007c00f00530014014c3f70053003c014c10b00532c7c014c70100531b7c014c00f0053105c014c05d00530a3c014c02900a70b9c029c65300a70a14029c00500a70f6c029c05300b3124402cc64b1209014e20b80538e3a014e5918053963e014e380805385ce014e10f805380a601665928059964e01662aa80598f62016659e80598c3601663288059842a016602580598c1a016628f80598db2016637f805981a201660ad805880bb2c8c02ec00f00bb0a3c02ecb1f00bb0b9c02ec65300bb105c02ec00500bb1df402ec72500bb1c8c02ec64700bb180402ec64b00bb186c02ec6ff00bb06ec306400f800a003e007805d8dbe0176097805d8e3e2c7a013c13102ed003e014800f80ba003e002800f801e009e013806b8ac62cf2013c775004f0b9c013c653004f1c74013c74f004f009c035c5670dfd009e03b853e801f0174007c775001f2c7c007c2e7001f1c04007c653001f0014007c00f004f0884013c1d7004f15d4013c835004f1244013c64b004f186c013c8fb004f23cc013c1bb004f0afc013c449004f120457d400f9646003e014800f80ba003e380800f801e009e3ba802785ce009e32980278dbe009e00280278e3a009e2ba802780d6009e03b80278dfe009e57d80278c9e009e27d80278fb2009e59880278932009e59380279172009e0ca8027849e009e0c680278ae2009e238802781aa009e0e3802788ce009e3978027964a009e3d88027804e01e602f8b2e80ef2c7c03bc70100ef0b9c03bc77500ef24bc03bc93b00ef24fc03bc3ef00ef2cc403bc0d500ef193c03bc0e500ef071c03bc40900ef1f6403bcb2700ef213403bc2d500ef2c9403bc5550ef501ae02e806b8e3a01ae2ba806b87b601ae014806b801e01ae3ba806b85ce01ae329806b800a01ae29f806b82b201ae37f806b95f601ae222806b8c9e01ae27d806b8fb201ae598806b964e01ae45c806b804e01ae592806b8e4e0e5a013c445004f1c74013c775004f1ec4013c61b004f012c013c02700d705f4035cb1d00d7056c035c06900d7015c3b8400f8efa003e3a7800f801e20d202ec00500bb1af458f403985fe0fc201bcb27006f04b401bc82f0041009e2c880278b261b5a012c2d9004b124432540238ee6008e3fe8354804304bc122400f8aea075a002c029000b35f4002cb23000b3dd4002c00f000b0014010c41700431604010c8090043042c010cb1f00431fec010cd4b0043391c010cb3d004304ec010cb25004337a4010c3df00430a3c010c49d00430524010c2af00430f24010c2e700430084011c7c100470434011ce9d004702a4011c8ff004704cc011c69100471c04011c79100471e4c011c7d900471f6c011c7d500470afc011ce0f00473594011cd7100470e84011cde10047198c011c67b00470d0c011c05d0047373c011c023004b376c1084023855e008e1e480238c06008e33480238ce2008e36080239fd6008e80080238816008e3e680238b46008e3648023940e008e52380239da2008e1168023926e008e19d80239f8e008e55d80239d6e008e66980238d62008e4218384804300a4010cb2300430014010c80900432c7c010c00f00431604010c28f00430b9c010c7fb00432c94010cb3d004315d4010c10900430414010cb7300431c5c010c05300431584010c14700430084011c37900471c04011c35300471f64011c90b00472cbc011c44500470c5c011c4e7004704fc011c0cd0047018c011c05900471f3401c40219646008658f802180a60086173802187be008620b80218922192a002c029000b008c002c00500430084012c5651679008658f8021804a0086010802783ca009e0138037964600de0118037801e00de0148037921600de47f803791ee00de1738037965e00de38080378f2200de3c98037857e00de3678037806e0176327805d8ca601760a78b30806f1f3401bcb31006f1a1459e4025804600965918025804200965598025948e009631c8025957200960f2802580520096007802585ce009638080258f220096229802595920096205802595f60096327802586922cc2010c0270043008c010c02900430014010c00f00430084012c355004b0f6c012cb3d004b032c012c025006f2c7c01bc735006f00a401bc023006f001401bc00f006f) (ReplayFast.packedGroup 6 0x1ce6ef80738cfa01ce33380738cf601ce0058073868601ce36080739d9e01ce5988073963e01ce42b80739a7a01ce6a98073855201ce15c8073814201ce29c80738ca201ce0d1807391ee01ce7418073826601ca03ec42f00fb161c03ec21f00fb0d4c3804071803a01c60978071812201c659d8071963e01c620b80718d5e01c600c807180e201f204bccab012f2c7c04bc60b012f12fc04bcde9012f0dbc04bc5e5012f20f430240418122010659d8041963e01063578041882e0106137804181e2010604d80418082025e1ad8097812e026604c849480f7061403dc0f100f703b403dc1d100f71dc403dc0ad00f702d403dc33500f701ec057c187015f10f42e740a9809202a60c6808a80fb2c9c03ecb3b00fb0e7403ecb3d00fb157403ec6b300fb098c03ec52d00fb046403ec7c500fb11b403ec46b00fb02a403ec1e900fb2cc403ec38b00fb0b0c03ec03b00fb12a403ecb2f00fb0fa403ec26d00fb031403ec5c700fb203403ec07d015f11d4057c335015f1714057c09b015f0794057c0ef0b9d01c60488071967601c603880af8aba2cf2038cb3d00e32c7c038cb2300e30074038cd4b00e30524038c02900e31abc038ccd300e3215c038cd3d00e3354c038c09100e32cec038c39d00e304bc038c01900e301c4057c417015f1534057c585015f11ac057cb31015f1c04057c1d9015f02ac057cd7d015f0abc057c3c9015f35cc057c3a1015f3784057c603015f373c057cddb015f199c057c3c1015f1e24057cde9015f196c057c3bf015f002c057c10d015f2cbc057c185015f3a74057c119015f1184057c587015f3b3c057c46d015f3fac057cfc7015f1aa4057c6bb015f3dd4057ccab015f400c057c49d015f0ec4057c3ab015f01d4057cb1d015f00cc057c19d015f0cec057cd6d015f1764057cdd7015f182c057c3b9015f0c2c057c6c1015f02bc058ce470163008c058c0b1017b383c05ec0bb017b1fac05ec7e7017b1f6c05ec263017b0d5405ec2ef017b02f4065c2d10197136c065c82b01971ac4065c6c9027502f664a80bd992e02f60fd80bd8c8a02f631680bd8a5202f616584528163391c058c49d01632c8c058c09101632cec058c70101631e24058cde9016311ac058cecf01631184058cfc7016335f4058cf750163400c058c67501630c24058c2a901631ac4058c6c9027502be0f08168815719b4055c293015701442294075812201d659d807580d201d6398826e80e32cec038c56700e3087c038c3a300e314b4038c11900e31184038c4b900e31324038c58700e31c04038c72f00e30a0c1a84029995600a658f80298d2200a605e80298bae00a641685e8803b2ccc00ec6df003b024400ecb3b003b0074014c55d1679007600e8029812200a659d8029964600a63748029825e00a63278029805201d2023c5bd008f1724023cb1d008f2cbc023c04d068100a6014804796461e8a014c09100532cec014c56700531df4014c01d00530e74014cb2300532c7c014c12f00531ba4014c6eb0053193c014cb1d00531db4014c071005311ac014c4850053120c014c1c900531614014c019005300a4023c3db008f0a0c023c701008f0a24023401d803a2cca039c03100e7180c039c66900e719c4039cddf00e7198c039c67b00e70d0c039c6c100e71a44039c85700e701cc055cd7101570e84055cddb0157196c055c67701570774055ce9501573ab4055c001015734f4055cecf01572cc4055ccab01572c7c055ce8f01573aa4055cec901571884055c52b01571734055cea501573dec055ce8b01571aac055c831015719fc055c67501573b0c055c60b01570a4c055cdd7015715ec055c5d901570b44055cd6d0157136c6aa401d815e007658f801d803a02ae03a80ab852202aa03ac1e500eb2c7c03ac3df00eb024403acb3b00eb0e7403ac075016300643ba401d964600763d1801d8122007659d801d8ace0076057801d83ca0076598801d873a007658f801d8196007600e80b18f3a02c601480b1819a02c606880b18f7202c604880b1967602c605889d281a30244068cb3b01a32c8c068c70101a3120c068c48501a31bac068cb1d01a31444068c611008f01a4023c091008f2cec023c567008f0e74023cb23008f0f7c023c0b3008f20d4023c3ff008f0374023cb25008f033c023c537008f034c023c0470fed033e2508430819b02bc066c091019b2cec066c567019b0794066cb31019b0e74066c9d3019b1174066c46d01610076048801d967600762b3801d966200761ce801d963e007620b801d8032007600e80cd8f7211f2065c16d015f2ccc057c0cb015f02bc066cb1f019b0244066cb3b019b1df4066c39d019b0f7c066c0cd019f15ac05540cd8efa033659d80cd80ea033600c80cd8e220f6a065cb3101972c8c065c7a301970244065cb3b01971df4065cb230197191c065c46d0197274c05840c3964e030e27680c3873a030e3cf80c38b36030e3d080f0817f2c8c05fc7ed0a3d02e67e380b99eea02e659780b99d3a02e615b80b99d5202e674580b99d8602e675280b98cfe02e675f80b9907e02e622380b99ef602e61e380b9967a02e635880b9893a02e636480b98d5a1a2a057c0af01732c9405ccb310173024405ccb3b01730e7405ccb1f01732ccc05cc77d017302e405fc3df017f02cc05fc075017f)) (q (ReplayFast.packedGroup 6 0xfc020c075008306e4020403f825e00fe7ba803f964600fe03d803f80d200fe031803f80ce00fe09b803f963a00fe053803f8df200fe253863a805f2c8c017cb1f005f0044017cb25005f0244017cb3b005f0e74017cb3d005f1574017c019005f14b4017c813005f2c9c017c585005f1abc017c417005f1214017c02f007f0ddc01fc80d007f1e7c01fc0c3007f010c20d402f812200be59d802f967a00be2ae802f873a00be58f802f803200be2c2802f88d600be598802f8a5a00be20b802f899600be21b802f898200be3cf802f80ea2c72014cb1d005306342f1401180e200463ba80118122004659d801180fa00461ce8011802200a608c80298aba2cf2008c07d002301c4008c12f00230074008c09100232cec008c39d00232c7c008cb3d00231574008c52d00231614008c4610023161c008c08100230434008cb2f00230044014cb270053098c014c1e900530b0c014c08b005312a4014c04f00530114014c26d00530fa4014c473005311d4014cb3f0053018c014c19303a1004600e80118122004659d801180fa00461ce8011967a00462ae80118b0a00462308011825e004658f801196460046296801180e200462c38011810200460868011965e00463d68011843600467238011a006004609d80119fd6004636480118132004624e80118c9e004659880119f8e00460148011829200466a580119eea004601180118c3a00461ed80118e02004638e80119bd200463c080118f2600463ed80118fae00463ea80118ffe004670780119aca0046017801185da00460418011802200fe37c803f8e9a00fe358803f80e600fe669803f88561d42017c01d005f0244017cb3b005f01f4017c39d005f2cf4017c55d005f1614017c461005f04bc017cb1f005f2c8c017c52d005f01c4017c587005f0204017c10d005f2cbc017c7ad005f086c017ce47005f1c74017c701005f1f6c017ce0f005f1874017cde9005f373c017cd7d005f352c017c149005f0abc017c7d5005f3594017cd71005f0e84017cddb005f196c017c677005f0774017ce9d005f0f24017cddf005f180c017c663005f0f04017c671005f19ec017c343005f1b04017c0a7005f193c017cb31005f1e4c017c0ab005f1e54017c661005f0f6c017d003005f04ec017cfeb005f1b24017c49d005f3b3c017cfc7005f00a4017cf75005f32ac017c02f007f1ac401fc2a9007f354c01fcd3d007f1a6c01fcc95007f12ec01fc1fb007f0eac1f0402f812200be59d802f873a00be59e802f8aba00be2c2802f88c200be2c3802f964600be7de802f867600be521802f806600be29e802f963a00be1f0802f841e00be034802f8bc600be2cf802f807e00ba040cb2301030244040cb3b01032cf4040c55d0103087c040c49b01031214040c09d01031c04040c66106a501f6048807d967601f603e808188ce0206003808180e202066be8081803a02066a58081829202061578081879202063018081805202060978081873a02067ba80819646020658f8081995602068018081967a020609d80818aba020624e808189da0206275808188ba020659380819c1e02062418081822a020624680818f8202066e780819fd6020631f80818e0202066ef80818d92020634d808183b202063c480818f26020633e80818eea02063308081821a020669e8081867602066f480818c9e02060ef808185e2020674e80819aa6020633180819662020676780818af202066b980818cf60206055808191fe02061d080818016020609980819bb6020616880818cb6020633b80818616020636080819f8e020635880818102024e0858544810335f4040c2af010335cc040c3a10103376c040c65b0103391c040c71d010320ac040c7d70103136c040c7c719a500460408011963a0046034801180920046398801080fb024403ecb3b00fb01f4049cb27012713b459e407d812201f659d807d80fa024e2768b3c80fb383c03ec09100fb2cec03ec12f00fb2c8c03ecb1f00fb007403ec07100fb1dd403ec64f00fb3b3c03ecb3100fb10bc03ec58700fb352c03ec39d00fb400c03ecb3d00fb04ec03ec66100fb01f4049cfeb01271b24049c09901270434049cb2f0127029c049c7ad01271c04049c21b01271e24049c79301271c74049cde9012702ac049c7d701271f54049ccbb01273594049c09b0127334c049c42b01271a64049c06f012717dc049c1d101272c74049c02f0127024c04ac0e1012b0254406409b9d3a026e10d809b9c8e026e6be809b8292026e157809b8792026e6e7809b9bbe026e331809b8cf6026e1a1809b9ae2026e1d0809b9bb6026e32d809b8cee026e0ee809b9d2a026e756809b9d8e026e310809b8c06026e33e809b8ce2026e360809b965e026e24e809b9eea026e655809b83f2026e6a9809b9ada026e154809b8bb2026e6eb809b8c16026e33a809b9062026e748809b9d52026e3de809b9d86026e320809b8cfe026e304809b8d56026e1b7809b9ef6026e302809b8c7a026e26d809b9ef2026e259809b8d5a026e41f809b9d7e026e752809b9d16026e15b809b8586026e00a809b8df2026e3a6809b9f8e1ac204ccb1f013323dc04cc65101330ce404cc22b156901ce6e780739afa01ce15780739ae201ce1d080739bb601ce32d80738cee01ce0ee80739d3a01ce1e480738c06) (ReplayFast.packedGroup 6 0xbc4011cb2f004704ac011cb1d004716ec011c02300632c9c018c4ed1679008e59880238256008e58e80238066008e3a380238cae008e17f80239172008e59280238b0e008e35e8023804600c619e80318e3a00c60108031967a00c616280318aea00c61948031837600c63ca8031895200c62bf8031841e00c62d780318c66216a017c029005f2c7c017c009005f0244017c6bd005f181c017c775005f2c94017cb1f005f2c8c017c009005f2414017c665005f0e5c017c04b005f10b4178400b8122002e59d800b8e8e002e592800b8052002e10f800b963e002e004800b872e002e025800b8d7a002e048800b9676002e599800b805e002e303800b801600c62338031965e00c62c38031888a05ea017c21f005f1324017c483005f161c0bd4029966600a658f8029801200a64828029812200a659d802993a600a6017802980522aca017c77d005f02cc58f4029963e00a60488029967600a600480298d7a00a61ce8029964600a64828029805200be303802f884600be266802f897200be0178031967a00c6592803189d600c612b8031814600c629b8700805f1df4017cb1f005f10d4004402993a600a63be8029801200a604880298a1a2cea012c483004b13a4012c4ed004b161c012cb27004b0d4c380401d85261ef200cc65707e5002600486de80232c7c008c90b00230b6403c400b8122002e59d800b963e002e485800b804a1e1a004cb3300130024005c77700172c8c005c6f300172c74005c09100172cec005cb1f00172cf4005c55d00170044005c3df00170064005c1e1001705a4005cb250017002c00ec1b7003b204c00ec701003b2c9c00ec24f0ebd00663bb801987be00660488019967600660348019873a00661ed801984de0212008cb2300230024008c6f300232c74008c06900231d6c008c77700231b8c008c6f500232c7c008cb3d00232c8c008c01100332c9400cc81300332c9c00cc141008100461ef80118122004659d80118aba00461ce80118936004610e801186aa00461ed801188be00462ba80118032004607680118a5217fa004cb3300130044004cb2500130244004cb3b0013002400ec467003b2cf4005c09100172c8c005c6b30017204c59340099956002658f80098022002659280098bca00262eb80099bce00266be8009803a00266a580098122002659d8009873a00267ba8009a006002659e8009827600262ae8009893a00260178009807e002659380099c22002605d8009832e00263e2800985a200260188009897a00261ae80098c0600267e38009855e002669e80098cd200266e780099ae200266a980099bbe00261d080099ada002633180099bb600262ec80098cf6002632d80099bae002600580098cee002630580098616002633a80098612002674a80098d0e002601480099fd6002608680098d92002674e80099d5a002602180098aea002612880098aee0026723800980121c62021cb1f00872c8c021c09100872cec021c39d00872cf4021c55d008700fc021cb27008713b4021c02900870434021cb2f00871f14021c02f008704bc021c01d00871dd4021c043008b391c022c10b008b0614022c701008b0eec022c3b7008b093c022c499008b07c4022c247008b142c022c187008b0314022c5c7008b0cd42e740438022010e59280439bce010e59e8043807e010e01480438122010e58f80439646010e59d8043873a010e2ae8043964e010e08680439d3a010e70880439afa010e0cb80438062010e6e780439bbe010e33180438cf6010e00e80439a96010e3e28043897a010e15780439ae2010e1d080439bb6010e32d80438cee010e18580438c06010e33480438016010e65580438bca010e2eb80438176010e168804386ba010e69e80439aa6010e6b680438bb2010e6eb80438c16010e33a80438612010e74a80438d0e010e75680438002010e359804388d6010e76780439662010e41880439d22010e75480439d92010e31080428013334c004c5730011010e08680439fd6010e5938043a006010e59d80438aaa010e380804383b2010e127804383e2010e055804389ee010e24980b8805300fc014c01100532c9c014c09100532cec014cb3d00531574014cb25005300bc014c05900530104014c5750e3900265938009832e00266be80099646002600480298d6200a637c80298052124a020c09100832cec020c39d00832cf4020c55d00832c9c020c4ed008314b4020c485008302fc380403f802200fe592803f9646204a017cb3d005f1274017c091005f2cec017c55d005f04ec017ccab005f2c7c017c011005f2c94017c5e5005f175c017cde7005f35f4017c01d005f352c017c39d005f2c8c017d003005f105c017c6af005f0064017ccd3005f14b4017c585005f215c017cfc7005f11ac017c461005f0da4017cdcf005f2cc4017cecf005f12f4017c3c9005f007c017cddf005f34f4017c663005f354c017c3c1005f35cc017c3a1005f376c017c65b005f0efc017c00b005f204c017cb27005f3844017c0bb005f065c017c677005f0b44017cd6d005f0c2c017c4db005f1764017c605005f375c017c36f005f025c017c609005f19d4017c309005f0c1c017ce95005f1a1c017c02f007f3fac01fc10d007f140c01fc6c9007f2cbc01fc185007f0ec401fc3bb007f0edc01fc3ab007f)))) (q (q (q (ReplayFast.packedGroup 6 0x6649b8019967600663e78019862a006601180199642006615680198006006615f8019926e006659d8019827600665928019965200662d3801999a200667238019964600666e78019803200967f5802589360096222802589ce00960128041808201560b78054815b2cc4056c32f015b0a8c056c0a1015b059c056c46d015b11ac056c469015b1eb4056c331015b0084056c2bf015b1e4c59140ab804602ae59080ab8c3a02ae59280ab966202ae19780ab8b4e02ae66880ab9c8e02ae24e80ab843e02ae38e80ab8eea02ae59180ab9b9e02ae58f80ab995602ae7f580ab91ee02ae48580ab91fe02ae06180ab827602ae35f80ab9d3a02ae00c80ab814202ae40380ab8fb210a200ccde900331a4400cc8570033352c00cc36900330f2400ccb250033052400ccd3d0033354c00ccd7300330e8400ccde10033198c00ccddb0033196c00cc3bf00330d0c00cc0ab0033077400cc02f0033180c00cc3c100333b4400ccb3100333dd400cc2ad003318fc00cc00300330b4400cc0ad00330afc00cc4db0033176400cc937003308c400cc22d0033375c00cd0030033201c00cceb70033182c00cc6c900330c4400cc01901973b1c065c82301971884065c83101973a44065cea901973b0c065c67f01971aac065cf7b019718f4065cf7901971ab4065c83f01973afc065cea501973a2c065ce8101970b7c065c2dd01970bc440f40c391ee030e47f8388817f1f3c05fc06f017f17d40e340bd97222cf205dccbb017711fc65c40b9883a02e6090817e816b2c9c05ac4f9016b03e428d40b19296168a057c94b012d02b62eb80ad90ae02b669e80ad9aa602b66b680ad8b1202b60cb80ad89b602b63418b26815719dc055c3b90157383c055c60b0157065c42940a79d26029e74580a79d5a0c6a050cb3101430e4c050c32f01430a8c188409d9d560276754809d8ede3a2a04dc7090b0902660368518812f24dc15f400b88da002e599800b8876002e220800b8586002e171800b8ade002e0f0800a812b17dc3a14093964e024e7088093832e1d8203dcb3100f70cbc03d408b856a2ad2042c1f3010b09cc1b14083832a020e0c68083963e020e2e180838a72020e258808380be020e025808386f2020e5978083865e020e062808382fa020e24f808385e6020e0af8083854a0fc2040c39909c501f62788b2680f72cc403dc399056501de59d80778ace01de2ba807780ee163203cc561167901de1ca8077871a01de59e80778b3e01de1d982bc80eb1df459940738c7201ce2ee807383ea18d2038cb1f00e30024038cb2100e31abc34640698a7201a63258069840e01a610681b080cf2c84033c94b0d19018e106871480b3161c02cc41d00b3060c1f4404f9642013e2fb868c808b01bc0e6404386b2010e0a48b24808315d403b403f82e200fe0a982c280632cec018c09100631d4c590402f9d2a16d2014c6af0f3500165918005800a01fa011c0091651006633884b480231e24008cb250023095c1a940098122002659d8009801200462ae8b3c801710ec005c4410031002658f80098012002e048800b920a002e00580118022008e332802880232ccc008c02300232c7c008c00900231af4008c90500231944008c39700230044017c04b005f00c4017cb25005f00bc01fc7c9007f1ec4380402f964600be048802f967600be58f802f801200be35e802f801600be011802f873a00be2c2802f823200be008802f872e00be025802f806200be592802f902600be593802f920a00be1f5802f894a00be236802f83c200be235802f966200be45c802f90b600be11b802f931200be58e802f80d200be095802e8063086c1cf40238016008e0048023963e008e48280238122008e01180318cca00a2011cb3300470244011cb3b00470024011cb1f0047008c018cb2500631934018cb2700631af4018c90500630fac018c4a50063002c018c65100630e5c018c39d00631374018c58500630464018c46d006311ac018c01100632cc4018c8b90063216c018c04b006308dc018c98900632c74018c069006304ac018c02f00631e94018c57500631f0c018c04108ed00be0e8802f82fa00be3b8802f82ba00be20e802f967a00be1de85588047002c011c00900472c7c011c90500470244011c023005f1994014cb3b00530e7422840239646008e58f80238012008e1cb8023804600a602580298d7a00a621680298eea0bc2011cb3300230024008c00b00230244008cb3b00230e74008c77d0023274c008c50d0b09002e048800b9676002e0058011964600464098011964e00462768b3c8017008c005c02900172c94005c00b0023086c008c00900230e5c008c04b002300bc008c1e10023058c008cb250023040c008c58700232c7c008c90500231af4008c011030100be025802f82c600be10d802f83c200be0bb802f82f200be08e8586804700a4011cb250047002c011c21b00470244011cb1f00470024011c3970047012c011c9050047181c011c665073d002e58f800b8012002e35e800b8eea002a008c2d90831002e004800b963e002e482800b801600460148011805e004600880238c722aca008c09100232cec008c46b00232c8c008cb1f00230024008cb250023119c008c46d00232ccc008c3970023012c008c6bd00232414008c6510023063c008c0110047) (ReplayFast.packedGroup 6 0x460528011967a00462b1801189da00460ad80118442004600880af8f522c8a052cb3d014b158c052c0a5015f088401a40a58442029659d80a5967a02962b180a5892e029627680a587c202961e880a5882e029659e80a5892e02962b180a59676029627680a587d202960ab80a5824202961f080a58e02029659180a58dbe029624c80a5825e029605280af8a9e02be31180af81a62c72052c1e10171028e24e80a39eea0e1a04bcb3b012f037c37f408d825e023602f808d8a7202360518b2e80ff086c03fc69516490156192805589b60156302805586de0156304805480b70384599403583c20a82016cb29005b078414e401384162aca001cb1f00071f04001c10d00072c84001cb3b0007000c009c7d700271f64009c79300271a4c009c0b1012d000e59380039642000e3a980039662000e59d8003965e000e074800383ce000e58f800383de000e0f28003964a000e59e800385f2000e32880038a72000e1bc80038c2e000e48280038096000e3938003815e000e03780038b22000e31c80038006004e0de8013963a004e19780138a7a004e3498013854e004e03f8013841e004e1d28013805a004e17d80138632004e10a8013802600d606b8035880200d605a8035806a016e28d805b80b60236063808d811a0292057cb3b015f185c057c0af01f7164407dc07f1639032658f80c9894a032207ac083164d032e30b87008153162c2cf40618b0e018659280618aea018605b806180c203ea051c04b01e900665948019804a006638e80198e020066591801980322cf2050c06f014302fc050c1d10143071c050cb1d0143119c05440199652006600480199642006658f801989da0066593801988be00660f28019804a00663eb801989ca00665988019977200662358019966600663be80198d2600661d280198aa20066037801981d200663fd8019964a00662ba801989d200662758019814200662838019865e006658e80198196006615280198b0e0066051801981fa00660818019920a0062081c7fb02072c94081c57502070b1c081c4a902070f4c081c6570671028e59280a385d2028e17580a386f2028e17880a38146040e32b81038952083a07ecb2501fb0fe407ec40501fb241407ec5350e6503de079829a81d31e5411c408b963e022e3d5808b91fe022e07b8b30810b1944042c08b010b2ad4042c22b0109039e27280e7838a039e0de80e78fae039e07480e785ee039a07dc58701f70b0c07dcb2501f702dc0ad40f983ea1de207bc00901ef2c7c07bc02501ef23dc1af40f384ae03ce12880f281c3038407bc0911651010e126804384aa010a04ece91013903d639180f584421d9a079cb2501e72c9c40040b181622cea078c813164503be056845e81d3097440d40e7964a039e59380e783da0d8200bc221002d01fe507807e8103020459d40b981fa02e201dc03b166501a6340806881cb2e0414c40df96460136002804d81be01364a6804d966201364a5804d926e01361d2804d81c20136072804d882e013636f804d88520136097804d81d20136597804d865e0136073804d8d9a013602682be81db107c14e40e78ca2039e07680e78376039a026c379009b2cbc026cb31009b1b7c026c429009b0ccc026c12f009b185c026c1bb009b1e4c026cb25009b01bc026c539009b2c9c026c591009b2c74026c2a7009b141c026c04d01df059c077c2f301df0bec077c10301df050c077c7ad01df0d2c08b40ed963e03b632880ed8c9603b60dd80ed8ed203b615f80ed963a03b611580ed90b21b42074c41701d32744074c73b01d3017c074c3451579039600280e581ca03a659380e9883e0a82073c7c1057d039600280e58542039636980e590262c92070c09101c30374070c00501c3042c070c1e10529037e59080df8216037e59080df81ba037e04880df800a037e0f0829481bb159459e40db8dbe036e0ec8700800b088400240d58872035621f83f080ff11b403fca0d00fd02be20480af815e1bfa069c3d505f902be103865880ff04d45984005963e00160698005800a01fe590807f970201fe10d807f964a01fe36f807f8aaa01fe380807f8d8e01fe281807f83b201fe066807f815e01fe590807f964601fe380807f80fe035635780d580d6035647f80d4819b27f4066400581a600165c0800481b324dc06ac69301ab2bec06ac1bd0475034e13e80d3882e034e10d80d3964a034e59180d38252034e36380d38216034e59080d38e02034e03580d38a3e034e47f80d388fe034e00b80d3926e1a4a00bc21b002f2c9400bc017163d0346294802a819b281c16240bd965202f614a80bd817a0a7a00ecb31003b3b3c00e40a7813a029e42280a7814e033632080cd8c1203361b780cd8c0a03366b280cd9ac603360cd80cd83160b3a065c5510197139434b40c38096030e31c80c38e5205da056c777166502ae38280ab821e02ae38980ab8f1e02ae2ba877e80ab190402ac32100ab169c7084041964201062fe8784804b2c7c012c0090b49006603780198046006659080198bee00662fa80199afa006605580198c3a0066592801996620066197801986f2006624e8019963e0066655801991ee0066485801991fe006606180198e3a006633080198eea006635f80199d3a00662018019876200660568019855a00660018019857e)) (q (ReplayFast.packedGroup 6 0x244050c03d01432ca4050c2210143137c59e403d804600f6591803d847a00f6124803d800600f636f803d967600f631d803d8dea00f6235803c8123008c048c1e50123078422f408d965e02364e6808d956602364858b1e80f7012c03dcb2f00f720e403dc07b011b2734046c3e7011b22dc599408392162c7a03dcb1f1215016e0048cd080472c84004cb3d0013008c004c05b00132cec004c55f0013002403dc10b00f703cc03dc0e501ed01e637686de80d306542d0406784a2019e276851e807311b401cc1ad007300e42d0404787e2162a01fc0a907c100c6598803188d601ea014c7ef06fd005e0778b2880272ca4009c2510027157c14e400f80ae0afa001c00f0007000c009c45f00270784009c0dd01bd003e00780138006004e22f801383c2004e3cc80138aea004e35780138122004e06e8013800a004e0098017964e005e346801780de005e59180178dbe005e0578017825e005e0ef80178eb2005e07480178dee005e0e880178dfe005e23380178a2e00fa009c6af0027000c009c79900270244009c69300271f5c380400f8006003e22f800f83c2003e3cc800f8aea003e048800f8ff6003e593800f967a003e591800f8dbe003e380800f825e003e00780138dee004e10a80138932004e0c680138026005e3a080178dfe005e57d801783be005e3ac80178abe005e23580178be2005e00280179662005e17f8017802e00a62938029850200a64e9802a80272c8c009c00300271e64009c57500271fec009c45f00272c9c009c70100271abc009cb3d00270784009c6df002704bc009c00f00271bdc009c21500271264009c7b100271554009c9370027252c009c94d00270afc009cb3100271b1c009c05f002714e4009c08300272cbc009c5ed00270354023400f8006003e3cc800f8e02003e3d8800f8aaa003e36f800f88be003e357800f83c2003e048800f80de003e033800f8e82003e49b800f857e003e04686c680070794001c0ad00071df4001c1e70007000c007c029001f0e94007c937001f252c007c94d001f2cc4007c013001f003c018c10d00632cbc018c2ef00630cbc018c189006300c4034cb2500d31b1c034c333057d00c65988031909e00c626987ac801f00c4007cb27001f003c034c8011649003e014800f8026003e4a6800f9662003e3be800f83ce003e056800f83ca003e00780698d5e01a60148069806201a6593806980f201a60098069929a01a65988069800601a60f38069815a01a60f28069888201a659180698e0201a603480a1967a028633080a18fc20d4a034c49b1679015e2a68b228063004c018c0290063252c018c9370063000c018c77d0063079c018c0ad00630794018c057006301a4018cb250063051c018c03101431104050c3f103a101a62e1806980d2028622280a1965e02862aa814480d3079c034c6af00d305dc034c04b0a71015e00980578052015e4a58057926e015e00180578efa015e0f3805783ca015e357805780ae01a659280698b8601a603480a182ee0286025857c80d302b4034c1e500d310ec034c44100d30fc40e840578026015e00180578efa015e0f38057815a015e0f28057828e015e01880578882015e1f881d08063004c018c02900632534018cb3100631df4018c1e7006302b4018c1e5001d004e0148013929a004e59880139296004e001801383ca004e35780138122004e03780138aa2004e034801380da004e58e801383ce004e35780138ed2004e0618013802600c631887008053079c014c0ad00530794014c057005300c4014c6ff00532cc4014c46d005300a40e340578006015e3be805783ce015e056805783ca005e35780178122005e3a0801780de005e05f8017804e005e58e805c80071df4001c1e7000702b4001c1e500071abc001c09100072c8c001c6df0007036c001c701000703a4001c0570007086c001c21f00071c74001c10d000715d4001cb2f0007000c00bc01701431d04050c69301431f5c050cb27014301f40504017929a005e00b8b3080af2c9402bc55500af1c0402bc0db00af1abc02bc09100af015c05ac7c1016b140c05ac06b016b23fc05ac0c9016b033406c40578efa015e592805781e2015e380805783ce015e0f280578d5e015e2c180579706015e3d8805780be015e29c8057967a015e59780578096015e0be80579646015e2c180578aea015e380805781d2015e35780578122015e00b80579662015e4a680578062015e02780578ab6015e03e805780c2015e02b8b1c802f1df400bcb23002f1c0400bc0db002f1b7c00bc1e7002f02b400bc1e5002f1abc00bc091002f178400bc0b5002f24dc00bc94b002f005c05cc71d017315d405cc0b9018f1544063c06f018f077c063c6f7018f11ac063c409018f000c063c7d9018f03d459240b9837a02e63eb80b9857e02e659380b9810602e659280b9843e1f02001cb2300072df4001c21f00071ed400140b58dbe02d60f380b583ca02d635780b5812202d63a080b58c4e02d60ef80b58dee02d623586fe80e314bc038c3a500e3073c038c1c700e30894038c06f00e302d4038c071053102d603780b5874a02d620b80b581c61a3201fcb3d007f2c9401fc18d007f0fc401fc03f016b12a41f440b182ee02c60a88180814b354c052cd55014b352c052c5df09b5004659d80119646) (ReplayFast.packedGroup 6 0x9e0108027825a009e074802780fa0182012c023004b0794012c1e108bd004600480118056004658f8011804a004647b801181960046008802783c2009e0ef86de80230024008c023002311ac008cb31002300ac008cb2300230044013c28b004f086c013c08b004f2c94013cb1f004f0094013c4a5004f2c9c013c8ff004f1394013c47f004f1c04013c06716790046012801180460046004801188d60046598801188c2004623380118022009e01580279646009e023802783c2009e2b58027804e00d60378035837e00d60d980358d1a00d632480358f5a00d61038035926a00d609e8035964a00d601a804984320126055804980c20126407870a804f0024013c1e1004f0044013c02b004f011c013c46b004f2cc4013c56b004f0194013c063004f1a34013c207004f00d4013c049004f2c74013c5c1004f009c0f3406596660196230806588ce01960238065802201960f08065838601963e480658c9201963d680658f060182024c009009300ac024c01100932c8c024c04700930784024c46b00932cc4024c06300931a34024c20700932ccc024c4610093119c024c04900cb04ac032c02700cb123c032c7ad00cb1f24032c13d00cb086403040638046018e3e78063812a018e2fe8063963a018e0248026808f2cbc023c02b008f242c58f4039801200e629c8039841a00e638a8039840e1a3201ac00900c500ae004802b804600ae599802b802200ae0f0802b963e00ae012802b805600d60f38035800600d6023803582ee00d601c80358c7200d65928035956600d624380358c9600d632880358ed200d601a80658c5e019630f8065963a0196346806588560196598806588d6019604c806581660202023c025008f012c3254039801200e60118039966600e658f8039800600e6008803983ce00e60158039804a00e60f08039891e00e6058803982ee00e609c80398c7200e62f88039956600e62b4803988e200e632580398ca200e601a80398d1a00e61d280398b0a1d1a01ac023006b06bc01ac06f006b063c01ac04b006b2ccc01ac0c3006b05dc01ac027006b02b401ac509006b1d7401ac5eb006b177401ac635006b075407c402b804a00ae110802b843600ae592802b80d602ba008c01100571df45994011804a004641a8011904a004659180118dbe0046008802b83c200ae097802b8dd600ae374802b8dc200ae0ef802b963a00ae0e3802b80da00ae598802b963e00ae004802b804600ae413802b8e8200ae075802b929a00ae2b5802b8b0a00ae380802b816600ae39c80e680232c7c008c023002311ac008cb3100231abc008c02b002316dc008c011006b002401ac023006b139401ac66b063d004600480118046004601580118b6e00460088035966600d63be80358d5e00d641a80358bb600d604f8035965e00d62358035966200d62308035818a00d627280358a7200d618f80358c5200d6337803585ca2c92015c0090057008c015c011005718e4015cb3300571df4015c6af005720d4015c5db005711ac015cb31005700ac01ac1f3006b00d401cc46d00731ad401cc073007300e4023c4e5008f0714023c455008f0e9c023c085008f1a34023c6cd085500e60048039804600e6357803989c2139201acb33006b1df401ac09f006b2cbc01ac445002100c6011803180de00c6339803183a600c6598803187da0fc2008c56b00230094008c031002300e4008c4b9002300d4008c46700232ccc008c6b70023176c008c71700232c9c008c07900230194008cb25002302dc008c07700230044023406589362cf201ac031006b15ac01ac039006b12e401ac221006b009401ac1e1006b019401ac835006b176c01ac717006b00d4038cb2700e32c7c038cb3300e301e4038c52f00e31174038c0b700e3103c038c36700e301c403dcb2500f7072c03dc12d019d01e60118079963e000a032c77d166500c603c803180ea00c60128031966600c600480318b3a00c658e803180ca00c635b8031811a00c65978031806201ee03d80918e720246057809181b6039a046c737163d01ee2ce807b963a01ee018807b8d6e01ee2ed807b8efa01ee208807b964601ee2b5807b87d201ee015807b84e601ee511807b8a4e1b7a03cc07500f3009403cc07900f72cbc03dcb3300f71f4403dc0b700f7176c03dc77d00f72c8c03dc56b00f7019403dc59d00f7109403dc54100f71ecc03dcb1d00f71c0c03dc03100f71bb4068407980ea01e639d8ab280eb274c59940658eae2aea01cc2210073019401cc4e70073120c01cc0090073167401ccb1d00732c8c01cc1e10073009401cc34d007302bc01cc54f007301e401cc0db00732cbc01cc031007301d401ccb330073139401cc8350073176c01cc7d700732c9c01cc03900f7179c03dc1f300f714a403dc0b701cd01961bc80658bda0196012864a807f00fc59e403d8db200f60bd803d8876195a005c07b00170884005c1e1001700f4005c00b00cb079c058400b964e002e01e800b83c2002e03d800b8442002e003800b847a002e32b800b87e2002e161800b891e002e0bb800b80ca002e599800b80160236268808d812e02363af8b3c80f72cbc03dc9cd00f72acc03dc90b163d00f603d803d966200f6046803d963e00f6050803d812200f62b6803d966600f601e8b2881432c9c050cb330143))) (q (q (ReplayFast.packedGroup 6 0x3674e800d801a00d6364813a801b3f1c006cb33001b352c006c6b1001b3ef4006cfbb001b0cec006c47b001b11e4006c043001b1b9c006c00d007500262aa800880632004018cb27006300c459e402583c200960088025806a009601680258532009658f80258006009601280518b3201461ee83e0806b00d4028c07f00a32c9c028c251167900d658f8035806a01460018706806b078401ac03500a32c7c028c90500a32ccc028c9d100a32cbc028c63900a30f8c1cf400380aa000e0018b28802f005c592404d9c8e01360088e488073136401ccb810063122c594402780fe009e13e8027964e009e043814a801f23dc007402580fe183a007c8ff001d005e00b80259652009600c8b1e802f008c00bc017004b0044012c031004b2cc4012c46b004b15ac012c1e1004b0134012c417004b0094013c089038d00960378024802f008c00bc017004f0044013c6df004f086c013c759004f0094013c41700a1005e00b8b1e804b009c012403788c201a2018c05700632ca4018c21b0063015c018cb29006300dc018c20100630814018c031007315ac01cc05d0073105c01cc03900bf2c9c02fc24b00590176594805d83c20a5201cc1fd0073080401c405780322c7a028cb2900a3078405e40278466009a026c299009b2e2414a402380462c7a01bcb1f00472ccc011cb3b00470064011cb2900470374011c0050047008c01bcb27006f2ca401bc1e101d900ae343802b8d8200ae3b78e928047008c015cb290057000c015c057005700dc015c27b00571bfc015c02b009b2c7c026c6df009b02bc026c1d9009b096c026c2c5009b01440d24037804600de5948037966600de5918037967600de0f0803781ba0132011c019163d00567ba801585a200560238015814e00563588015892600560c88015802a008e0118037806e017613f80a280b70ac43b2405991fe192a029c55d05b500ae59d802b8056014a02ac019163d014e56585a28047016c011c0550045005e00b80228083016c052400980120102027c0bb0045012602d8052808f016c26d404580b60c8a01ec05b10ad00ee02d819e807300241c4403780b60c0201ac327004500c62158022805724dc011402780121542012c0090d19000e0118003804a000e59d80039666000e58f80038006009e0f080278442009e2b68027967a009e013802b964e00ae400802b964a00ae12b829c804f2c7c013c023004f0094013c56d004f2ccc013cb3b004f0784013c221004f000c013c4df167900960088025844200960f08025804a009e0098b3c804b0044012cb27004b0884012c569004b00b4012c6d3004b20045924021804600860fb802183fe00861d2802192960086215809a80332c8c00cc02300330064010cb3b0043000c5994019803200862ae8b3c8033008400ccb33003300c400cc0110033009c00cc02500332cc400cc46b0033161400cc10d00330064597402580460096012802b978600ae0158700804b008c012c009004b2ccc012c021004b1abc012c011004b1d3c012c037004b009c012c031004b1b7c012c12f004b009401ac68d006b24d401ac949006b00e401ac03b006b00d401ecb2f021900ee41b87008073008c01cc00900731abc01cc8f70073185c3804037804600de3578037809600de02e80378af200de58e80378bee00e2018c3a500631c04015c0090057008c015c6af00570094015c6df005704bc015c741005702fc015cb1d00572ccc015c01100571d3c015c05d0057077c015c46b00572cc4015c4610057119c015c71d0057117c015c693005700c4015c7d7005718e40154035802200d600c845080630024018c02300631abc018c4e500630044018c71d00631f5c018cb27006315d4018c0e9006301f4018c1c500632ccc018c77d00630084018c02500631d04018c04f006301bc018c095006319cc018cb1d00631654018c46d0063119c018c05d00630634018c061006305f4018c0c500632cbc018c90b0063021401d40278046000a010c02300432ccc010c02500431abc010c0110043005c010c71d00431d3c010c021004f087c013cb83004f2c94013c61d004f009c380402b80c205f2013c023004f0024013cb27004f02dc013c575004f1abc013c0e9004f1ec4013c51f004f01f4013c05f004f14e4013cb2f004f012c013c2e7004f05f4013c061004f056c013c467004f120c013c3ed004f0b34013c031004f030459840218aea008601380218ff6008601a8021805600860108037824a00de096803781d21752015c02300571fec015cb2500571c5c015c6af005700dc015c64b005700f4015c7010057120c015403d86f200f6273803d888a19e201bc769006f012c01bc127163900d638b80358aea00d60b082e6804f15d4013cb27004f009c01ac0ff006b040401ac461006b1d1c01ac03707e5009e01180278aea009e3578027806a009e0108027824a009e09680278256009e074802788e2009e58e80278baa009e013803d8f62170201ac023006b2c9c01ac6af006b00d401ec061007b119c01ec441007b071c01ec027007b01bc01ec04b007b00e42bc4035807a00d60bf8035809600d62bc8035909a00d6037803880570024015c57500571fec015c71700570d44015c7d700572c94015c58700570164015c5510057118402240278aea009e0bd802782ee) (ReplayFast.packedGroup 5 0xb4003c013000f095c003cb27000f2004592400183c2000600880018436000659280018002001e20b803080032c7c000c21b00032c94000cb3300030014000c02500030784000c0110003000c000c80100032c9c000c031000309f4000c001000f0bb4003c059000f23fc003c04b000f1944003cab9000f1044003c027000f1eec003c3cb000f0f44003c3d5000f2cf4003c70d000f13b4003c053000f116c003c12f000f0204003c021000f00fc003cb31000f1b54003c1b3000f164c003c05b067d000610d8001964a00064008001964e00065998001800a000600080079d9e001e1cc800788d6001e22d8b3c80030134000c21b0003379c000cdcf0003007c000cb1f00032c94000c80100033844000c669000319c4000cd4b000332ac000c5e50003175c000c03d00030da4000cb270003065c000c3810003377c000c663000319ec000c343000300ac000cd7100032c8c000c4a50003013c000c2d100030114000c041000300a4000cddb0003196c000c67700030774000c02f00030004003cd6d000f0094003cb33000f000c003c011000f0784003c031000f0444003c107000f0014003d003000f3dd4003cfeb000f3f1c003c00d000f001c004cb3d001304ec004c4ed00131274004c6c900130204004cb3100130024005c033001735f4005cb1d00171764005c0370017375c005c00b002b12f400ac60b002b011c00ac675002b024c00ac831002b09fc00ace91002b027400acec5002b068400acec9002b0f5c00ac015003b007401ac1a71d39003610d800d964a0036400800d964e0036599800d800a00360068035966200d61cc803588d600d622d8b3c801b2cf4006c04d001b2c7c006c21b001b2c94006c801001b3844006cde7001b373c006cd4b001b32ac006c5e5001b175c006c03d001b0da4006cb27001b065c006c381001b377c006c663001b19ec006c343001b35c4006c4a5001b013c006c2d1001b0114006c041001b00a4006cddb001b196c006c677001b0774006c02f001b35b4006c009001b35f4006c5d9001b375c006c60b001b19d4006c831001b0274006cec9001b1884006ce91001b2ccc006c003001b0014006d003001b0094006cf75001b3fac006cfc7001b13b4006c49d001b0204006c049001b003401ac2bf006b04ec01ac6c9006b1ac401ac01d006b0cec01ac093006b010c023400d893a003658f800d84360036592800d90020036593800d96660036008800d83c20036018800d82220036083800d9c220036591800d8bca0036002800da0060036655800d9bce00366e7800d809a00367f5800d87d600363c6800d81060036386800d965e)) (q (ReplayFast.packedGroup 3 0xc5934001800a000659980018002001e003800993a60032003c801000f005c007400180020022002c56b0011000e00380038012000e00880038ad6000e000800383c2000e0018005801a001659e8005882200163df800586f20016009800589da0016005800587c2001603f800582ea00160b2800582e600160418005820e00160888005879600161ea8005965e0016599800585e6001617a8005869a00160028015803600561a380158b0a00560d98015811e00fa008c009002315ac008c0750001000e0018aba801b000c559400b800e002e01c80099652001e00c8b1e80032cf4000c1e100030044000c001000f) (ReplayFast.packedGroup 0 0x2300032c7c000c0010007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x14210000000000000110000000010000000010002000000001010220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x14210000000000000110000000010000000010002000000001010220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x14210000000000000110000000010000000010002000000001010220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 52, 60, 97, 112, 148, 184, 188, 244, 249, 254, 256] 0x14210000000000000110000000010000000010002000000001010220001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
