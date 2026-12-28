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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6e61f835b81a20d6e33f8b20803f0c3400fc01f19f10c36675830d861a33b200fc01f06b70d4c1adc02906b7339c1adcce906b733441adccd306b732041adcc8906b732941adc35506b7332c1acccb906b32dc465d4355995632d2014c353005300a4647435386a60d561a68c7886a70d4c1aac30b18d10d4e1a7835386a6316200fc34b003d0d3e1a5834f869e311a1a5c34b06ab0d44619434b86960d561a48355868e0d5660e8355983e0d566098355982a0d56602835597e20d565f5835596a62fb200fc01f06ab0d3c1aac35306ab00a41aac34d06ab0c2c1aacccf06ab32ac1aaccb506ab311c1aacc5906ab31a41aacc7906ab323c1aacca506ab3204644402980520d561a68c7a805300a41aac30b18d500a61a980298052316a1a9c34f06a70d4c625434f869e0d561a88c34869f0d2c1a7c34f18450d2e1a4834b8696301a1a4cbff06930c14600401f803e0d266558cb6803f007c1a4c353069300a41a4c34d06930c2c1a4c3510693329c1a4cca90693325c1a4c34906ab30d41aacc4b06ab316c1aacc6b06ab31ec1aacc8119190d261a7834986960d26610834998460d2660a8349980e0d2608e8c00803f0d2400fc34d003f0c2c00fc029003f0d4c00fc351003f0d3c00fc34b003f0d1c00fcc91003f324c00fcc7f003f31ec00fcc6b003f316c00fcc49003f312c00fcc3d003f30d400fcc21003f308c00fcc13003f302400fc01f06ab2fac5f8435386a20d4e1a98c3686a330ac1a8c30918590d261a68349869231f21a6cc6f069b000c638434986160d261a48c6c8617317c185c30b18c10d26014834986923172014c35900530d4c014cc4d0053313c014cc3d005330dc014cc2b005300a4616434986920d361ac8c5086930d341a4c34918750d361a8834d869a30a21a8c35506a30d44608435586b60d561aa8bfc86b7409c1add02517d10d661a4835986a630e21a4c34d06930d24613434d86a20d361a68c0e86a30d541a8c35117f50d568128355a0462f9a1a9c34906a70d3c6124349869a0d261a48c0c869b0d441a6c34d17f10d468118351a0422f921a7c349069f0d2c6054349869a0d261a48bf6869b40841a6d01f17c50d2e1a4834b868e2fd21a4d01f069340745f04347a03a0d1e80d8bde86830d047ea434586823f4a1a1cfd106832cd47e7400b801639b2194c00b1cd50c9e0058e68864b002c733432380163992190ce6300172cac73040098012002e5d9800a863f002418fcbb10015001e0048007975e002a002c005000f2e94003431d800a0c765d18006862f001418bcba1000d0c4e004831396f2002a001c00500072dbc00340018002000e5b58002861f0004187cb6900050c36000830d96ce000a185c00106172d94001430980020c265af8002860b0004182cb5b00050c0659b8301965a2d2217ccb3505f32cac5a342ed965a0bb659b8b4485d32cac174cb3516850b8e4fc800a85bf27dc00542dd93ea002a162c9f300150b0e4f8800a857b27bc00542b593da002a159c9eb00150a5e4f4800a852726bc0054281935a002a13fc9a9001509e64d3800a84e3268c005426d933a002a134c9990015096e005825b932a0022127c00b049f264c004424d801609364c880088493002c124c98d001108f64948006845b249400342279246001a106c921000d082e48f80068413247400342079236001a102c919000d080e48b8006840323c400341ff91de001a0fec8eb000d07ee474800683e3239c00341ef91ca001a0f3c8e1000d076e46c800683b3235400341d791a6001a0eac00703ab234400241c5800e071646780048383001c0e0c8cd000906f600381bd919600120ddc0070377232400241b5800e06d646380048363229400141ad8ed6000a0d4c7610005068636c800a833f1b54005419b8d9e002a0ccc6cd0015063e365800a83171a8c00141758d42000a0b9c69f000505c634d800282df185c00341678c2a001a0b2c613000d0586308800682bf183c003415d8c1a001a0adc6090005055e30280028287180c00141218bb6000a08fc5ad000504762d3800282371174004411988b6002208bc4590011045622880088213113c0044107889a0022082c4350011040e2198008820310c400440ff8852002207ec427001103ee212800881f3107c00440ef883a0022074c41b0011039620c800881c3105c00440df882a002206ec4130011036e00480db881e002a06bc00901af103400540d38012034e205800a81970024065c4090015032600480c9880e002a063c389000902fe1c18004816f0e0400240af86fe0012054c3630009029e1b08004814b0d7c002409186ba0012047c35b000902361ac800481170d54002408986a60012043c351000902161a7800481070d3400240818696001203fc00500ff0d24003407d800a01f61a3800680f7001403dc343000d01e600280798682001a03bc329000101d6192800080cb0c7c000406183b6000202fc1d9000101760eb800080b7048400440598232002202bc1010001015607f800080a703f40004043811e001201fc08d000900f604480048077021c0024039810a001201bc081000900d603f8004806701ec000403180ba0002014c0570001009602a80008047014c0004021807e000200ac03d0001004e01c8000802300dc000400f806a0002006c0310001) (ReplayFast.packedGroup 6 0x3d4a271cf6309c70ef47b244e183ca13863be818089bf0e541ab44dd83c2060226dc25105311086003842089b32cec26cc35709b314b426cc0c705d1135659484d5966613563be84d1900220c2267c77d149913163f98b268433086459243a592a60e964a883a596760e961d28b3089870c5c261c48506ad0bee17d8b2e818719b4061c0c3164d130659484c18d5e20aa25fc527167512f6276852a89770bdc59744b7957212de55984b784fe12de4e38300895f2ca4256c809106112ae2968b3a894f14a459d44a58d5e20aa251c1950947118c0e4449f925e127e49d82ec893b3d1c24ec0051e91126e35e882a88531cec2144499887e1082247c2570541122e083848b8232073a14bca4f052f293414bc293052f0a5c1804487825e1e8a23fc93508ff25241764127824e11fe09c818088fb2c8c3d4447b928e237a239c20108e718bc239c1fd08e72c94239c2571629117e0348b1c810b2cec042c08508bb12142934451800e1146504845e841b2c44106c20d162d0fee12883fb84960fee12983fb88a20fee22e83fb87f611ce4e38b3287f72c941fdca7d07f72af41fdc3fb08e7042c239c11308e72c84239cb1f08e7114c239cac108e724dc239cb1508e7089c34943fb964a0fee53e83fb957a0fee1fd8473920a2c7a1fdcb2507f729f41fdcabb07f72af41fdcba907f711ec1fdcac107f711cc1fdcb1507f725b41fd447b88a62c7a239cac108e72c54239c96d08e7080c239c3ff08e72bec239cb9d08e7285c598446f866e11be599846f940e293222fc84913491176129845d84961176128845d88ba117e22f846f958211be2378473860211ce592847394fa11ce239847b957a11ee2298b1e88f3293c5994473937a2cca086c10d08e71acc590446f964a11be53e846f8f1611be3e7846f831e1eba22fc45d08bf2c9422fca7d08bf2c5c22fc45f08df0c04237c78b08df1f3c237c18f0f5d117e5128b3288bb2c9422eca7d08bb2afc22ecb1708bb2874599445b964a116e3e7845b8f92116e3c6845b83fa0bb222cc95f05d9115e59284578f16115e38487ce88ab04bc3d14453964a114e47f845391ee114e17684538f1a114e30f87cc88a32c94228ca7d08a31144229c56d08a72ae4229cabb08a715ac229cb3308a726f4229c45308ab2b0422acabf08ab0c0422ac78b08ab1f3422ac1f108ab2c7c22ac8ff08ab187c1764453964a114e58a8453962e114e0f384539476114e50e845395f2114e180845383ae114e10184538f16114e17684538f9a114e30f8b1e88a32c94228ca7d08a315b4228cabb08a3271c599444f8496113e1328380889b168458e444b873a112e1cc844b9642112e2fe8b3088931bd4224c6e30601111e59d8af688732bdc59d4135826a071a21ac6bd163d10ce0e78431831a10c60ca82f884470354111c22303a110be590842f928a10be49f842f81e210b60388b3088572c7c215c61f0ca110a63a08429832210a61808427863e0be2212c373084b0db417444239666108e5128423937a295220fcb1f083f0144325441d964a1076381841d8f161f3a20dcb2308371bac3d1441982161066087841790562ca217ec2fd165d105680c90288003000477b441380023bd2208c0011de5103e0008ef0881b0004777440b80023bb21aac3551b4510261aa8da0880f0d546cf440586aa36721fbc3551b350fd61aa8d98803f007c698435b86b634721f8c35b1a350fae1ad8d1887d30d6c68b43e786b63452186c30d19ed0f7e1868cf487bb0c3467943d9861a33c21ebc30d19dd00a60148ce487a700a4671435386a633221e8c353198d0d3e1a78ca0879b0d3c64f43cb990232121e4cc8119050d361a68c74878f0d34639430b861631921e1c30b18c50d2e1a58c5480e701cc62143c180e631021a8c35118610e8e1a88c2e86930d2460243a18692300a1a3c34717e50e4e1a38bf08723406c5ee438b966e1e6a1c4cb2d0b010e1e59a84fc870b2cd424742c196560b0215fcb2b057d0066595801887071afc58f438190622ca2017c02f16390dfe3c4837f86fa0dfe24d8b2486fb1e241bec79506f7085c592437596460dbe37487a286d32c8c1b4c25706d309441b4cb2506d32c9c1b4c7890f510d9e58f83678b92192a1b2ca7d15690d8e1fc8363811a0ff21b0cb2f06c30a9c1b0c32f05e50d760f081c680033ba4000c0011dd50d566ca8355861e365a014c35300533334014c02906a90d4e1a7835386a60d72014c353005300a4652434f99020d3e1a78c8686a70d3c1a9c35319150d76651835d995632ca1a7c34f06bb0d3463b434f869e0d761858c66869f0d2c1a7c34f18ad0d2e039834b86963112039cc3d00e730fc037c07300df2c84037c5f900df01bc58e401f86b6007e00f8d1e86b734441adc3131a25007e014801f86a6007e655801f803e0d6e65a835b994a0d6e6408c88803f0c3400fc01f06b70d2c1adc34f06b70c2c1adc35306b70d341adcd0d06b732ac1adcd0f06b733dc1adc35f06b7338c1adcccb06b70d6c1aecc4506bb315c1aec35d06c3319c1b0cc7719150d7e67e835f99f60d7e668835f96ea334a1aec34b06bb0d3c1aec30b06bb0d341aecccb06bb33341aeccb306bb328c1aec35b06bb31141aecc5706bb319c1aecc7706bb3204643435b99760d6e65c835b99fa0d6e67d835b987a)) (q (ReplayFast.packedGroup 6 0x2c9400cc3bb00332cec00cc55d00330e7400cc0090033096c00cc1cf0033074400cc467003301a400cc0630033180400ccb1d003305f400cc04500332cfc00cc26b0033077400cc475003314ec00cc54500330be400cc52d0033083c00cc123003300f400cc7a30033181c00cc58f0033022c00cc019003703cc00dc01b003b031400ec01d019905ce0ed817384b605ce1248173962605ce58b817394f605ce0b982678406099e552826792aa099e176826792b2099e4ad826782c2099e2c282678b0e099e3d182678d8a099e37e8267825e099e36182678df6099e2c9864e80432c9c010cb2f00432cec010c39d00431574010c4ed00430ffc010c52b004314b4010c3b100430eec010c5a900432c94010c78f00430914010c23f0043099c010c0b50043180c010cb3f0043022c010c08700430114010c57900430bdc010c1bf004300840be45a9964e16a613185a983da09122c5c6890b171a1c30841718c0205fa0a7c10f029f056c0a7c829029f15ac0a7c295029f0a640a7c785029f2e240a7c787029f2c940a7c58b029f1a5c0a7c6c9029f2c9c0a7c815029f1e240a7c4c5029f05c40a7c6830d8104f609e814f829e0be2199c3330b511ab623382f88d57088414a46a78d4a1a9e1bc8ab28d4b159c33d46a396661a8e4e9867e8c633254318c631192d1a8600182ec8d3f074434fcb63039d1a76699869d8e0e34d2304c609039d19c603886708d372ccc34dc9d50cfd1a665aa80f08b37166c58e43e196420f8631c83e187c203ca34bc2510d2f092c34bc2530d2f2c9434aca7d162d1a3e53f8b168d172be459d42d385ea0b4e5a882fc85972cbc165c0490597077c165c1e305970bd4165c2cb05a70b4c59f468586a201ca33fca55166519f65538b168cf70ddc1fc447b908e11ea33bcb3f0ceb01140be42db9cde0b6e4258e70859f3a04167ce83059f0b3c16dc2db167d199e32b86668ce32cc4338c06f0ce301a4338c8a10cd320ec58e45d38ba62cca333c3b50ccf0dac20042419642090659382418c06090232fcb210cbf0e7432fcb270cbf0dc432fc639048303cc120c2410cbf091c32fc4f30cbf00e4174465d87fa19761fc865d86e2181a32bc6570c2918d631a86108cb718e41fc4657866e195e59986578ba62cba326c61f0c9b18bc1764637856a18de16f8637930a18de31b86128c8329f458d463b80de18ee03886108c730dac31cc3710c0518de31b863983ca18e615a8639930e18e616286148c6f0b8c31bc2b50c6f261431bc9870c6f18dc31cc6110c7311ac31cc6270c730b1431cc6390c772c8431dc0710c77072c31dc7490c2918e63588b1e8c6f261c31bc9850c6f0ad431bc2e30c6f1d3c31bc6270c6f18dc31cc1e50c7301bc31cc1cb0c73074431cc46b0c7304ac31cc635163918de4c38637856a18de16286148c6b2cc431acbbf1145189e3a08627832e2c9a30bcb130c2f2f2c58c461594a22cca309caf31675184644f8b308bdf193458f45e18bde1782307c6af1641183657a8b3a8c172cc4305c3150c172d6418d460996ae072a303c3ab0c0f0ec417446058dd61e8a27dc55d09f50e0e1c18605873a03ca301c0b10c0702e41744601828e180609c82f88bff14ac59d45fb844217ee2f28b1e8bf32ca42fcc383105d17c643d85f1910a2d022f7c2650bdf200c59345e9966217a610185e98416228a2f3c64b0bcf107c2f3c5cb165d179659485e58d5e20ba137c6af04df0e742bc425d84ba09be13785e5965217864058b248bbf01c407645dd967617765618446818723d4061c8fd05d9030606080c381860ba20a2c811028b20240a2cb25028b04e40a2c1e9043104fe09f8145828a2cfa2edc801105d17661218b26842f2c9410bc1ed042d175e59985d78ab2175e52785d794a2175e4de85d594020c02188c3111661174e52a85d397a229421b7c36f164510be4a1842e8ba31a5c59045cf963e173e2e485cd9216192a2e3c6af0b8f2c842e3c0690b8f0e7407645c58906171615784988b3b11b42cec46b0b3b167452644f5958a13d656a84f5967613d627a8b268b6716cc59d45b9967616e655f85b393fa2bda07ac0f5164116c632a8b1e8b5f08f417645ad964a16b610a85ad8f2a16b60f68b268b5724342bf45a9917a2cc210ac2151649169e59285a78072169e01a82148b4b1e242d2c78f0b47090c593445d88ba2cea2d0c12b06b9167e3bb859f8f06167e09581c68b3b22e459845998eee20d22cbca7d0b2f202458b458d966216361978583854e0c422c0c1c70b0307442c0c0590b03045417c457f93a22aca2bcc0ed164115de5988577940615de16e88a28aeb1b9c2bac7910f5d15ce561857390022c5a179c2f3165d15c659085718d2615c65e186968acb15a414a455b88d614aa2acca250ab32874180421384262c922abca350aaf28dc18045559652154e3bb882a8aa32c742a8c5f70a9720ec2cd45439456150e51183008a7b097429ec2510a7b131429ec789164d14e609787a284230844592450d8a1a3cca29bc50d1e5d14c62868f3089ff13fc7cb452989fe3e62293c50d1e69147e2868f368a3713fc7cd450d9e56143618e8f2c89ff3e4c27fc31f1f2913f659d84fd871a13f629684fd816e0ffa27dc3ab09f70e341ff449d893a3d3a27cc49d1e9513de24e8f4c89df12747a844e5893a) (q (ReplayFast.packedGroup 6 0x2c8c28ccbbb0a33146434bcb1f0d2f241434bc8ff0d2f244434bc8f70d2f042c34bc3f90d2f2ccc34bc7a90d2f0cbc34bcb310d2f283434bcafb0d2f24cc34bc2ed0d2f16a434bc7930d2f2c9434bcb270d2f0fec34bc21b0d2f0784150435f949a2cca0a7c697029f0de40a7cb33029f143c0a7c517029f2eec0a7c519029f2c8c0a7c655029f2cc40a7c32f029f0fe40a7c14f06bf042c1afcb1f06bf23fc1afc8f706bf11f41afc7a306bf0d7c359c6b10d6704bc1ae46b180de1ac6358868686bf283c1afc35f0d672bec358c5d10d6324dc34146ab926e193232ac94d0ca91a5e4828b1e8d0f01bc343c0710d191a0e0b382ec8cab283457d464f941a2cc231bc6eb0c6f1ba431bc6ef0c6f2c7431bc0690391184e479849e8b532c8c2d4c78d0f51162e0ae858b82c213121e9c66307a719ac17643938dda0e4e370855886bf01bc1afc5f506bf17f41afc58d1639096612c835f90322c921adc7ad16450d4635a83518d720a521a4cb1f0693192c1a4c655069323dc1a4c8ff069305741764347817a0ba2039ccab1961007e00f802986b600a60148073869e01ce1e58073869a01ce1858073869601ce039834786a20d1e186834798320d1e60a8347868e0d2658e83498096304a1a3c029068f0d3c1a3c3cb068f0d341a3c30b068f0d2c1a3c073068f0d441a3c30d068f30641a3cc15068f2c7c1a3c5c1182500a6014834786a60d1e6558cb0805300a41a3cd0b068f0f7c1a3cd09068f0d7c66f430d86920c361a3830d87220c365ed830d97b20c361c9830d97d60c365a68bec80530c34014c02907a70f441e9ccbb07a732e41e9c3d30b1733442c5cb7119a5161e6d2858783ca369a129c58b04a72c9c129c58704a72ca4129ce3904a7094c71b458b9c72162e40b8e368b0f38e42c3c5e11c6d161678e8585862e3c7a2a3c5470b0b2c842c2cf570b0b0e7c7aa45479eae151e1d28f548a8b3e242a2c0071f1514ee7cf853b966614ee4ea8f9c8a733e9c29cc0091f5114ae7fc852b89ea3fda27dc39d09f70e7c30940ed964203b607880ed81da13ee5b6802c88eb2ccc23ac9d114ad00b61fc802d87fa00b61b1802d810600b605f82e8805700b4015cb550055052e10d82a08283052c0a0c141167d0bde73782f7907a39c216fca7d15710b5e3008178858b2c94162c0a9058b029c10742b58f9a2c9214ccb27053319cc14cc7930989093614c8b2883b72c9c0edc7fb03b5001600282ec848b07fc17641ed8f1e07b60f68b2482b71eb4591410f8166043e05e8424803b0b1400ec2b5003b2ccc00ec333003b295c00ec2df003b0074087cb21021f2744087cb2f021f0cbc087cb31021f043c0adc15b048b15ac122cb29048b1abc58f41db8f1213120adc14f02b70b140adc2b502b70b7c0adc15b03b71abc58f41a98a722c8a0adc61502b707940adcb2902b70a640adc29502b7086c0adc36902b704dc592414f8226053e35b8b2882773f8409dca7f1fc504de2cb81378d2a04de594813790320a62087cb3b021f2534309403d84060bb2010c245164d0076087801d82b6007631b801d96660076162801d856a0076199801d94ae00764e8801d965e00765cb801d803a008616f802195f600861cf802187fe00861978021966200864a380219266008621c802185c6008630a8021826e00860f280218c4e00865e3802193aa00860d48021964600863d48021829e00865948021904600860ed8021962e0086010803d825e1e8a010c3bb00432cbc010c32f00432cc4010c33500430cb4010cb970043189c010c33300430ad4010c2c500430b8c010c2df00430024010c24d0043073c010c1d10043119c010c517004301bc010c0690043018c010c8a100432c74010c021007b212c01ec03d02770be409dc0c5027705f409dc05102772c7c09dc26b02770bb409dc8f702772ae409dc64f0277087c09d426b8f2609ae3c6826b8b522c920edcb2303b72cc40edcaa503b7076c135c1d104d701bc135c06904d72284135cb1d04d71e8c135c59304d7099c135c2ed04d7058412d42678402096e3278b1e83b72c8c0edc12f0f45056e15a815b9666056e199815b858a056e30a815b821e056e09b815b83ca056e313815b803a056e0ad81db8a3a076e0e781db825e076e3d18b2282b70ad40adc2df088d04ee3268b24826f0ad409bc2c5026f0b7c09bc731026f1dec09bc777026f2c9c09bcb29026f1a5c09bc299026f15ac22340cd965203362b686aa803b007459140c58276031609b8b3e807b2cbc01ec03d018b0bdc062c10502f900f6170803d82b200f6022803d967e00f623a803d83ba00f62a38436804305dc010c17f00430114010c60100432c94010c59700430eec010cb3f00430504010c13705f10076162801d856a0076599801d8666007630a801d85be007631b801d8352007652b801d978e007659d801d8e9200760f2801d829e0076594801d90460076313801d93aa00760ad801d93a20076597801d972e0076197801d865a007619a801d803a00860e88454803b0b8c00ec2b5003b162c00ec7a9003b2cc400ec06f003b18ec00ec8a1003b2cbc00ec627003b2cec00ec39d003b043c00ec637003b0b1400ec2df003b05cc00ec55d003b13ec00ec021003b0ffc00ec7e7003b1e2400ec795003b1f8c00ec01908a9006e16b8b3e8033) (ReplayFast.packedGroup 6 0x1c3e3868ed68e171c2c75e470d8e163ae2383c7071d451c2e3838e9e8e0b1c1474447078e0a3a12190c3211ced1c161908e728017397c00547039cba002a194ce5b06511c0672c8328864f395c19346fd9caa0c9a192ce5306491bde728832486471bdc191434b9c9a0c8a190c34b06411bde1a58e4e880b389c20246f19c4a10121fbce2307ed1bbe71083f687eb387c1fa46e59c3a0fd21f3ce1b07cd1b7e70c83e684a71b7c12943d79c2a094a1a5c34b07ad1b7e1a58e168dbb37fc38346db9bfa1c1a36ccdfb0e151b5e6fc870a8dab37dc38646d19bea1c32367cdf30e991ace6f8874c8d0b1a143a743cb9bda1d3a1a5c34b07951a166f7834b869637422c3cdd506970d2c6dc4585869636f21aacd9106a9151e6c983548793363c1e445459b1a0f221e3cd8b078d14ee6c483c68787361c1e145399b0a0f0a1e0c53907810e8e6c083c086970d2c1d145399b060d2e1a58d668a6f35ac1a5c34b1a9914c66a8834b869634da294cd3b06970d2c6924527869634a21f8cd0707e10fae68283ea87d3149c1f443a19a020fa21a5c34b0741149e1a58d0287bf33841ef451f99be0f7a1eeccdd07b9146e66d83dc87b3146c1ec434d99ae0f621a5c34b0699146e66c834b869632f21a7c34b198101ce1a78072879b0f34039434b995a0d2e1a58c988a1b0d2c64e430d861a1a1220ad01708290e465ec8390868b2f6c1c8434186821b3a1a1c3450e2d04ee1a1813a86830d043684345868a1c621a1c3430e3913fe27f86d889f313e439044f789ee14e227fc4ff0db513e627c872c89ef13dc29d44ff8a1a146a27cc4f90a5113de27b84fe8a1b3e1c36e44f99f0a1cba27bcf830a89139627286de89df13bc372449d893a151a205c40b0e611026204873489cb147c27244ef8a4e13ba24ec50d0939102e20584f68813102427c451f8a3e3d12293c5271e8514362868f408817102c79f440988123cf228fc6b30a3d149e2c385268a1b1614286440b881614c2204c4090a6d1ace78d86ee8b0f3c6437845859e2e1612205cf150e6d102639c84099dfa3c4a203ced308150c867258320880b1c0436a43f78e061bda1fac7050df90f9e3a3874284a71d2412943d78e7e0f5e7098744879737ac3a5435586aa1b5a1e4c4090e1d0f1e2038712878710143a843c187ee1d4a1d1c587074735fc1fa43a199fe0f9a1a6ccd507ad0c2e18583ca86970d2c1e4430b86160d321a5c3a1078d0c2e1a5830a87430f0c1d0cc5307430f041d0cc1707450e461d0839187222fba1bcc3790d671acc59746b1a0261ac680b84148cbf01c435845e78f522c8a2e3c36b0cbd00b601b802c84cf07bc13343ed8d7e171a137c6bf04dd0e0e1c18b2087c30fb41f044d58bce2c7a14bc29716650d9e2b584d48227044c1b346c7941e1b1a267c4cf1665171600385c48f7b176c594447b862e11ea302c605164517e608585f88acb15945944499800e126224dc49b1651137e18b84de8f6b15a41b2402b80562c72123c247164d048e1898122841f083c59247ad905e2ca23d5ca5716651e9e4168b288f4b1fc459342f585ea2cba349c69316411e863e48b248f3b1fd4593479b8f4e2c8a3ccc7d116491e3e3e78b248f0f1f2c59247858f522c8a2f1caef16750c2618485e28eff2274598477b801227ea30cc0030c311de64388b2e847f08fc593477591422cc23b8c8a316611dbe00389a4853f0a7c594429d853a2ca214ac29516510a6e14d8b288a5f14bc59d46918d222c82346c68d164103c60788b208c97192c58f46538ca62c7a3b6c7a516451dae3d18b2281e703cc5904315862a2cc21abc31706ad0c6e18d8b3086330c6459846518ca22c7a013c02716391da643a8b2e8ecf21bc597442990da2cba0cec19d085103860e580e1838e03860ca80e1831a038607082f88d6b2ca435ac6b5105d1d962e08b1e8ec7271c55d476191362cc23afc31711bd1a0e1258683964e2b0a21bc68d086f174421bc1d7086f0824341430f863e10da0eec30f03b91d5e3c485ac861b0c3460c45878b0e36a23a9c5871b551d462c38dac8e9f3804702474d9c02381a3a5ce011c051d267148e2c8e8f38a471747459c5238aa129c2531c791d0e1298e3e8e7f094c71d45858b0a3c9239cc5851e411cde2c28f228a8f151c7ae47358a8e3d62398c5471eb515162a28f8c8e5f15147c7453b8a763e82396c53b1f4514e629c8faa8e4314e47d6471d9fb23f6a38ccfd91fb904ee09d8fe48e2f04ec7f3452b8a563fea38ac52b1ff91c4e2c38dae8e1f161c6d8470d9c023822385ce011c151c1e7008e0c8e0b38a471847039c5238ca380ce291c691bf61298e408def094c72146f18b0a3c9a377c5851e511b962a38f5e8dbf151c7b046dd8a8a3e4236dc53b1f491b6629c8fae8daf161c6d946d584a63912369c52b1ffd00a60148d2e8da33f647ef46cf82763fa200fc01f1a911b3658b86cd877a2c6a365c43b0d97051c0bf4477920a2ae2238c47108ef11dc17c46c994221b2650686c9885a0722363ca110d8f2834363c42d038d1b1603485808d8701c4361c46b038d090e3018242826b1bac09ac6e9026b2c7409ac06902691b060f386c183de2c5235cc6f90d731b9c18046b793aa2cca359c90f163d133e4e984ce8d2f0ed4589451994fa2aea0a7c50f029f053c28ccb210a33)))) (q (q (ReplayFast.packedGroup 6 0x1465908051825e01463aa805183ca014636180519662014641180518d760146354805189ea014602882ef8aba0bbe28582ef839e0bbe0e382ef80de0bbe03482ef963a0bbe37382ef8df20bbe2ac82ef962e0bbe53c82ef94f60bbe35c82ef8c4e0bbe3bd82ef90fe0bbe2f882ef8b6a0bbe22682ef823e0bbe2b782ef85da0bbe47f825a80a304bc028c75500a30794028c48b00a31804028cb3300a31dcc028c6af00a32c84028c6c300a32cc4028c6bd00a30e74028c6bb00a31afc028c6a900a313d4028c2f100a30144177c3ff05df0fe4177c0b705df0ccc177c69705df0bbc28ac70b0a2b071c28acb1d0a2b1e1428ac06f0a2b1b9c28ac7610a2b1dd428ac2050a2b13f428ac6490a2b23fc28ac8f70a2b113428ac16f05d913f658e84fd896e13f62f884fd8b6a172a028c4f500a304bc028c75500a30794028c48b00a31af4028c6af00a32c84028c39d00a30bc4028c60100a32ccc028c77300a31b0c028cb3100a31aec028c6bf00a31aa4028c37900a313f4028cb9700a30ff4028c0b700a3020c028c37900a32c84028c12f00a31d54028c1e500a31b0c028cb3100a30e74028c70b00a30ba4028cb1d00a300dc028c0f100a301bc028c51500a31adc028c9bd00a3292c028c17d00a31ae4028c77500a30144353c5f10b9711342e5c11f04b514565cb86a689fb2ccc27ecb2f09fb22dc27ec9d10b950bbe27a82ef820e0bbe28582ef8a2a0bbe35782ef88da0bbe17882ef8c020bbe59982ef8ee60bbe3c182ef90460bbe23582ef96620bbe35e82ef96420bbe35d82ef8d7e0bbe35482ef8a220bbe28b82ef8e0e0bbe17784fd965e13f65cb84fd89fa1c163858705963a1c1637387058df21c12385c0930e170254174470796661c1e097870789ea1c1e35b870794861c1e4e88707937a1c1e0be8707965e1c1e024870780a21c1e5cb8707963a1c1e27e870787fe1c1e35c8707803a1c1e3bd870790fe1c1e2f887078e0e1c2e58b870b94f61c2e552870b84b61c2e30e870b823e1c2e176870b889a1c2e448875e8e0f13d4383c4ed0e0f14d4383c53f0e0f2c9c383c79d0e0f1e24383c7950e0f1e4c383c20f0e0f00d4383c62d0e0f0ba4383c25b0e0f0c5c37f470588da1c16599870586661c163d585588dff23dc176469796661a5e3c18697825e1a5e10f869782fe1a5e35b8697888a1a5e1778b2e85e3208c178cb3305e31afc178c6bd05e30d8c178c07f05e301e4178c2f10d2f290c34bc9d10d2f2cbc34bcb970d2f0ffc34bc6070d2d0bc659982f18f060bc63bb82f18d7a0bc635f82f186c60bc619982f18c020bc609782f196420bc63d582f185de0bc659782f1943a0bc651282f18d720bc658e82f196aa0bc602482f183a20bc60be82f185ca0bc621e82f180560bc602d82f885df1e0c177c33305df04bc177c90b05df172c177c2ef05e30bc40be45cb825e172e21485cb8b961bfe27086ff843e15fa367c6070be710941ff45898be62d022c3c70d1dfd16167508ec08a07140c75d45379d423aea1ebce751d0d0c861908e8c869739d4746432587ae0c92129c253069514c61eb834a87d3374c36743cb87d20f2a294cdd307950f061e08dba87470e8c6dd43d987b235a2293cd4f1ad114366a78d6e881b349c69c43a19a4e34fa186c30d07410d361a683a0880f101c206c589081b1034282c5870a071614280c53706430c84191c32304a7094c280c53107d314a41f4c52707830f041f4c50d07b314141ecc50307b314041ecc30d07d10e0e3578382861b0d3c1ec430b861a0c2a1e6c30d079901ce18680728d0b0c343a54407861a101a2c4c30d0e391036186840c8b0f0c343854585861a1c1a29bc30d0e090c86186832086470c341914253861a094a298c30d0d0914a618685868a4f0c342c243c1861a0f02286c30d0a6d141618685308a070c342944501861a149a1f4c30d07d10f6618683d889630c34286434f861a0d3a240ca390dfd0f1651c858881330f1404c433f89020cfa0d2c48103490b2624082c8858f12c416343538a0a140a13bc50104ed01ce03983528e9701cc66143cd879a1d2a286c50d197d0c2e1858cbe8e970c2c662434f86160d3a396c72d20151b4e36990088e931cb480443419f8a0d0239acfc3068113fe27f8fb88e431c847dc44e589ca1cd2204c4090e691d1e2728f708e8b10247b840019d9a000238ccecd0e311d0e76587188e7f3a6475847399d2e3ac2381ce991d65002e0058e7e8dbb1c0c73f44058dba1012378c6dd0de11b6e36d86f08e6f372c6f145479b9637921aacd7b06a9147e6bd8546803f007c6b043df803e357a1e8c3d107bd0d4e1a9851e8a1b1434657430b861632ba27cd00d20210e465f58390868b2fac1a244f789f23eda277c4f71f69102e277840a8e6b13bc7b9472f89de3db224ec49d0e5d1cc624e8f68881712747b744078816101a397c40b1ed50c2e1858c9a80e70c2c039450d86161432369cff50da51cb67f986d28e2b3fc438a452b9fde14aa1a0cfcd06810d0e7e5834282773f2409d44ff9f0213fa390cf7f09fd101e2038f6689cb3c4427244099e1e1392203c40708111c762038f0080033b9c00047199dca0002209cee308251c5e770841288233b7c20847139dba1042207cedb081d1c3e76c840e881b1c3c206470d9daa1032203c70d080d) (ReplayFast.packedGroup 6 0x2c8228ac6b9163904860288121825e048635e81218d5e04865908121873a048635f8121966604863218121824214562b385158f8e145659785158d4a145622285158666145632b851586be145613c851584d2145655385158f9e145638e8515964a145628a87dd87021f7611087dd82fe1f7622b85588a2b209c25741218242145635b8ab2824304bc090c64302430144090c7d102431f3c090c1210a2b0e0428ac5150fa72c940b8c21b02e1145602885158242145609785158c8614563e885158f9e145628a87d382fa1f4e38287d38f961e123e7c0090f9f112424545158c02145609e85158a2a1f3e3e587cf8f1e29f23e5c7bb1571048602881219666048635781218d7a048635f8121964204861ce81218f9604863e38121965e04863218121825e048635d81218d52048627a8121904e04864068121895e04863e08121964a0486300812182fa048602581218e0a04860248121963a048637381218df204863e7812180de04823e8cb330fa326f43e8c67f0fa30a4c55a47cf96421f3e59987cf873a1f3e07687cf8cae15623e6c18505f11f2e32187cb96661f2e02887cb825e1f2e35787cb96421f2e1ce87cb8d761f2e35f87cb8d521f2e27a87cb8a161f2e2b587cb88be1f2e1c087cb90121f2e21187cb90021f2e3db87cb82321f2e40687cb964a1f2e59387cb965e1f2e30087cb831a1f2e11a87cb832e1f2e17c87cb81e21f2e21e87cb80de1f2e03487cb80e21f2e0be87cb963a1f2e59887cb80961f2e38287cb8dce1f2e37c87cb8d721f2e22687cb8ab21f2e08f873d8be21dea321c0510c8704bc321c6bd0c871abc321cb210c870e74321c6bf0c870784321c3810c8712bc321cb250c871f04321c6010c87190c39ec21f0e7b159c39ec7c70e7b2cbc39ec4450e7b05ec39e47c796661f1e59087c793a21f1e1af87b986661ee645b87b9885a03b239ecb330e7b1a9439ec0490e7b195c39ecb1d0e7b1b9c39ec6f90ab1190e321873d8d6e2aca321c0510c870784321cb330c870e04321c4af0c871f04321c80d0c871af4321c6af0c872c84321c39d0c871aec321c6bf0c871aa4321c4f50c871ee4321c7c70c872cbc321c73d0c87190c3e5cab90f9704843e5c06f0f9703b43e5c657161104865598121964204862f381218336048625b81218f8a0486076812180d204860388121889a04865988121823e048627e81218eea048652081208e7b1f1c39ecb2f0e7b2c9439ec6010e7b078439ec3810e7b04bc39ec73d04b51f1e599857e8e7b2ccc39ec7c70e7b06e439ec1a70e791f1e59987c796421f1e07887c781da1f1e06387c786661f1e32b87c7972e1f1e1af87c784f21f1e1ff87c784d21f1e3e387cb963a1f2e38587cb814e1f2e05287cb8ab21f2651887c986261f2618782f88f8f16443e3c7c50d711cf6592873d96421cf655c873d95661cf62f3873d94fe1cf60cd873d896e1cf63e1873d8f8a1cf6076873d87f21cf61fe873d86c61cf6034873d80e21cf6041873d816e1cf658e873d96621cf6174873d8b6a1cf62f8873d80721cf601a873d8eea1cf6107873d94821cf6458873d84ca1cf63bd873d96821cf639e8b268f8b0ccc3e2c6570f8b0cbc3e2c2c30ee91f0e03787c38eb207223e0c4f10f7f200459347b980a21ee60f087b996661ee61c087b9895e1ee659287b9901a1ee609787b98d7a1ee635787b996421ee61ce87b98d761ee635f87b98d521ee627a87b98a161ee621187b990021ee659387b989e21ee627987b98c021ee63b287b98f6e1ee659787b98ea21ee602587b98e0a1ee602487b9963a1ee637387b98df21ee637987b98d721ee62ac87b983921ee630a87b980de1ee603887b9889a1ee659887b9823e1ee62f88121916204865a0812182421dea3dbcb330f6f27443dbc5d30f6f2c2455a4765834e1d9611a80f08ea32cbc3a8cb250ea32c9c3a8c44f0ea32c843a8c39d0ea3171c3a84753965e1d4e2e3875396421d4e1ce875388021d4e179875385ea1d4e0448753814a09023a8cb250ea3113c3a8cab90ea3179c3a8ca7f0ea32c243a8c1ed0ea3195c3a8c20f0ea310043a8c2f30ea300d43a8c0a90e9f0224174474d8eb2071a3a5c7890f39117e0e7845f83a6117e379845e8e3b180438ec21f02fd1c363b0870d8eea1c360eb870d840a0bb2353c17d0d4f2e0c0c044d780922c72178c5bf0851014659980518d5e01465908051825e01463aa805183ca014636180519046014635e8051873a014635f805189ea014602882f1964a0bc617884d78ace135e26b86a78c8a1a9e1bc86a795521a9e1fc86a788a61a9e15a86a7866617a63c485e98bd21a9e59386a789da2c5226bcb2509af04bc26bc75509af079426bc48b09af1a9c26bc13d09af135c386c7050e1b1edc2f34707916e10a226bc17d09af135c0c047058096096a353c8230d4f1454353cb250d4f13d4353c7850d4f1e24353c7bb0d4f2c9c353c6a715790bc602882f1964a0bc659982f190460bc617887058c8a1c1628a870589ea1c162f387058f121c163dc8705964e1c1655d86a789da1a9e52185968d2f079434bc4e10d2f2d740bf4515964a14563d08a7c85e30144178cb2505e32ccc178c4f505e30bbc178c4ed05e32c9c178c7890bcd0bbe2cb82ef94860d92025c04b05df1d9458e4051966601463b980518d5e)) (q (ReplayFast.packedGroup 6 0x83c184c3090fbb18b45a040a1965e028627680a1964e02865dc80a189d2028609780a1964202861ce80a183c202860f180a183ca02860ef80a18702028640480a184ba028659280a18c0202863ee80a180d2028603180a1963a02862c980a1806a028632e80a1865a02865cb80a187fe02861dd80a1967e02862f380a184b602863ca80a18142083a3eecb2f0fbb03c43eec0ed0fbb07243eec0370fbb00c43eec32d0fbb2e5c3eec3ff0fbb0eec3eec6070fbb2cfc3eec5e70fbb02243eec0450fbb1e543eec4bb0fbb0054107435d84e20d76097835d8d7a0d76357835d96420d761ce835d8d7e0d76599835d8fba0d761ae87e586f21f9648587e587f21f9659787e5865e1f9659887e593fe1f962f387e583361f9618087e3937a109e53c8aba86bb11b41aec75b06bb04bc1aecb2106bb2acc1aec7df06bb291c1aec75706bb0d7421347e1843e2c923a9c46d0ea71d6c3a9c12f0ea72c843a9c7c10ea720243a9c8010ea72c943a9cb270ea7087c3a9c44f0ea704843a9cb310ea727fc3a9c1710ea71d943a9c6cb086502162b3808588da02161368085964202161ce808589ea02161bb80858d4a0216197808587fe02161998085966202164ff8085941a021604287538bce1d4e0cd875386021d4e2ac8753863e1d4e23c875384fe1d4e58b875396321d4e3e0875390121d4e4008753876a1d4e17c8753964a1d4e593875383d21d4e2278753831a1d4e301824680a32c9c028c12f00a30884028c1e100a3123c028c45f00a32c94028c19d0e9500e659980398d7a00e601c80518ace0146028875388da1d4e13687538d5e1d4e5908753873a1d4e35f875389ea1d4e3f0875386f21d4e485875395521d4e558875387fe1d4e1fc8753965e1d4e1998753865e1d4e5988753941a1d4e0428753897e1d4e266875389721d4e3c2875383361d4e3a987e38ab21f8e58b87e3904611e23a9c4ed0ea714fc3a9c6070ea71d4c59347e196661f8635787e196421f861ce87e180a21f8623687e18eb61f8609787e18d7e1f863ef87e18eae1f860e387e183c21f860f284268fbf26f43efca791579093e590824f873a093e236824f8ace093e136824f825e093e1bb824f8d4a093e3ef824f87fe093e196824f8666093e197824f866a093e031824f8eae093e1dd824f9662093e12787e1863e1f864de87e1941a1f8617c87e1957a1f8614b87e1897e1f8606287e1899a1a5a01cc051007309b401cc12f00731af401cc6af00732c8401cc39d00731afc01cc7e100730de401cc90b00732cbc01ccb3300731f7401cc3f900730cbc01ccb31007327fc01cc7850073066c01cc301007326f401ccabb14f100d601c8035806a083a3f0c0510fc311b43f0c75b0fc304bc3f0c6af0fc32c843f0c39d0fc31afc3f0cb330fc32ae43f0cab30fc309fc3f0ca470fc31d5c3f0c1c70fc30784213475780d21d5e03887568fbf03c43efc0ed0fbf00dc3efc32f0fbf2e5c3efcb310fbf0ffc3efca0d0fbf181c3efc08b097d1f7623687dd8eb61f7659087dd873a1f7627a87dd8aba1f762b587dd884e1f7641187dd83ca1f7651f87dd962e1f760e387dd8d861f7653c87dd80d21d5e5988757963a1d5e4ff86b8884f11b4213c75b084f2c84213c4af084f0e04213cb25084f1f04213c801084f2c9c213c44f084f0484213cb31084f27fc213c171084f1d94213c1c7084f10cc213c069084f0c7c28a4171964e05c60e4817180d205c606a8171963a05c612381718d7205c60f4842682432c84090c07102431b0c090c7650391014635e80518d5e01465908051873a014635f805180a20486090817186f205c60b887578ace1d5e1fc83368ea700d43ab433792160cde5588337965e0cde19b835e82e31af40b8c12102e30de40b8c05102e31abc0b8cb2102e30e740b8c6bf02e3242c0b8cb2f02e32ccc0b8c1710ea71a6c3a9c6b70ea710f43a9c35f0ea70ccc3a9c3f90ea715ac3a9c3810ea7108c3a9cb090ea728743a9c7c10ea71d8c3a9c3010ea70c4c17c41718d7e05c635e81718d5e05c65908171873a05c60908171966605c6485817191ee05c647f81718c9205c61bc817180a205c635d81718d5205c60b88753964a1d4e3a987dd87f21f7619987dd8cae1f761af87dd84d21ee23e1c6790f491ee62ac87b98336179a3a3cead0e8f3aa43a3cec70e8f3b0c3a3c7170e8f1c4c3a3cf0b0e8f3c1c3a3c7470f731cbc3dccf7b0e411d4e5998753965e1d4e097875396421d4e1ce875389ea1d4e28587538ad61d4e1c0875388461d4e4008753901a1d4e3e08753964e1d4e30087538ea61ee63b287b9846a1ee60cb87b982fa1ee607887b980921ee603787b980e21ee658e87b9889a1ee659887b98dce1ee637c87b98d721ee62ac87b98ef61ee643f87b98be21ee62b782ec8ea72c9c3a9c44f0ea7108c3a9cb330ea72cbc3a9c12f0ea72c843a9c7c30ea717a43a9cb1d0ea72d543a9c0490ea707243a9c7530f731f1422445e9964e17a622785e98de617a60e485e981aa17a612385e983da1e120b8c6bf02e31af40b8c6af02e32c840b8c39d02e32ccc0b8c90b02e32cbc0b8c37902e319140b8c12f02e320240b8c38102e315ac0b8c1e102e30fe40b8c33302e30cbc0b8c35f02e326f40b8caa502e31f3c0b8c1710bd313d42f4c4530bd317a415a46438f72) (q (ReplayFast.packedGroup 6 0x2c5c2cacaa50f55164e138859388be164e0e3859380d2164e58e85938dce164e2ac8593962e164e552859394f2164e3d585938d72164e44585938c4e1dea0b8c37902e309c40b8cb2102e30e740b8c1710b270fe42c9c6570f7105c61388171825e05c65908171873a05c628581718ad605c62578171870205c659281718f8205c640081718c0205c65938171889e05c62c981718ab205c650e81718dc605c630881718eca05c22c9cb270b2713cc2c9c4230b272c842c9c39d0b2713d42c9c67f0b2718542c9caa50b272c642c9c6670b271c2c2c9cb1d0b271bcc2c9c6b90b2717a42c9c1210b27189c2c9cb310b27222c3bd42ef96660bbe1778593965e15fa2a0c56b0a831edc1c042ef80320bbe59982ef80720bbe1ae82ef84e20bbe09782ef8d7a0bbe35782ef96420bbe35f82ef89ea0bbe2a082ef8b260bbe3aa82ef90460bbe0f282ef85de165636185958916165659285958c021652308c12f0c230c4c308c6e70c230be4308cb1d0c2310f4308c04902f91656598859583ca16561388595825e165655c8595956616563dc85958bce165653d85958d6e16565258595962616560cd859582fa165625b8595809216563828595963a16560b085958b2a1846423861185da184643f8611840618422c9c5930f9f0e043e7c1e10f9f04bc3e7cab90f9f2acc3e7c7df0f9f29f43e7c6b70f9f1f3c3e947d1843605fa2c9cb210b270e742c9c7c10b2720242c9c8010b272c942c9cb270b2718042c9c4f30b27113c041cab901071ee4041ca7f0107195c041c03501070fe4041c3630107020c1744541803215065998541807215061ae854184e2150609785418d5e150659085418d76150635f85418d7a1506354854189ea150628585418a82164e3aa85939046164e0f285938ee6164e361859388be164e0e385939662164e0348593963a164e37385938b261f4642387d18ab21f4612d87d196261f4658b87d183f61f4653c87d18d721f4631387d18ef61f4643f87d18be2187630e82ec8a8315ac2a0c3810a831f042a0c8010a8315ac2a0c4af0a832c942a0c6010a811d461dc8751877e2cfa2a0c56b0a8312bc2a0cb270a8313cc2a0c3810a831edc2a0c7d10a83142c2a0c2710a832c842a0c39d0a8313d42a0c7b90a8318542a0c5e70a83066c2a0c3010a8315043a8c6270ea308d43a8c77b0ea303c43a8c88b085915065928541964e150622785419572150653f8541964215062f38541842e150655985418d6e1506097854188be15060b4875080331af400cc6af00332c8400cc39d00331afc00ccbb9003300642a0c3790a830ffc2a047479d6e1d1e4418eb486133a54184ce9106131d0c3a340199666006600c8309965e15fa00ccb33003300e400cc30900331d5400c47dd8c0e0ffa050c3fd01431974050c53500690066050801988d6006659880198a2e00662768019964e00665dc801989d2006627580199666006601c801986ba00661388019825e006635e80198d5e00665908019873a006635f801989ea006655c80199566006635b8019861200660f28019948600663b98019949600663c28019833600663c480198f2600663ca8019896e006659280198c0200660be8019809600660248019809e00661338019963a0066423801985da006643f80198c6a00663bd8019841200660ce8019803a00661fe8019876e0062184cab3061326f4184cab9061329fc184c4ed06132c9c184cbb906130d74184c6bf06130b0c184c38106130784184c78506131e243f642c389da0b0e59382c397720b0e27482c389d60b0e35e82c38d5e0b0e59082c3873a0b0e35d82c38d7e0b0e35482c3901a0b0e40482c384ba0b0e59282c38c020b0e01a82c38cba0b0e5cb82c38cae0b0e1ff82c387620b0e38582c38bce0b0e58e82c38f2a0b0e3eb82c38faa0b0e2ca82c38b260b0e2c782c38d720b0e10782c384b60b0e1618309943e0c22050c4ed01432c9c050cbb9014313a4050c03901430d74050c6bd01431abc050cb2101430e74050c6bf014313d4050c0a10fbb0de43eec90b0fbb23fc3eec8f70fbb0ffc3eec3f90fbb2cbc3eec5350fbb14fc3eec32f0fbb179c3eecb310fbb1e243eec7930fbb2c943eec2ed0fbb18043eec0350fbb181c3eec08b0fbb12fc3e5c93315f5028635e80a18d5e028659080a1873a02865dc80a189d6028659980a18d7e02862bf80a1965e028605087cb8de61f2e58e87cb81261f2e04a87cb8e161f2e30387cb86d60ffa050cb3301431af4050c6af01432c84050cab3014326f4050c6b701432ae4050ca7f014315fc050c4ed01432c9c050c03901430d74050c271014304bc050c6bf014313d4050c0a10f97117c3e5c1c70f971b0c3e5c19d0f9701bc3e5c0690f972cc43e5cb1d0f97164c3e5c58f0f971ae43e5c8470f97096c3e5c2010f971f2c3eec8230fbb290c3eec58b0fbb1dec3eec87f05d91f2e59987cb95721f2e53f87cb8afe1f2e59787cb97721f2e27687cb80721f2e1ae87cb8d7e1f2e27a87cb8fba1f2e3ce87cb87021f2e3e587ed964a1f9610d848e8fbb13b43eecb270fbb2ee43eec4e90fbb1af43eec6af0fbb2c843eec39d0fbb1aec3eec6bf0fbb1aa43eec80d0fbb20243eec25d0fbb2c943eec6010fbb00d43eec65d0fbb179c3eec6570fbb1e543eec7d70fbb0b0c3eeca1f0fbb) (ReplayFast.packedGroup 6 0x10e1fc8043808604de2ac8137826e0cde04883378d360cde59283378f8e0cde3008337965e0cde0bf83378c720cde10d833789a22c9a021cb2100870e74021c3fd008713d4021c4ed008714d4021c53f00870cdc021c46d00871f1c021cb2f00871974021c0b30087010c1aec03b06bb076c1aec21506bb083c1aecb7d16490cde2768337964e0cde1fe83378a7e0cde29a833787f20cde2458337839e0cde2d58337833a0cde597833784660cde32e8337964a0cde300826485870fb4161cb1d05871be4161c6e705870054161c6bf05871abc161c6bd05872c84161c39d058715e4161c1e105870794161c38105870b0c19bc379066f0fe419bc333066f0bbc19bc9bd066f1d5c19bc6570ab10bbe14b8aba85872c84161c39d058715e4161c07105872cc4161c0f3058715fc161c4b705872cbc161c9ff05871564161c8010587195c161c65b164d099602182658076083a12ec045167d00460088b3e849f012c0be4233964e08ce27a823390121d2a00ac6bf002b1abc00acb21002b0e7400ac579002b01bc00ac0f3002b04bc00ac6bb002b1aa400ac4f5002b157400ac50b002b2ccc00ac0150467208c119c77704671e0c119c77304671b0c119c1cf04670fb4119cb31046708d4119cb1d04672c9c119c29904671b9c119c6f904670674119c55904671e94119cb1304672c5c119c679046707ec119ca7904670bb4119c75704670c04119c8ff0467211c119c4fd0ef5005635e80158ad6005635780158d7e00561c08015895e00563e080159002005659280158c020056593801587da00565908015873a005607980158162005611a8015846600562b580158aba00562578015964a00561c0801584ca005659980158a1600562848015818e00562bc8015825e005658e80158dce005637c80158de600562ac8015824200560e780159662005604880158c2a00562e980158cfe005634d801586660056597801587c200562008015802a093e16282e8802b2c7400acb31002b2c8400ac39d002b15e400ac067002b1be400ac6e7002b156400ac0f3002b08cc00ac0ad002b008c00ac06f002b13d400ac317002b0d5c00ac84b002b179c00ac015049f1924127caa5049f23dc127c44d049f2c64127c16f02d325b4176401583be005655c80158bce005653f8015842e0056107801582d2005617a801580ea005600a8b3e81232ccc048cbd501231d5c048c9bd08f1023e4e8808f956a023e2a0808f94f21752042c7c1010b2024042c801010b2c94042cb27010b1804042c44f010b08cc042c2c5010b0ffc042c08f010b02441074051964201461ce8051809201461b58051966601462ac80518bae0146199805187f2014620080518a16014605280518b1a01465098051916e014634d82f480732ee43ee4019825e00663578019964200661ce80198d7e006627a8019807200661388019803201462b38051966601460288085810a093e3aa824f9046093e0f2824f8d86093e245824f9662093e127825d965e0976222825d8e3a0976592825d8f7204da127cb21049f20ec127c837049f2c74127cb55049f03c4127c1d1049f031c127c235049f1c2c127cb27049f0a64127c31d049f0674127c7c305d9021635780858d7a021635f80858072021600c80859666021602880858ace02161388085964202161ce8085810a093e597824f849e0976590825d873a1f1a127c12f049f2c84127c75b049f11b4127c753049f0e04127c1e1049f1b0c127c1c7049f2cc4127c0690cd102165908085873a02163528085810a093e32b87b880a31abc028c6bd00a31afc028c03900a30064028c56700a304bc028cb2100a30e74028c4eb00a313a4028c4ed00a32c9c028c24f00a30de4028c3ff00a30ec4028c70b00a32c74028c6f300a3014412ec1e504bb1b0c12ecb3104bb20ec12ecb2f04bb111412ec71d04bb2c9412ec7890bcd014635780519642014635e8051873a01462b380518d7e01461bc805187f20146028825d88da0cda028c4ed00a3159c028c27100a32c84028c4f500a30974028424f89d6093e357824f8d7a093e35f824f8072093e00c824f8ace093e097824f9642093e1ce824f849e0b0e3aa82c383ca0b0e36182c396620b0e17782c3965e0b0e161835d90760d76367835d812a2c72177c4ed05df2c9c177c4e905df04bc177c44505df1c74177cb2505df1e243c2424f89d6093e357824f8d7a093e35f824f8072093e00c824f8ace093e097824f9642093e1ce824f849e0bbe59782ef85860bbe36782ef812a0bbe58e82ef8de60bbe41d82ef96620bbe36182ef83c20bbe12e838085872c84161c093058700dc161cb1d058703c4161c83b08590146028838084bb13b412ecb2704bb13a412ec80904bb0974161cb250587087c161c60105870dfc3c2424f89d2093e357824f8d7a093e35f824f8072093e00c824f9666093e2b3824f9642093e1ce824f86ee093e352824f849e0b0e1ff82c386660b0e29a82c38a7e0b0e1af82c3937a0b0e16182ef870205c6110817183c20a8200cc039003309c400cc12f00331af400cc6af00332c8400cc39d00331afc00cc4f500330d7400ccb33003300640b8c2ef02e30de40b8c90b02e32cbc0b8c1710b271d542c9c8230b2707942c9c6c30b272cc42c9c5930bd3142c2f4c3f90bd30ccc2f4c7b90b2b))))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc011c78300470054011c00700471af4011c6af00472c84011c39d00471afc011c023015702ac0b9c6f302e71b8c0b9c5d702e72c740b9c33302e7010c0b9c3f902e703b40b9c23b02e708d40b9c22902e7171c0b9c06b02e72cbc09bc8b7166102ae01180ab966602ae3c180ab802a02ae00380ab825e02ae35e80ab8d5e02ae59080ab873a02ae35f80ab88ce02ae0f080ab8eca02ae09080ab803202ae25780ab839202ae59880ab964a02ae03480ab889e02ae58e80ab8dce02ae0a080ab8ab202ae2e380ab8122023e32b83f880472ccc011c78300470054011c007004704bc011c6bd00471afc011c6af00471424011c50b004715ac011c019004712bc011cb250047113c011c023011f1bcc047c6e3011f2c74047c085011f2cbc047c443011f0abc21040859216023a021c6af00872c84021c39d00871afc021c6990705008e0038023825e008e5908023873a008e090802383c6008e0ef80238eca008e59880238392008e034802380c6008e58e80238dce008e0a080238ab2008e22180238b8e008e04880238842008e32b80238ba6008e15580238802008e12080238766008e1d78023814a008e59f8023808a0bd200cc8010701005600c8015802a008e379802387da2c7200ec5590c29005659980158d7a005600a801d8ace0076357801d964200761ce801d8d7e007600c801d81e600762bc801d80460076063801d825e007627a801d87da0076038801d80ce007658e801d96620076373801d8df20076021801d86660076042801d89160076055801d803a04de5928137843e04de30081378e3a04de0c081378d6e04de2228137809604de5978137907604de214813786f204de1ff813780ca04de0b98137867204de2618137867604de1a98137870e04de01c81378a7e04de29a8136803b0ccc00ec39d003b031c00ec567003b00740edc4f503b720240edc1db0533043c14cc0b305330ffc14cc0650533031414cc6a7053305cc14cc4c305331b3c14cc2e905330ed4127c559162505ce5988173963a05ce425817385ce05ce1608173867205ce163833c815713d4055c4ed015708d4055c1cf01571564055c46d01571854055c7ab0157208c055cb17154d021635780859642021603880859662021635f80858d7a02160f0808583ca02160dc8085810a02ae59384d0810b159c042c0c7010b0e74042c0b1010b1564042c381010b1854042c08501572834055c45d05d1010e58e80438df2010e37380438d5e010e590804380e2010e59880438d7a010e2b3804380de010e1ce80438d7e010e35480438d4a010e1fc804386c6010e597804386f2010e1b98043884a010e0878043916e010e41d80438b7e010e12d80438c06010e00180438076010e01f804383b6010e3b480438852010e226804383fe010e08f80438c7a010e4df80438c7e010e3ab80438602010e1e280438ce2010e4428388803b015400ec0ab0be5005600c8015802a0076379801d87da2c7200acb33002b006400ac015003b1af400ec6af003b2c8400ec39d003b1afc00ec0f3003b15e400ec023003b01bc00ec12f003b1aec00ec6a9003b13d400ec3ed003b01c400ec067003b2c7400ecb31003b1b9c00ec6f9003b0b0c00ec48b003b010c00ec823003b1dcc00ec173003b0ccc00ec141003b0cb400ecb97003b0ffc00ec055003b093c00ec0c5003b156400ecb17003b2c4c00eca79003b29ec00ec96d003b1d5c00ec301003b1eac00ec595003b007414cc6b705331dec14cc17d053317c414cc4fd0533012c14cc8470533187412d424f8d7a093e357824f9642093e1ce824f8d7e093e1f6824f963a093e2bc824f80e2093e598824f8282093e5cb824f87fe093e411824f8916093e079824f89ea093e276824f85c6093e1d8824f8a6a093e29f824f826e093e01c824f862e093e12782998a2e0a66288829989b20a66173829985ca05f2127c4f5049f1abc127cb21049f13b4127c6bd049f0e74127c6bf049f2e5c127c3ff049f14d4127c53f049f04dc127c823049f0a64127cb27049f073c127c19d049f08cc127c7a5049f1e74127c679049f1e541274141965e05064858140849f1af4127c6af049f2c84127c39d049f1afc127cb97049f0ffc127c039049f14d4127c53f049f0c5c127c20f049f0bb4127c8f7049f18cc127cab3049f096c127c6b7049d0b8e59382e38c020b8e09e82e3964a0b8e3c482e384660b8e3c782e3803a0b8e541830082e71abc0b9c6bd02e71afc0b9c6bb02e700640b9c01502e72ccc0b9c3ed02e72c740b9c12f02e72c840b9c39d02e703cc0b9c57902e71b9c0b9c2c302e7010c0b9c82302e7122c0b9c6f902e701c40b9cb3102e701bc0b9c0c702e713d40b9c3f902e70ff40b9c36302e70de40b9c14102e718e40b9c37102e72c9c0b9c2e902e702cc0b9c1db02e71e940b9c4c502e72c940b9c19d02e718040b9c1cf02e72ae40b9cab302e712dc0b9c51702e711b40b9ca7f02e7290c0b9ca4b02e70b8c0b9c13702e718ec0b9c77502e714fc0b94141965e050641d814193a205062df8706826f02cc09bc1db04c90316062813782820be2021c6f900871b9c021cb2100870e74021c579008701c4021cb31008703cc021c043026f0ccc09bc559026f024430a4043825e010e24580439642010e03880439662010e1ce804389ea) (ReplayFast.packedGroup 6 0x146506835e80470054011c12f00470064011c4410047120c011c46700471084011cb3300471af4011c6bf00471abc011c08300470ccc011c02300a32cc4028c32f00a30ae4028cb2f00a32744028c90b05e1008e0978023802a008e00380238032008e599802388ce008e35e80238d5e008e5908023873a008e2b380238906008e25f802380a2008e35f80238882008e27a8023941a008e0a08023804602161bb80858122021629a8085823e02163f084e68107159c041cb2101070e74041c6a5010703b4041c141085901463578051964201461ce80518d7e014627a805189da014609080519662014650680518046014658e8051808601460348051846a0722011c6bd00471abc011cb2100470e74011c6bf00471b9c011c14100471564011c6a500470ccc011c65700471eac011c8230cf9006600a8019800e00663578019964200665998019810a006600c80238de6008e3718023963a008e0348022807318e404740238eee014200cc0850033008c00ccb330033005400cc0d30033032c00cc007003304bc00cc6bd00331abc00ccb2100330e7400cc6bb00331afc00cc6a9003313d400cc6c30033119c00cc45f00332cc400cc1c70033009400cc0690033019c00ccb1d00331b9c00cc1410033110c00cc091003302dc00cc08300332c9c00cc0190073208c01cc773007300e4050c38701431564050c6cd0143141c050c59701431a3c050cb13014329e4050ca7b01430694050cb2501430ee4050c96d01430efc050c75701430c04050c13f0143189c050c77b014305f4050c79d0143068c050c5f10143012c050c79501431e4c050c05d0143083c050c2ed014318b4050c8ff04b500e635e80398d7e00e63578039964200e61ce8039812200e6221803988ce00e629a8039876e00e61dd80398a7e00e60508039972e00e608f8039964a00e609f803982fa00e617380398072108208fcb27023f1e243c240198106006659380198d7a006635f80198d5e00665908019873a006604280199666006609780198046006636180199662006600a801988ce00660e3801980d2006658e801982820066048801988860066373801980ce006622f8019804a0066003801989ea006608f80198ab2006600c81db9002076e2cb81db9626076e59281db8772076e1df81db827e1f4208fc6bf023f1af408fc6af023f2c8408fc39d023f005408fcb33023f008c08fc085023f04bc08fc467023f117c08fc1c7023f009408fc069023f2c7408fc6e7023f1b0c08fcb31023f050408fc443023f024408fc083023f019c08fc06f023f001c08fc535023f0edc08fc3bb023f14fc08fc0a1023f0ccc08fcb97023f0bbc08fc9bd023f1d5c08fc301023f189c08fc7c5023f08cc08fc84b023f2c9408fc421023f04fc01cc48d007300e408fc265023f00d41c140a1964202861ce80a18122028629f80a1877602861db80a18a6a02861fc80a18cba02861bc80a1896e028631380a18466028659280a1827e0286050811f84ca03ca041c6bd01071afc041c6af01072c84041c39d01070214041cb33010704bc041c02301071b0c041cb3101070054041c4670107071c041c06901072c74041c14101070244041c0b70107110c041c6e70107019c041c45f01070094041c007010713d4041c4ed010708d4041c2250107061c041c38301071564041c59701072c94041c083023f208c08fcb13023f0ee408fc3bf023f1d4408fc13f0ce902461ff8091972e0ff2041cb2501072c84041c06901072c74041c6e701071564041c0910107195c041c3f901070d8c041c37901070dc4041cab90107020c08fc2e9023f29fc08fcb7d0b4d02165998085802a021600380858d5e02165908085823e021637980858dc602163bb80858bae021658e80858156021604281db8666076e02181db964e076e59781db8c72076e02481db8886076e15782f2823f157408fc50b023f142408fc023023f2ccc08fc015023f001c08fc12f023f1abc08fcb21023f1aec08fc6a9023f13d408fc1c7023f1b0c08fc1cf023f01bc08fc069023f2cc408fcb1d023f050408fc6e7023f110c08fc559023f108408fc84b023f047c0edcb2703b702ac0edc80103b71dcc0edcb1303b72c5c0edc1fb03b729e40edc75703b70c040edc62703b71dec0edc79d03b721fc0edc79303b70bb40edc8ff09f9047e357811f9642047e097811f8046047e361811f9662047e285811f838e047e034811f963a047e00a811f8a12047e599811f8282047e221811f8842047e425811f8aba047e003811f8dce047e2ac811f80de047e0e7811f8d76047e354811f89ea047e0cb811f83b6047e411811f8ee6047e589811f962e047e0fd811f94f2047e3ab811f8602047e3bd811f90fe047e2f8811f8b6a047e226811f823e08ee2b7823b84b608a647f82ec83b71abc0edcb2103b701a40edcb1d03b71b9c0edc06f03b715ac0edc6bb03b71aa40edc4f503b70e040edc09103b720340edc42303b70c040edc77b03b721fc0edc5f103b716d40edc44d03b7047c0edc56f03b7096c0b9c8ff0dfd01460218051818e014635e80518d5e01465908051873a014635f805184de014607680518e160146199805180a205ce597817393a205ce4858173852e2ad2055c56b0031008e01180ab964e02ae59980ab8f0602ae0f080188047)) (q (ReplayFast.packedGroup 6 0x67459347e1900220d23eeca7b156911de53e84768fa724143e9c911070d190e45f86428fa332543e8c09d192d1f3e27a852e8f8f39bc3e3c2b11ce1090e1218b268137026c3e3c09f05d11f1658e87c5854e009a339cb3b0ce70e7425f44c588da13165088b3a870f0cbc1c3c39b07f10d4e65d83538ce632e20b2c16506a705bc262433b870e0cee1a9833a8f8712841bd47b98f261e12388c4410e211ede22087b7887610ca2c1cb270b0707a42c147a58ada04a64a6812982522cc23c1cea51d7d1dd60ca80208ecb3a0c3b2cb951d011d567378755857639c2336ccbb0cdb19b465c47539b7e375a0cecd65033b06746b1474f83921d3e251874f831a0be2094c32f025319d4094c94307f10386070812988c604a617c8129831a04a609481d08e9b3adc3a6cb9b1d69116e22d8b108af70d142bdc57b07211d2e737874b908639c23a0cb330e830c043a0c5590e8326fc3d5473b93921cee420876e85eb0bd439dcb9309750afe59882bf963a0afe42582be8e2310ec17c42d59d060b5616a8e808afb0d142bec57d07211c1e0328b3e8cfb375c33e47058ab219fa352c0630d4b02d407a45df8cea177e49f85df9286177e2ef8b308d330ac4013467d8d661b7a33ac3a50ceb253c33acb210ceb0e6c598466994fa2aea333c9bd0f5519964de866595062aea330cb3b0cc32b0c21c43199ec60c664b48f648213042418c465b854a0c4232cca050cb3286418045d78e22175a31fc32b080117562ea8b3a8c7b029c10a41a1898a06863d281a18342047a313c1610c4f07c41764625957e0c022f9cd350be704f469945e99ec617a67b285e9875a17a61da82e88baf1c2418045d5958618322d3c5a71675171e2348b3088e33ef4238c4711f75171653d85c58d822ae22d3c6830c19164e33785938cca0bb22c1c18d0041150e32c85428aaf1cd43a442a99cde0aa61548e708a9735942a5c1971ac5150e3308b408a832b242a0ca03087114d61be8535842e2c9a284cb210a13180c0794507825a141e09285078c02141e050817889fb1d0427ec73b06010b4e1698b2e89d724e4275c8470ebd13a603784e981c613a659084e9874a1a32216cb2f085b17d4216c5fd085b2c74216cb3106c301241b042d793a610b2098cb4f026304c416b44d9809613662de8178851f0a3c20b44c39642130e1e9857088cb304c232c04b1829117e6da845f83da36da22cceb708b33ad422cc38908b3220c22cc61b08b3189417643899d6e0e2675a83898712116643e8b4088a33ef4228c5431f7510b635b842d93a210b61fe842d883e2cba0a4cd350293052469943fd82ee0ff65be817c87db04bc3b543e1964e0f860c683e183d2091a1e2c48d059b0aac210401b859a006a168cb2f05a30bd4168c2f305a30b443a742c783260b1a1d9c5bf0c9505464b184588147194404ec0a3013b0274174407786660d7a030c07700c32c94030c0b500c3180c030c2c500c301840a8c151167d0e0e598838380da0e0a05dccbb017702ec65c43899d6e0e264448eb485b33a0c16cc2d91d010e0e2c18b30802b0054591436794fa0d9e2cb836794862aea0ccc19b033306643ce436584d20d7a1aec19b06bb063c3c7405180a219fa19ec333067b0cbc19ec35f066f274459742f193a20d92177c19f0f410b8e59082e380e20b8e19780ec858f018c0e442118c02084215aca7d05690b0e037874c85832cbc160c5bf058320ec21442b993860ae64e68300853329f459242658ab21eaa127c0890c0508ee4ff830084673d8c119c0c71ec9076e7de81db8aae3eea069c0d31639069655981a584fe2ae208fc301023f156408f41a394362bea0b4c90b0afd048659281218766048609f82c4823f29e458b40d38b7e152a00ac0150ed5031e4b981688143110c050c43d05f1023e7de808f94623eea042c2f9010b1804042c43d02f9020e4e3845080a32f5423c40438d4a2cba011c2e900471094011c3b507fd005635e80158d5e00565908015873a005635f8015802a008e37580238dc2008e3768023963a008e03480238046010e2b3804381da010e021805188da014659980518efa0146199801c80871abc021c6bf00871af4021c01500872c84021c39d0087008c021c56700871bac021cb1d00870fb4021c0930087010c028c0c700a30254028c6cf00a31c2c028c42500a30ffc028c3b500a31bb4028c6e100a313d4028c13500a318dc028c76500a32c9c028c80100a3093c5994023802a008e3758023963a008e35780239642008e35f80238d7a008e1ce802380d2008e37680238dc2008e011805181da0146599805193a601463be805186660bba011cb2100470e74011c50b00470d9c011c135004718dc011c765164d006649982ec802b2ccc00ac01500330064011c4410047120c011c12f00471afc011c6bd00471abc011c02300a31bcc028c6e300a32c74028c05101072cc4041c46501070adc2104051964201463bb8051800e0146509805180a2020e1998083800e175a028c39d00a31a94028cb2f00a32744028c8b700a329642ac40239666008e00a80238032008e22080238906008e35e80238ace008e09780238d5e008e5908023873a008e35f802388ce008e2108023897e008e0118051963a01462e28051856e01460348051965e014659880518b3e01464e880518c86) (q (ReplayFast.packedGroup 6 0x19422ebc0090bad222623f868c81d701bc075488780da2cc2442c1ad1681220e0f2888383c2105a075c3a501d703ac34648818862074243ec44b10fb0e74346487b9d3a21ee3b28e9a90f32cec43cc46b10f30e6425f48778ab2083243ac5bf10eb170443acb2f10e711140bb410d821a2c7a431c4ed0d291efe27987be903304dc1af46bf88d62cc2262c4c5166513de58f84f791ee13de317865089df13bc7df406180aa01821a0c4f7068100a60148d5c8ceb00a46ad407380e620621d3c675074f0e9c59d410d8d7e04360868b2881c301b40704121875e048234bc77d0d2d007600e8b328c231b843084437886e2c822b1c863164108762b1821c8aa7154c5944839844220e2420c841163d13ae47c84ea80ef131403b46c9941e1b22239c25908e50b0e09782c280a3014459940838df2020a2bec57d163921c61bb88718fee2cba437c1ed00410e361c6886f8bfe21be05b83fe90db128417c486b963a21ae2fb859a8477282411d4869941a178a122cea5048b3a9c122c2451d391e0e74587828b8707bc55d4551963a15462e1855090cf2ca4433c77d082d21960958b1c85ef0aa417bc2f71661218e357868c90c31604430c0e5038d144e289886189ea10e242ec7311ef9216e594885b8d7a105a42cc1e110b30fb40bb48578d7a192a3c3cb290f0f20243d6477996761de624f85e2842308445924767888e1d9e10385e285730ae455e42459d3609163b283d682bf057c1224449964a11263268786873f1de41cfcbcd0ecd0bbe1cf82ef8eee2cca15acb25056b29f415ac2ef05690e7e59d839f90ae0e7e21c839f957e0e7e1cf84498ed6112642c8449938611262248b2290b3242c42ccabd10b32bf42e948579676215e5078b32816702cc1a3439f96760e7e1cf8857941e2cca382c60103050e7e357839f8d7e0e7e382839f92220e7e597839f86ee0e7e1b5839f86e20e7e1cf88579676215e21c88579592215e0d288579646215e224876a90ab104c42ac4e510ab3c1c424c71310931044424c74d1d7d0e7e590839f873e21265908849964e212630188499092215658e885580d203c2429c40110a72eb41fc470596761c1638288539662214e50d88539646214e2238853957e214e42988558eee2cca429c76b10a7108c224485194f6214647b8ab88e0b1c14428c7771665213e1da884e856b0ad4592484f875a213e063884f80060ba2426c04f027d212659188458de61e8a382c76b0e0b2cec382c705164518f6054863c8cb32cec32cc659108b0c04422cabf08711c1637987058dea1c163718705963a1c161b087058d6e1c12420c6af0c950d861b08b2e807700ec174483f83c20a52336c4651665030665d80c19972030633680c181822c9a41ecf79103713dc7e043eb87d6206a417c421105f0adc58e42bb85762c72399cd650e671ccc6b144e59e161396272882f8e5e20ba41cc21b10732c9441cc477163d20ce4858b1e8eab2c8c3aac6f30ed50aa63aa82a985522c72418c4e51063102c417cf7b0e4120b669a882d8bae34ca22fcdb508bf36dc22fc45f105b1e54593482b964a20ae3cc882b97961e1a413c60b104f0c54413c31b104f01bc413c59b104f210c58e413788d604de09b8b32800b1884002439784960a8207ac39701e9087610e848e9043198c410c66b01850e5e1cb8602800b18cc002c0050139207e4ee881f92162aca40ec33316651ab623086ac8fe71a343f9c15d0ba11fc641a874b84b20a82296c6b70a5b1324559451f8a5a2cea282ca7b0a0b25cc282cac316290ece1d98b1e88cb0ccc232c8b907f10c263f883098fe60c22203c7f3080f1d2c203c465080d102e3f9840a893b1fcc24e450188ca14063a5850486ab1d2c1aac4650a010c8e3a5832388ca0c8a00fc01f06a9140e00f851e89631194258c74b0a050c2e232830a879b11941e643f188ca12c21a7c465069d0e863a583a0861b1194186407380e60fc2342c4650d0910263f9840886431d2c190c465064113963f984e489ff1fc427f440d8e961032390c7f10e4113de3f884f689df1fc427747458fe61d12397c7f30e5d1cc63f9873087b311941ecc74b07b10f2e3a583cb88ca0f2a129c46504a71d2c12943c188ca0f063a583c090371d2c69548198e9634b2014c0291a8d193e1cd864f8c9e0e7a236c55908d90e7e1cf8819873a178a0aec15d103308241764817941e205e26281c6889f2024227c801089f2c94227c44f164d1c165998705941e1c12012c1c7004b073c012c025102f017459f446d88da19fa40acb21102b0f4c349481380da1682408c8f710232a1455c480b84b2202e3418472900f22e459948058c6a200e440880390f22d023ffca7d16211fee59187fb8f121e123fcc06f0ff317f40e347cd85621f3641e8b2e831306243e647f7963e1fde09587f787662c723faceb70feb221c75a4537824a14de09682f887bf20dc3af43d18e1e0f4620783598e9a14da00fc029003f0f7c00fcd4b003f007c1accd3306b32dfc69a407388ca01ce039835999a60d66668835986b20f423a6cecf0e9b1d3476847f39e721fce1bc8f3a8fe32ccc3f8cfb30fe313147d8402980521d2e690874b825e348a00fcd45003d0f4634283d08e1334d4384c7091a650aa6154874b8e962cba3f7c20705d91fb60bf87ed96ba06020cec54b033b) (ReplayFast.packedGroup 6 0x234c204432185b60c86470832086970aa41a5473791a61d121ecc8e107b10f2e47083cb85b60f2a129c2db04a7238412946dd85521b721e0c8e107830b6c1e043a385b60e8a00fc01f0e6f0b6c39b454785b6151e00f854692130b6c6df4907855239e2481c8d31e0500a60148d7480e701cc6a14901805235da47cc2db1b8523d616d8dc691e30aa473d48ef855239f2465c8d31e0d19e64698f0a8aaf01cc6a0443f9f8e155a1e8cea907a33a2c1e8cec907a10abe65d82af817619e2099c483026710fc099c2af0267119c099c1330841154e177855281eb03d42bc4855992a0c2a399c8010b4310c459340e58956039607285fe89cb2cec272c4f509cb10e4272c4c509cb283c2d041fb964607ea184c8d306133a54184ce9106133abc184cec706131c5c184c00106131394184c3090e673c1c399c87b119519d62838b2e8aff083417645038bc21e9a22fc9010afd0f4675282f791a60bda1a7c58507a10d1e039834791c20d1e16d834785520d1e46983479a820d1e6ab83479ae20d1e29d83479b860d1e6ed83478da20d1e1e683478a360d1e1f583479a7a0d1e6a983479ada0d1e29c83479b7e0d1e6eb83478d660d1e1fa83478dfa0d1e73d8347964e0d1e708834781760d1e36f834786160d1e37b8347869a0d1e73c8347881a0d1e74883478a4e0d1e754834787460d1e76483478a520d1e00083478a620d1e1a583479d4a0bde762885481832c9c060c0b10b4500fe1a7803f861600fe1c8803f997600fe65c803f818200fe01f82f7868e2c8217ac2f5165d007e014801f8a06007e17b801f964e007e00f845f8e6635f217bc02905ef152c281402980e600a601482f79a820bde17b845f82922c9217bc07305ef00a417bcd4105ef19d417bc69d1a950b6e22f8b2285530bdc154cb2f05530aa416dc2db1661140e6ba85028c0f1574303c607012123b61fe88ed824e1c422edc5db165123ae39388eb80960ff225ec77d08310cc659d83318aba12f2195c32b06630cc459f48e9898a23a623584468573242c15c407380e6238667e88e1821a33ea45ac3cd116b146c45ac3dd116b334445ac0bb06151f1e46987c79d3a1f1e74a87c79d5a1f1e59787c796461f1e22f87c79b9e1f1e3a187c786121f1e73c87c79d8e1f1e37b87c78e2e1f1e36f87c789ca1f1e35987c79e0e1f1e6eb87c78e261f1e6df87c79d861f1e29c87c79d521f1e6b687c79d1e1f1e6b287c79ac61f1e16c88b48ea7234c3a9cb230ea7117c3a9cdcf0ea735b43a9c3c70ea7370c3a9cddb0ea71b443a9c6e50ea71bf43a9ce7b0ea70c243a9ce790ea71bdc3a9c6df0ea7149c3a9c6b30ea70f0c3a942db85b61f1e3e38b1c910f2c8c443c7890f09053e38588e0825304a40a7c8e3029f2cbc0a7c14f110f0884443cab9110f086c443cb2514f9184e3098890825313d4094c8e302532cbc094cb8102530884094c21b02532c94094c76b02532c7c094cb230253221c094cb1d02531b9c094c12f02532cec094c43902531834094c47d02531314094cb3302530b0c094c5b302531b1c094c811025312dc094cb21025310dc094c379025304340944887825e221e4438b3a91cf1eec3284887919e221e21c8887910e2cca472c7890f09221e443881691c72c7c471c22111c705a459948e1873a03da0fdc78d0f0900f60fd803c91bf04342d84551963a154637585508cf319e459348dd8a9635b23b2ce950ecb3ab43b2ceaf0ecb3a6c3b2c7651d1d20f6397883d8e6220f67bd883c88f3079423c48db959e0c0246cc81b11b31ac446cc34311b31c5480248d788fe2cc2456c4690861112e22588ac91ab187c061473b8df21cea420c5bf1081210e5998843916e210e506835e839b0c540e6c11b03990aee42182ba91a73bec469c81d1df122fe22288be8f9f13143e7cae30f9d22fe45f8b3291a317dc35f48bf917e2cba19ec33d16650426084831091672c84459c68d116722cc2b842b38bc60ace159860c919f2cec467c60d119f2f5c21c45418a822cea466c0ff119b071c466c0dd0b01232e74588cb8e26232e7558ec2919313b429748c78eee20d2453c905114f0de4453c90b114f2cbc453c56b114f0e6445347c591ee2c7a26bc4d70f89231623088c589e217fa461cb1f118723dc461c6511187080455c48c18496230653e8b24917b24145594219964a086610c88bd971a084a45ac19105f122ce4a483d291631ae43d748af898a22be50685fe915b0e94456c39d0ac522ae1d288ab929a17fa01dc0bf007702a401d428f821a0a3e0f2828e915318043f648a7865e0fe2452cab9114b29fc10a48a388c210ca450c1e5114307843d3489f836608fa1bdc32d06f70ebc200409f964a027e09f809f86f6027e109809f84be027e04f8b3e908b29f455c4215964a085605182148baf21145914333809221ca021c333008722e4021c8b70085113e2eb813c85070a0c227c1e5089f113c1c0489d850622760f28416850b0434142c2850f59215e58f8857920a215a44dc06f113701c4346439f873e2cba44ccb1d1133012459745c18b8216c244bc5fd0d192256357883491272ccc449ca2511271564449c23b1127271c1af481993a20e9a2abc4f90aaf023c2ab45ed86ee17b659785ed8b922c7a2c4c5ed0b110e9e2628818874b0e941d3c3a71641224658f88918c9a)))) (q (q (ReplayFast.packedGroup 6 0xc9c47843c9879223d229dc54511e90f1e1e388f887d714ec47c43dd87ba0faa093c21f024d0e361c68b3a9093212459448c98eee259a3a9c7770ea50f7e47e83de8b83170458f48c58abe232243ac8c5167516f62de887489d304342744929825e1e8a37dc12f0df50ce640e83388e9b1d3458f491392ee2c9a156c2ad167523ae4948b3a8e77281c39d48b583ca23aa142c5e1050921a659d8869929a21a2380c187167d13863be84e18eee13860f284e18096138643a84e182ee13862708701963a1c0603488cc87a32cbc1e8ce9d07a30b541e8468b96761a2e560868a8dfb0ba437ec2d50cfb00a433ec5450cfb23d433ecddf0cfb1b5c33ec6ef0cfb1c0433ec8ef0cfb3a4c33ecead0cfb155c33ecd570cfb35c433ec53b0cfb23e433ecddb0cfb1b4433ec6e50cfb1bf433ec8f10cfb3a3c33ecea90cfb3b2433ec01f0cfb1bc433ec6dd0cfb1cfc33ec0010cfb3dd433ec9250cfb23b433ec8b50cfb0bdc33ec3eb0cfb3a9433ecd3d0cfb19f4745490990020e0222cc74708b123b67b188ed909e3d92345c9330d15229607c82f290a72834267447b91fe11ea188cb3106230e6c188cb31062301c4188c32f0621212635787ac907b2c7c41ec74d107b192c41ec8fb0c9920c61008b148ecb3ab43b2c7651d390f0e1e189088e1f1c3c418c3430e291dfe1cd877f865e214a2c7c77f0b1f163c1a241db83b620c6180883192f61cd2401c00504251c5e38b86788f871c0447742b595820ad655f82b48af72cc42bdc6230af718a42bdc64d0af7200c2bdc2030c69116630e8458826315ec58e4127824e04c647681318e2204c23a6c25b0e9b2f142d847098d7a1c6237bcb250def180437bc7c305f1188653e8aba856b193415ac2b5060115f602282f28a730c5c28dcc950a37325c28dc9130a371884176434f80520d3e2a2834f91ea0d3e6ef834f8dae0d3e377834f8e020d3e477834f8d0a0d3e28d834f87d60d3e039834f9aae0d3e6b8834f8a760d3e47c834f9bb60d3e368834f8dca0d3e37e834f91e20d3e74a834f9d5a0d3e185834f869a0d3e1d0834f9aa60d3e6b6834f8a720d3e484834f9bae0d3e359834f8dbe0d3e37b834f920e0d3e748834f9d520d3e764834f90620d3e00f834f8db60d3e005834f8e7e0d3e000834f8afa0d3e384834e8e33202441a43f199560fc233ecd530cf9135e59984d78522135e3bb84d78d3605da035cb1d00d701ac26b40018e320006000874d8e9a3b1a3dfc075167d0bc648582f08ba72ccc2e9c5590ba51c3e1a5870f848a1c3e755870f9d8a1c3e75f870f90921c3e38787bf91961efe481883c8aab2ca42aac6bd0aa918ae452862b80fa18aa256c4ad165118ae2f0862b85d218ae3df82428c3b18ac30e4855925a215649c82ec88e311c442ac31308a11f7647b87dc83f31a140fcc51b03f30fac0fccd3d03f30e840fccd3303f30d340fcc1f910a919f6483867d9ada19f24bdc7f50611143e27a850f8a1e10e21abc3570a1125e64e98abc92ef02d44bbc193048d25561a6895490631c5c418c41310631d34761434f8cf20d3e1aa834f86420d3e753834f9d8a0d3e424834f869e20c64658831920620c2057c0af12ef02fc079497383ca174a4b8cd3512e3113c699496f8a360faa48ccb3b1233283448c494580e22512421cb3310872744421495792ae247a4b5c5e112d70a1c3d34915922a10324b4c0690b3d255e4ab85308eeb13c43ba496780d21d4a0bdc17902f72dec0bd496588d22596231860092c710ec4b1c44112c314dc440495f8d6e1eaa4aecb2912bb20243d6495b9626256e588895b9582256e54682ec834724fc0d14959818a05fa4a9c9530a61255e1d1852892ab10344a9c8d30a511c4e38988ca92a30d34206494f9662253e035894f87361632437c86f164d25160868945873615e249ecac90b65154e2a98b2892632cec498c92f12632b04345492b95821832493c927165110fe21f8b329253129c494cbb50bfd1f8635e87e0924f1af42aa4925992a24960028c9689a31344594492388c6248e234871c856f2cc415bc469056f0adc18841cd9662073623181cc92434014358439784360e5a156c39d0661009e1568026923f0d2c48fceab123f091448fcec9123f000417b491d8e1e240a48dc6fd11e119f629c867d8dee19f6484867c816732ec059c0b319710bbe59482ef85de105a48ccb3b123324fc2f149178a722422098c21f02612456185834c92273254489c633192d244636f890f8dee241a486c43110dd101e6e78407879a101e28d840787d6101e03984079aae101e48084079a7a101e6a984079ae6101e1e4840791ea101e6ef8407803e101e36b8407880a101e36e8407964e101e70884078176101e2a584078dde101e18584078e02101e1a6840791de101e20684078e7e101a157c2af1971238636f88e187ce238670788e18a5223862a588d38a4e0e8a3e3c6b706bd1d4e0f28753825607423a2c9d3117900be58e802f809200be017874580b60212154c2a90f8d101e1548752848b0aa412243eb91c20faa16dc2a905b70b6c203c8e1080f234c20345018552140616d850191c214021aac2db06ab23841aac2a906a90c8e16d832391c20c8a258c2db09630aa4258c8e10961161e4698586861b2384186434d91c20d32005c2a900150f5e15483d68813) (ReplayFast.packedGroup 6 0x10fe299843f887e150611a8541964e15063dc85418f1215061768541964a150647b854185ae2aca12ecb2304bb23e412ec09104bb015412ecb3304bb020c12ec76b04bb1e1412ec19b04bb0fb412ec44704bb000c12ec3f904bb19b412ec32d04bb150412ec8f704bb0bb412ec5a904bb1ee412ec08d04bb2c9412ecb2704bb1adc12e45419566150655c8541896e150635b8541920e15062a08901964a2406593825d87fa09760c3825c91f30fb447cc9811665239658f88e5965e23960b48b328d431a8417447459296000e05f8002811b2aec046c7ab011b0af4046c293011b1ae4046c7450601000e591800386e2000e04680038c72000e1748003964e000e00188e58aea1bfa291c5e30a47148c57d468983ca1a260f0868991061a26252868987021a262bc868983721a2621f86888f5f1ebc472c97b165d1ebe58f87af82d22cca3cbcb330c9d1a261418689888e1a2627a86888e8b1e5c3d7452389ea14ca1b5c36b0a47259c59445219652148614a8521849a14861fd852197121486593852191ca2c92289c7450a27274c289c3f90a270de4559436b96660dae591836b963e0dae3c2836b8ed60dae0cd836b92520dae4be836b8a460dae289836b91f20dae597836b8a420dae040836b86f20dae559836b8a5a0dae55c836b896e0dae4e9836b86f20dae591836b86d624063c289019202242659389098c7224260f689098a1224262d189098d5e24262f0890987f61eb2480cb2312031e14480c7b912031e24480cac912032c94480c44712032bec480c90912031b0c480c3fd12032cc4480c04b120324cc480c947120124260f2890983c22422290c8f90a432cbc290cb230a432c7c290c9290a432604290c97d0a43148c290c3f90a430cd4290c32d0a43214c290c81d0a430e1c290cb310a430244290c7850a431dac290c19b0a43144c290c9830a432c9c290c8f50a43262c290c521131b0b1c4c6c1cf131b071c4c6c195131b061c4c6c18d131b02844c6c98d131f25344c7c0f3131f01544c7c677131f2cfc4c7c48d131f03e44c7c045131f14244c7c0a509752636591898d96622636034898d963a2636041898d95f6263631d898d85ba199a4c5cb23131725f44c5c52313172c7c4c5c785131723e44c5cb2f131724a44c5c98113170fe44c5c81d13170e1c4c5cb3113171dac4c5c19b1317111c4c5c869131715e44c5c06913172c744c5c08313172afc33349878a5a261e55c898787fa26164838b2491eb079447ac1e111eb0a0c47ac4a511e9260e47c8983965e260e5918983963e260e49489839302260e4be89838a46260e1fc8983866a260e196898390a6260e1c389839662260e04889838f0a260e3b589838336260e3dc89838f12260e5928983930626162908985930a261e0e3898780c6261e0348987963a261e23d89878dfe261e57d89878caa261e499898781e6261e176898780aa261e47b8987827e261e29689879572261e0be89878096099a37fcac90dff2b2c37f498583ca26160f089089307178c4c1c767130715044c1c9470dff1bfc25b49818f0a260635e8981917a260648289819106260655c898185ae260659289818f7619424bfcb2312ff1e243c2497d91f225f6597897b966625ee506897b93fa25ee598897b963e25ee3e9897b8ed625ee3c2897b833612da4bbc8830d8d259e591896783c2259e14a8967849a259e10d896787f6259e592896791ca2c9a49cc7890f09148e1d285238a46178a496c071125b06a40e34907950a240e3c682ec92030bb4480c20104b523e659988f982d22c7a47ac8f50af11a2659186898bc61a2622386898d1223e62f388f98af223e63ec88f5834e21ba0aac155119923c640487a691df29f43d048d989161c7227dc39b09f72cc427dca0d09f5234e58f88d38c3e16c2465c3f91197207400e421d83c208722c2cf7911b10f5e1e683d786160f5e1ee83d79a7a0f5e6a983d79ada0f5e48b83d79bae0f5e35983d78dbe0f5e48783d79d160f5e75283d79d7e0f5e2c283d78e8e0f5e1eb88cb85da232e29888cb8262232a21fc0150a65105621f841489f313e420a48bb966622ee45d88d38f020d7a33bc0c50ced214e19788539662214e40e885390a62cca465c52911970c34469485d8736217603880f68ccf2ccc333c3010ccf1564333483d92162cba402c6c516391d2e44a874b8e96129239bc63d04850c861aa832186421cde75387379d8a0d621e4cd71079101ce69e807286b316141ac45038206140e26c864a84172cc4105c7370417140c105c98904172efc105c75f04151cde496873792721cde32686508a072624281c5030ec10d2e441834b88ce0d2e23088a8848b0d2c12247218d7a1eb233ccb1f0cf31af441e45878b7e192a05ec685017b0f3405eccbb017b32e405ec0bd0fa1140e423820b8c6a082e105889088232cc4208c8b91009103e125850286b310441acc55706b33dec1acc40b06b324741acc359081d13fe59884ff9d9e13fe1c484ff8e2613fe75f84ff8e5e13fe48e84ff90ba19e224ec5870939102620484fe8cf31cdc27f455788121c8229dc7370e41103e2078902879324041e44029805214ea2a2c9010a7501ce0398d58881b01cc6ab43a18aae355a1a6c34d07410c36186840c864b0c944834413882619e2208c41111950ca619488ee864f)) (q (ReplayFast.packedGroup 6 0x57e226815f8ed2057e102815f928e057a12ec6af04bb220c12ec64b04bb1fdc12ec4e10e95055658f815582aa0976038825d80d20976598825d963a05020aacb1f02ab2cbc0aac00302ab055412ec21f04bb2c9412ec64f04bb1e1412ec57904bb1abc12ec5fb04bb1ec4129c65104a72f042d84155963e05565978155800605561f681558c9e05562bc81558d5e055644181558e96055627081558c96242a09dc1550301039e03880e788c6071a046c1e506bd00b65c3823e80070974001cb33000709ac001cb1f00072c8c001c003005b3fac016cd7d005b05a4016cb2f005b3a74016c08d005b352c016c455005b00b4073c0e702770dac09dcf750277099c09dc37902771f4c09dc8ff027723dc09dc3f902772cc409dcecf02773f1c09dc81d02771e1409dcdcf02771dac09dc01f0277066c09dc29302771adc09dc9c7027726f409dc45102770c0409dc7f502772afc09dcafb0277195409dc9330277334c09dc51b02770bb409dc5a902771ee409dc16702772c9409dcde902772c9c09dce11027732ec09dc14902770ff409dc39702771b6c09dc54b02771a1409dc3a10277012409dc2e10277391c09dc6dd027700a409dc96f027735c409dccab027704c409dce810277094c09dc3550277377c09dcd3d02770fac09dc30d02770f6409dc3c102770f2c09dc3d702771ce409dc50102771b5c09dcd530277376c09dc50d02770f0c09dcdd902770fa409dc3e70277247409dc74302771bbc09dc6d102770fd409dc3270277243c09dc2db02771f0c09dce9502773a3c09dc24502773ddc09dcead02773aa409dcec502773b1c09dc41302771c4c09dc3590277102c09dc49d02771cd409dcf7b02773de409dc81b027713bc09dc343027704ec16ec71505bb14ac16ec72d05bb401c358429396460a4e3b5829383360a4e0b48293965e0a4e0468293805a0a4e22a829395760a4e16e82938f560a4e14984a595fa129657d84a59266129648384a585da129659284a58f72129659384a5943a0b8e59182e386020b8e35c82e3800e0b8e58e82e380920b8e46482e387fa0b8e21e843084cf2c7c133cb2304cf000c133c08d04cf1154133c26b04cf00b4133c76b04cf1e14133c19b04cf12dc133c2e304cf2cc4133cabf04cf2bec133c93304cf251c133443f926610fe4a3843f920e10fe592843f916a10fe12d822d840208b2171cb2305c7000c171cb1f05c705a4171cb2f05c70234171c26b05c700b4171c45505c7039c171c36b05c71e14171c2e3087f1b0c21fc767087f178c21fc94b04cd0dae22a8980811b05a4046cb2f011b193c046402d83ca00b60b4802d965e00b60f0802d8c9e00b642d802d894a00b6171802d966200b616e802d938e00b6016836b86f20dae336836b8f0a0dae3b5836b83360072016c1e5005b0784016c64f005b216c016c4a5005b05a4016cb2f005b0b8c016cb31005b0b74016c9c7005b0e04016c283005b1dac016c785005b066c016c4b7005b00b41b5c44706d72bec1b5c55906d718541b5c65706d719b41b5c88d06d70d8c1b5c0ed06d70dc41b5c77b06d7069c1b5c7d5048100b6591802d8fb200b601682bd83da2c9a016c4f5005b1f64016c2bd005b1764016c65700590b7655982dd86be0b761bc866c84d72ccc135cb1f04d72c8c135c16904d72834135cb2f04d72cc4135c7d304d72acc135ca4704d71154135c79704d71b1c135c1e104d7216c135c4a505c5039e1d280e781ce09ae2f1826b8a4a071a001c00304bb259c5944003963e000e3cb80038006097640f825d965e0976599808d90a6144a001cb3300070dac001cb1f00071e5c001c7af00072394001c43f00070974001cb2300071dac001c7850007066c001c68900070fb4001c52300072cc4001c003011b145c046c08d04d724cc135c94704d72534135cae504d715e4135c06904d706cc135cb1d04d71be4135c26704d70de4135c8f704d719b4135c2ed04d71ee4135c26b05bb21bc16ec5e105bb199c16eca1d0b29099e55982679572099e35b8267920e099e592826787fa099e025826784ce0b7612d822d82c20bb2046c25d011b2c7c046c797011b1ebc046c76b011b1e14046c8e5011b0dac046c43f011b148c046cb31011b000c046c467011b1184046c19b011b1a24046c3ed011b2bec046c08d045b0de4116c8ff045b23dc116c3f9045b19b4116c22d05bb271c16ec9bd05bb0c0416ec2dd0a832b1c2a0c63b0a8318d42a0c2ed0a8307442a0c02f0a8316a4592422d833608b6591822d957608b603b822d8f5608b615e822d852608b6180822d8d7208b6138822d963a08b63b8822d80d208b6464822d845a15060178984811b1dac046c785011b066c046c4b7157d000e04880038336000e59180038bc6000e3b38003888e000e4348003928e000e07980038af2000e0348003963a000e37c800380060236336808d8a82023647b808d85da02360468745937a18922a0c4b7157d148e048852387da148e035852388d6148e474852385c6148e1c3852390ba148e3a285e2887f0fb421fc981166509761b5825d963e09763cb825d8f5e0976344825d91ca0976591825d966609763c2825d87da09760e3825d8a4609760e7825d925a0976031825d80d20976033825d9662097658e825d926609764a3825d929a0976079825d84ba) (q (ReplayFast.packedGroup 6 0x1e14023c8f5008f159c023c439008f2afc023c76b008f0fb4023c6b9008f0c7c023c047019f15e4067c1d1019f071c067c869019f171c21840479646011e3b580478ace011e21c8047957e011e35c8047863e011e58f80478f0a011e0cd80478df2011e2ac80478c9e011e5d380478ada011e2878047964e011e0d580478efa011e012804791ea011e1f6804780e2011e033804780c6011e598804790d2011e0798047815a011e16e8047965e011e22280478d2e011e02380cf82ee033e00780cf90de033e0c380cf8862033e02080cf8c06033e15580cf89120d5a023c5e1008f1df4023c561008f2e9c023c445008f1a5c023c177008f003c023c05f008f2cfc023c32d008f1004023c3b9008f2c4453c4025964600962878025964e00960128047850a011e06780478b46011e0f687848083013c020c37b167d00962698025964600965938025963e00963c2802583da00963b58025833600962b380258bc6009621c8025840e00962b08025957e009628780258ada00965d3802580d600961f680258c9e00960d5802583ca00963be8025804a01064b480419192010603480418666010604a8041822a01060c68041830e01060c98041965e01064b1804182ee01060208047808e09ae111826b8b4609ae121826b815a09ae18e826b967e09ae1d7826b880209ae40e826b865609ae3a0826b966209ae003826b928e09ae37b826b8b520bb2111c5e10447088c135c5e501e100960f28025833600960358025964e00965918025963a009637c80258d72009618f8025804a09ae597826b8e8209ae45b826b966203a603880e983a203a645681c6804b0c7c012c559004b01ac012cb27004b1384012c77d004b0794012cb23004b07b4012c445004b1a5c012c177004b003c012c04f004b03a4012c5e1004b088c012c05f004b09ac012c5e5004b03c4012c23f004b022c012c071004b018c012c1b3004b2cc4012c947004b0b84012c401004b2074012c32d004b1eac012c02504ff09fc140c28105df098422d42e18ea20b8602b82e196220b8659f82e195120b861d482e1875e1a82074cb2301d32c9c074c1ed01d3244c074c5a301d321bc074c0ad01d30354074c18701d310c4074cb3f01d3071c074c32d01d311a4074c0e905c31004170c07505c32cc4170c2fd05bb22dc3a0426b801e09ae18f826b963a09ae591826b964e09ae0f6826b80d609ae2f0826b844609ae02f826b8bca09ae078826b847e09ae037826b80e209ae031826b836609ae218826b966209ae24c826b928e09ae173826b909609ae200826b889a09ae3a8826b82de09ae588826b95120bb20d5cabf03570e040d5cb03035719fc0d5c26903570c0421141a387fe068e04881a3884a068e1bc81a382be099a035cb2300d7283c035c26b00d71dac035c6e300d701ac0d1c1a303570dac0d5c4b703572b240d5cafb035710d40d5c7850357230c0d5c793093d068e03581a38eee068e20c81a38c9e068e0d181ab83560b762bc82dd963e0b7644a880083572c8c0d5c76b03571bcc0d5c0691639068e59181a38eee068e50781a380d6068e16e81a38c9e068e20c81a38ed6068e37981a3963a068e37181a38dea068e5aa81a3963e068e40081a38ab2068e44a81a38cae03b2035cb2300d71dac035c6f300d72c74035c6e300d704bc035c26b00d7283c035cb2700d706ac035c45f00d72cbc035c04900d70b84035c3fb00d70bbc035c06b03472cc40d1c1a3061b22e4186c93f061b0dac186c4b7061b0c341c7c6990aed0dae4828b1e861b2c8c186c6f3061b01a458e42ef964e0bbe59182ef81260bbe04a82ef8f0a0bbe58f82ef83da0bbe35e82ef920a0bbe46382ef91860bbe55c82ef8ca20bbe3d982ef82c20bbe59282ef8ef20bbe10d862a85c306ac170c555163d06ae59381ab964606ae3b581ab8dc606ae37a81ab84d606ae50781ab8eee06ae20c81ab8c9e06ae0d582e185c20bbe18682ef81ee0bbe1b582ef963e0bbe0b482ef965e0bba1b5c56b06d7108c32c430d96460c36379830d80d22c72170cb2705c309ac170cb2305c306ac170c3fb05c3193c170c77705c31064170c76b05c31bcc170cb1d05c31ba4170c6e305c31bd4170c12f05c3283c170cb5505c32c7c170c78505c305a4170c1ed05c32cbc170c04905c30b84186c2ef061b03c4186c5a3061b13d4186c4e5061b145c186c6550b190bbe31c88ca85c30a34170c55909ad06ae3bb81ab84d606ae59181ab870206ae2f081ab882e06ae59381ab8ed606ae37981ab963a06ae37481ab8dc606ae37a81ab825e06ae50781ab963e06ae3c281ab82d206ae2a981ab83da06ae59781ab802a06ae01081ab809206ae25681ab8ab206ae59281ab8d3606ae0d583fc85bb02ac33042db822e1802135cb1f04d709ac16dc56d05b71ddc16dc56705dd09ae3bb826b883209aa149c5bd163909ae58f826b84d60a4e49382938d7a0a4e46382938bc205c2135c26b05272c8c149c64f0527283c149c77705271dac149c6f505271b8c465426b964609ae507826b8eee09ae3b5826b8dea09ae371826b86ee09ae59785d281eb03d4133c38f04cf02e407840f580d203d638580f4840b24e4592415f965e057e037815f80e2057e034815f9662057e58e815f941a057e45b815f8b7e057e41d815f8ce2057e12d815f8ec2) (ReplayFast.packedGroup 6 0x6627a80198872006657d80198d8600660eb801980322cc2011c6cb00472c8c011cb27004707b4011c19b004721bc011c5a30047160c011c195004710c4011c0d100471c44011c0070047071c011c92300471bec011c46700472cc4011c68b004711ec176401387f2004e19a80138efa004e34b801382ee004e022805c801f0094007c76b001f01ac007cb23001f2c7c007c3ed001f193c007cb27001f1e14007c19b001f07b4007c00f00270554009c37700271114009c38700270244009c3f900272cc4009c06500270cd4009c0570027017c009c8f50027004c011c2210047087c011cb25004716a4011c0c500471df4011c0af0047168c011c86f00470304011c0b9004702b4011c1950047061c011c6770047001c011c09100472574011c80900471564011c6af0047008c067c579019f1b3c067c1b3019f122416640af964602be03580af964e02be32780af963e02be3b580af804a02be3c280af801e02be0aa80af87da02be1bb80af870e02be59880af80be02be00980af843e02be59280af8b5202be04880af833602be2f080af8bf602be2bc80af81e602be05780cf80d2033e05880cf963a033e37c80cf8a9e033e2ac8022818b0ddc062c3f9018b2074062c19b008d017e27a805f8872017e32a805f802a017e28b805f81e6017e441805f846a073a009c06b00272c9c009c05700270554009c37700270fe4009c33500270244009c06500271114009cb23002707b4009c8f50027004c02fc77d00bf1a5c02fc17700bf011402fc05d00bf168c02fc86f00bf02b4380405d80be06aa02bc06300af02d407b401386ee004e1fc8013903a004e0cd8046801f2c7c007c785001f003c009c21f00272c94009c22100272574009c01300af13d402bc0150871004e5918013963e004e3c28013801e004e110801380d6004e6be8013964e004e6e78013843e004e06780138efa004e592801392ba004e357801399a6004e35480139012004e2d480139706004e3c080138ee6004e0f2801383da004e3b580138336004e012801387da004e32780138026015e076805783a2015e111805784ce015e0788057903a015e0ca80578326015e0608057815a015e0d1805780ca015e02b805d84920176003805d84d2017637c805d886201763d5805d963a0176518805d8e160176053805d814a0176187805d818a017619a805d965e017653e82b880af156402bc02300af0ef402bc66700af2afc320402380ae008e18b802380460176588805d9626017654586248027023c009cb25002718c4009c1e5002732ac009cb270027152c009c0bb00273844009c069002701c4009c0d50027019c009c0630027168c009c23f00270174009c195002706cc009c26b0025015e063895a80273f1c009cecf00272cc4009ce47002700a4009cddf0027379c009c6d700271bbc009c7c30027151c009c6f100271b74009cd4b00271a14009c30b00270f74009c40d002735c4009c3eb0027376c009c6d100271b94009c91b00273a54009c70300270d34009cd53002735b4009c9170027375c009c6b300271b7c009c90f00273a44009ceaf00270004009cf7500270ffc009c3f9002706ac009c0650027153c009c05700270c14009c4f9002709cc009c389002709ec009cec700270cfc009c71700270ce4009c2cf002719dc009c04500273a2c009c6a700273aac009c01301b3053406ccec301b30e4406ccd3501b31c4c06cc32301b312c406cc24501b33afc06cc91d01b3102c06cc49d01b33dec06ccf7901b3102406cc34101b3206c06cc34301b31b4c06cd00101b3120c299400f819e003e0f2800f9646003e593800f83da003e012800f80d6003e58f800f87da003e327800f89c2003e00780d989ea036621c80d995f6036636180d9802a036659880d98c9603662d880d9926603664a38626801f01ac007cb27001f1384007c77d001f0794007c27f001f0454007c1d1001f0654007c18d001f061c007c193001f1c44007c177001f05fc007c033001f003c06cc28101b3168c06cc0c101b3036416ec0ad05bb1c1c0d1428183ca0a060e8828183260a060c3828184460a060d5828190520a061bc864a84ff2c9c13fc0d504ff019c13fc06304ff168c13fc23f04ff017413fc19504ff063413fc71104ff05dc13fc17f04ff003c13fc1ab04d70ddc135c37902bd06ae1ff81ab87f206ae03281ab80ae2cfa067c0cf035708840d5c21f03572c9425640cf8ed6033e0cd80cf804a033e58f80cf8c9e033e06781ab80d206ae08a81ab903a011e1b28046822b0fe408ac0ed022b0ddc08ac379022b097459740cf8ed6033e0cd80cf804a033e59180cf8c9e033e58e80cf8df2011e00e80478ba6011e40e80478cf62cba012cb1f004b0fb4012c567004b15b4012c5e3004b10e4012c207004b0094023c10d008f1064023c95d008f2c94023c21f008f1384023c64b008f16c4023c1d7008f07c4023c2ed008f05843c2402589a600965918025804a011e3278047963e011e28780478f0a011e47a80478ed6011e0cd80478ace011e2f180478872011e10380478ada011e1f680478356011e3be804789c2011e02380cf963a033e03480cf8666033e2bc80cf965e033e35780cf8c96033e2d880cf82c2030a023cb23008f0094023c64f008f2c7c023c06b008f143c023cb27008f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6327803187f200c640e80318f8e00c61ff80318ed600c606c80318e9600c6018804780d2011e58e80478aea011a018c06500632074018c0f100630744018c055006300c40a6c4cf029b210c0a6c17f029b05dc0a6c84d165d03660f080d98702200204fc56d09a1003e007809f813e036614780d98d8e0fb204fc00f013f283404fcb31013f0e6c04fc071013f131404fcb27013f2c8c04fc09f01b30de406cc0d9029b2acc0a6c9d1029b2cbc0a6c639029b03c40a6cb1f029b11540a6c6af12ed03661bc80d986ee03665d380d986da03661b980d9963e036659780d98c06036607880d99082036658e80d992d2036204fc00f013f283404fcb31013f0e6c04fc06b013f01c404fc9fd013f2c9c04fc14d013f2cbc04fc09f02df000c0b7cb1f02df0ffc0b7c15502df1dac0b7c12f02df1b1c0b7c6c902df128c0b7c1e502df0a0c0b7c18d02df1c440b7c1e102df05bc0c9c3810327179c0c9c19b03271ecc15c416f964a05be0f2816f898a05be593816f83c205be10f816f898205be078816f845e05be11a816f8c7a05be37b816f848605be045816f8112108204fc14d013f2cbc04fc09f02df05a458f409f9646027e007809f80d6027e593809f8ed6027e097809f8d8e027e148809f83ca027e1c0809f8d92027e0c6809f8506027e506809f9662027e038809f8946027e262809f858e027e0a6809f965e027e1cd809f93fa027e404809f83c6027e04f816f963e05be592816f843e05be388816f825e05be260816f921605be078816f8fbe05be117816f8d7205be41786f6813f0e0404fc809013f2c9404fc21f013f2cc404fc4b3013f2c7c04fc417013f0e6c04fc071013f2c9c04fc4c1013f251404fc0f1013f022c04fc0ad013f08bc04fc235013f180c04fc737013f18fc04f414d801e0536506814d966205361cd814d80d60536038814d93fa0536262814d964e0536591814d862205362c6814d854a053658e814d8ed60536097814d8d72053618f874e8243094c58f40f782560cca06ccb1f01b3097406cc2210981033e6a580cf9eea033e69980cf82fa033e4a880cf808a033e02780cf8a4e033e02f8956818b3844062c029018b377c062cb27018b02ec062c685018b25bc062cd4b018b1034062cd71018b0fac062cddb018b1b64062c6ef018b1f0c062c6d1018b1b94062c91b018b3a54062c30b018b0d34062cd53018b35b4062c917018b375c062c6b3018b1b7c062c90f018b3a44062ceaf018b151c062c6f1018b1b74062c703018b3dd4062cd33018b05f4062c347018b0114062c04f00bf3d8c02fc7511ec9015e3928057872619fa017c53b004b3b0c012cf7b004b1c4c3974023833e1caa00cc8111205003e007801980d6006600c80238006008e08680238832008e1478023850a008e25e80238216008e23e80238ed6008e0cd8023963e008e0b48023965e008e461802380d6008e1f68023964e008e3f1802392ba008e592802385c6008e0048023957e008e21c802395f6008e36180239662008e4a380239266008e176802382c2008e2d88023916a008e21e80238886008e05080238866008e28b85828033003c00cc06b00332c9c00ccb230033143c00cc76b00331e1400cc12f0033066c00cc1ed00330064011c41900470a3c011c2850047168c011cb1f00470344011c1690047071c011cb2f004500663c280198ed6006658f8019801e00660b48019965e00660cd8019825e00660358019964e0066591801990a200663f18019803200960f28025804600964b48025839e00960e380258586009658e8025832a00960c68025832e009603880258df2009635c80258142009659880258ab2009655f802588f6009621c802595f600963bd80258aba00964998025911e0096062802585da0096592802582de009645a844c80471df4011c1e500471f8c011c12f00471474011c43900472afc011c0cf00470b8c011c2990ec50066007801982d20066597801996460066593801983da00660cd80198a1e006632780198032008e4378023832a008e0cb80238046009647a802580be009609780259646009600380258ec6009637680258df2009653e8025963a0096592802580d200ba011cb2f00472c9c011cb230047143c011c0190047168c011c639004702e4011c19700470304011c12f0047008c012c195004b2cbc012c18d004b0284012c007004b09a4012c6f9004b10c4012c46f004b2c74012c04905a1008e0358023964e008e28780238032008e2d1802381aa008e31c80239226008e32780238ab2008e0118025804a015e02b80d9862203660448242819f2afc067c667019f0c04067ca4b084d031633280c586ce031655f86b8815f22dc23a405f80d6017e2ac805f8046017e02b805f925a2cc202bc42300af007402bc30100af2afc02bc77b00af223457d4025804600960e38025852200960f18025803a00962568025903a0096090840080471474011c4390047108c31240198bc200661438380801f2c7c007c76b001f003c00cc7850033042c00cc10d00330064011c21f00472c944ae401996460066593801983da00660cd80198832006625e80198bf200661428019851e0066086801980d600661f6801989c2006632580198b6200660f8801982c200663d880198716006659280198f3e006624080198046) (ReplayFast.packedGroup 6 0xc073cb1f01cf0fb4073c78501cf1b1c073c15501cf143c073c15b01cf0884073c56901cf0a1c073c91901cf10e4073cac301cf24c4073cb3101cf2c9c073c86f01cf039c074c1ed01d303a40afc18d02bf03240afc6f702bf1c240afc4e10cf1056e441815b87da056e363815b8f5a056e433815b82b6057e2b385e282b7057c2ef4155829a05564418155963e05561f681558f0a05563638155800605560aa815b8442056e0b8815b8bc2056e41a815b89c2056e325815b8e9a056e47d815b91e6056e0b0815b85da056e24f815b95822bea0aacb2302ab01ac0aac14d02ab1e140aac15b02ab220c0aac3ed02ab1b1c0aac00302ab1eb40aac5e102ab05540b7c15f02df178c0b7cafb02df13d40b7c7d902df21bc0b7cb2702df06540b7c1ed02df06340b7c5d902df1c440b7c0d502df071c0b7c46702df1c740b7cb2512b9057e58f815f8f0a057e1f6815f9106057e497815f9276057e49f815f885e057e598815f81aa057e361815f81ce057e0e3815f8872057e3ec815f964e057e4b1815f9246057e592815f8b52184a0aac14d02ab105c0aac06b02ab0fb40aac00302ab05540afc44502bf25740afcb2502bf22d442b415b8efa056e433815b800a20d20a6c003029b1af458f411f863e10c208ac0691101043e593810f825a043e486800e81b31fdc06cc4e10c9500c63b980318ffa0e02007c12f02b500162f081708007003c001c003000b17e44004003801e000e0358003800a000e00180318062036614880d98ad603662ee80d98d8e0366097876a806300c458f409f8d86027e598809f8ab202ba018c0d90063027c018c1e5006300c4087cb23021f0014087c00f021f01ac087c90b021f23fc087c8f7021f0fb4087cb2f021f1e14087c791021f1e4c087c2ed021f1bfc087c10f022b1b0c08ac6c7022b1f2c598410f9646043e007810f8872043e467810f8c1a043e503810f9662043e3bf803c81b3001406ccb2301b3027c06ccab301b3291c06cc6b701b32ae406cc1e501b301ac06cc00f01b30fb406cc78501b31e4406cc4b701b32b2406cc44701b32bec06cc6c301b310fc598409f801e1342018cb2300630014018c06b0063000c018c00f00630de4018cab300631adc018c9d3006300c404fca47013f027c06ccb2501b31e243c2409f83ca027e591809f8b56027e597809f87da027e1bc809f9572027e1fe809f85d6027e024809f963a027e2ba809f896e027e564809f888e027e57d809f8a3a027e188809f887e1e12018c379006302ac018c38100631e14018c79100631f64018c5b3096d00160078005958600160188005964600163278005801e001606c8005813e0016002810f86f2043e591810f86ee043e58f810f82be043e597810f974e043e10e810f84ba043e078810f82e2043e592810f821e14f2002c115000b00c4002c379000b0dcc002c377000b2c8c002cb1f000b057c002c00f000b0364002c3ed000b027c002c381000b0794002c785000b1e54002c789000b1b1c002c1e5000b1df4002cb25000b1b2c002cb1f000b01ac002c439000b2bec002c6c3000b047c002c4e1000b2cc4002c219000b096c002c9470009047e0e3811f88ce160208ac00f1001027e591809f801e027e04f80d9843e081204fc0d9013f027c3c240d98ed6036609780d9801e036656180d989f6036603580d9806203661bc80d986ee036658f80d982be036659780d9974e036650380d984d2036613880d984ba036608a80d98c86036604680d9885203660e380d989c201da04fc00f013f00c404fc377013f2cbc04fc09f01b3156406cc0d9023f27f408fc301023f26fc08fc76b023f04bc08fc00f023f2b0c08fc4fb023f00c408fcb1f023f0ddc08fcb2f023f2e9c08fc379023f097408fc6c7023f190c23c40d9801e036659180d9806203661bb80d9965e036603580d9958603663b580d9813e03662ac80d9825e036621c80d995f6036601e80d9928e036659880d992e61b0a04fcb23013f1e443c24031801e00c6018809f9646027e3c4878480631dac018c12f006300c404fca0d013f2cc404fc39b013f027c06cc3f901b3207406cc38701b32cbc06cca0701b327f406cc78501b3066c06cc0d9023f079436340d9860203664df80d9852e036615c8b1e813f2c9404fca0d013f2cc404fc06b013f281c04fc9fd013f003c04fc561013f027c06cc1e501b31df406cc80101b32b0c06cc21f01b31dac06cc12f01b31b2c06cc0e901b3066408f4031801e00c65918031806203663c4878480631e14018c00f00632b0c018c76b006304bc018c03101b31df406ccb2501b3087c06cc0d9029b2c7c0a6c4e1029b003c0a6c1e5029b1b2c0a6c64f029b0ffc0a6c439029b2bec0a6c801029b04bc0a6c06b029b1b0c0a6cb31029b24cc0a6cb23029b003c0a6c793029b251c0a6c2ed029b2c7c0a6c19b029b14140a6c549029b153c0a6c535029b16b40a6c633029b05340b7c6cd02df15640b7c00702df1be4402414d83de096a06cc00f01b3159c2ee403d958600f6400803d8f2200f63c9803d8ab200f62b9803d807a2c4a023c6b7008f20741af4031801e00c659180318062011e59280478f121e12018c00f0063027c018c64f00630fe4018c031008f2cc419e4031843e00c60358031964600c60078031813e00c658f803187da)) (q (ReplayFast.packedGroup 6 0x3b3c0a7c461029f3f1c0a7cd7d029f0e740a7cf75029f400c0a7c6df029f0c9c0a7ce95029f3ab40a7cec7029f1c5c0a7c90f029f0aa40a7ce91029f1cd40a7cea9029f1d240a7cec3029f1ac40a7c713029f40140a7c801029f15240a7c54d029f153c0a7c72f029f1c540a7c381029f083c0a7cf7b029f0d0c0a7c1e5029f206c0a7cf79029f1cc40a7c91d029f3afc0a7cea5029f3a2c0a7c03b029f018c0a7c067029f06cc0a7c1dd059d00ee357803b821a00ee10c803b967600ee137803b81e200ee045803a826b07843f241158fea04563a3811582e612da05ec219017b2cec05ec069017b1c2c13740a9967602a62b380a9843e02a647580a98a3e02a607280a988c202a625c80a9899202a630080a98f0a02a638e80a985060df2046c21f011b04bc046cb23011b02a4046c269011b1be4046c08d017b2c7405ec6cb022901f6593807d8ace01f61ce807d84c601f6117807d8d9e01f603e80bd84ce02f60d9824081530074054c55901530794054c7ab01531adc38e40778a7601de3978f7a80e732ac039cb1f00e71a14039c0bd00e70f34039c2af0a71008e59980238ed6008e039802393a6008e3be8023804601de10c8077967601de5918077963e01de3758077963a01de2358077872601de0288077929e01de597816880e701cc03bcb230f4501ce10c8073967601ce2b380738efa01ce0118073873a01ce5918073963e01ce09780738dd201ce37580738d8601ce58e807390f201ce038807388d601ce2428073890601ce0e480738bfe01ce00a8073827601ce20b8073850601ce3c28073851202a2011c023166500a601480738a8e01ce36d80738dba01ce6ef80738dae01ce37780738f8601ce39f80738d0a01ce4b7807380e601de6b8807787d601de6ed80778da201de3728077923601de74a80779d5a01de00080779a7a01de7678077966201de6558077963e01de74780779d5201de76480778e2e01de17b80778a7601de75280779ef601de74580778e5e01de48780778e2601de36f80779d8601de35980778e8e01de6eb80778a3601de48b8077861601de6b6807792a23552011c13500470794011cb3100472c7c011c14f0047274c011c07700470a44011c02300a101de0f28077963e01de20c8077843201de59d8077873a01de03b816d802a220a0a7cb23029f1e8c0a7c219029f2cec0a7c567029f04d40a7c1e5029f2cc40a7c39d029f2c7c0a7c16d029f08d40a7c89d029f04ec0a7c273029f053c121c8af04870864121cb3b0487090c4e9414f8432053e59d814f9646053e3c2814f8906053e242814f8dd6053e58e814f8a22053e31b80a980d202a610c80a9967602a62b380a9873a02a659180a9883202a612480a9906a02a61ff80a9871a02a659280a984f602a62d680a98152053e01d814e84f712843994273826a09ce10c8273967609ce2b3827383ca09ce5988273873a09ce4e98273897e09ce2628242846b086411acb3b046b159c11acb31046b0e7411acb1f046b043411ac015046b010c11ac8af099d05b60b68135966604d609a8235846a09ce5988273963e09ce10c8273967609ce4e982738efa09ce1ce8273883209ce139827b8ad609ee011805084e71df4139cb3b04e701dc139c01504e71fc420b4135826a2cc2135c10d04d70054135c04304d722bc1af4135964604d63d18135843204d659d81358efa04d65918135826a09ae262826b93a6090a12ec89f01e1096e00a88f084a73f1c129cf7504a72cbc129ce9d04a70b64129cea904a73a2c129cec304a73a94129c71304a73afc129c91d04a7102c129cf7b04a71024129c41504a71cd4129c4e304a71d24129c7310b0908d611a8253964a094e59882538432094e59d8253873a094e58f82539666094e3be825384a6096e20c825b8492096e03b825b8ad612ba129cb2304a71e8c129cb2304a70864129cb3b04a72ccc129c77d04a71c94129c13504a713141214249802a0926404883484870e74121c4190487010c1af4235966208d610f8235966608d63be823593a608d60288235963e08d610d802393a6008e3be80239646008e1c08023882e008e1c980239612008e1ad80238ec6008e55a80238ab2008e324802280ef274c03bc5ff00ef01dc289422f964e08be0f580c0843b275c1d3421980062cca102c003166507fe097876a834724740d1c2451d7d067e58f819f8d7a067e482819f87fa067e592819f82be1e120ccc4d507f9064e5928193908a064e53e81939012114a0b7c1ff073d057e4738ab882b72c7c0adc4d502b7012441e4155821605561288170829b00a40a6cddf029b1b5c0a6c6ef029b10340a6cd71029b0fac0a6cddb029b1b440a6c6e5029b0ca40a6c01f029b1b6c0a6c00b029b246c0a6ce95029b1c0c0a6c34d029b354c0a6cd6d029b245c0a6cdd7029b1acc0a6c6df029b243c0a6ce91029b0c240a6ceaf029b247c0a6c7f5029b14c40a6c82d12a903d603480f482770de409dc5ed0c9503a6189855880d7248c0e34003963e000e001806b80d603a61f6898080d701ac074c10b01d32c7c074c06b01d30434074c3ed01d3000c074c41701d303a409dc4e10277192c48240e9821a03a610f80e9964a2572035c00300d701ac074c76b01d304bc074c981163d039e09d817680d701ac073c14d01cf2c8c073c88301cf) (q (ReplayFast.packedGroup 6 0x3a5401dc6e70077151c01dc6f100771b7401dcecf00773dd401dcb1f007732ac01dc4c50077027c01dce9d00771cfc01dcead0077000401dc5e700771e2401dc793007737a401dc11500771acc01dc2a900773b1c01dc6df00773d8c01dcf65007708cc01dc7170077243c01dc3ad00770ed401dc31700773a4401dc7d1007700fc01dcea90077254401dcec30077149c01dc71300770e8c01dc557007714a401dcf7b007714c401dc1a3081500d674e80359afa00d61d080358a8a00d66b9803587d600d66f080358a8e00d637880358dba00d66e780359bb600d636c80358dde00d63e180358e7e00d60ce80359ada00d648b80359bae00d636a80358dca00d648d80358ab200d67e380359eea00d635980358dbe00d64878035806a00ee7b1803b855200ee0ed803b8fea00ee53c803b937a00ee333803b956a00ee40e803b86f2100201ace9d006b35f401ac3a1006b151401acd73006b0fac01acde1006b373c01acddb006b1b6401ac6ef006b1f0c01ac19d006b35b401ac917006b375c01ac6d5006b1b9401ac91b006b3a5401acead006b1acc01ac6df006b243c01ace91006b3aa401acec9006b1c5c01ac547006b1bc401ac6dd006b1cfc01ac001006b3f1c01acb1f006b00ec01ac2a9006b00d402aceb700ab1fd402ac88b0ccd00ee655803b963e00ee7b2803b846600ee4b6803b86a600ee098803b8a360c8201acdcf006b35f401ac19d006b35b401ac917006b375c01ac6b3006b1b7c01ac90f006b2c7401ac2a9006b076c01ac389006b29e401ac5b5006b2c4401ac44d006b15bc06340179c1e005e10c80179676005e097801783ca005e36180179d9e005e59880179646005e6be80179eea005e034801784de005e6e78017812a005e04980179bb6005e2f480178db2005e37780178f86005e2f380178336005e3c480178f26005e0b48017822a005e6f480179d3a005e36880178e7e005e372801792360aa2008cb2300230864008cb1f00232cec008c39d0023008c008c12f00230054008c6af002302a4008c10d0023147c008c0e5002317fc008c46b00231184008c78500231ee4008c16900232cc4008c6010023066c008c78900231e54008cb2f00230244008c011002f200400bc017006b1fac01ac03b006b2c7401ac083006b156401ac68f006b2c4c01ac3b9006b0eb401ac3bf006b031c01ac3b5006b0c5c01ac8ff006b0ba401ac603006b142401ac52d006b03c401ac03500ab018c02ac06700ab06e402ac25f0ced00ee034803b81ea00ee078803b84560b1200bcb1f002f008c00bcd4b002f052400bc073002f1abc00bccd3002f25bc00bcd3d002f354c00bcb23002f086400bcb3b002f0e7400bc015002f147c00bc12f002f02a400bc011002f1f8c00bc801002f023c00bcfeb002f400c00bc415002f043400bc7b9002f17fc00bc46b002f2cc400bc785002f066c00bc115002f35f400bc3a1002f151400bcd73002f0fac00bcde1002f151c00bcdcf002f376c00bc6d9002f101400bc789002f37a400bc6d1002f0fdc00bc00b002f05a400bcb2f002f024400bce9d002f1e5400bcecf002f118400bc0e5002f3dd400bccab002f383c00bc6e5002f0ca400bc73f002f1d0c00bc03b002f2c7400bc083002f1ae400bc19d002f156400bcad1002f35b400bcb13002f245c00bc3ad002f031c00bc3b5002f375c00bc317002f02cc00bc2e9002f1acc00bc7d1002f00fc00bc6df002f254400bc327002f149c00bce95002f0e8c00bcead002f14a400bcec7002f0c9400bc717002f3a4400bc253002f3aa400bc2f9002f3b0c00bc713002f155c00bcf7b002f102c00bc91d002f3afc00bc245002f0c8c00bc345002f005c1c8403b8c0200ee10c803b967600ee357803b821a00ee034803b809200ee137803b81e200ee01d805581160156049805580aa02f605f80bd870a02f617480bd892202f616280bd814e02f613b80bd850602f610980bd83a202f604280bd843602f60c2827480232c7c008cb230023008c008cd4b00230524008c07300231abc008ccd3002325bc008cd3d0023354c008c21900232cec008c39d002304bc008c015002302a4008c51f00230434008c7b9002317fc008c46b00232cc4008c7850023066c008c115002335f4008c3a100231514008cd7300230fac008cde10023151c008cdcf0023376c008c6d900231014008c789002337a4008c6d100230fdc008c00b002305a4008cb2f00230244008ce9d00231e54008c0e500231184008c60100233b3c008c4c500233fac008c6a900231aec008ccab0023400c008c3b100230eec008c3b700230eac008c0bd00232c74008c08300230674008c451002335b4008c9170023375c008c6b300230fd4008c32900231cfc008c743002304d4008ce47002300c4008c14f0023246c008ce0f00233a54008c0bb00231fac008c7e700231f6c008c26300233ab4008c38100233b1c008c1e500231c5c008c16d00230c2c008c95100232384008c90f00233a44008c25300230be4008c43100232204008c54900231534008c12300230774008c0630023019c008c011041d05b664a816d992e05b6322816d8c5a05b62ac816d8e7a12da0a7ce47029f0eec0a7c4e3029f2c8c0a7c219029f2cec0a7c785029f1e240a7cde9029f3a740a7cb2f029f1e540a7c46b029f) (ReplayFast.packedGroup 6 0x401dc02f0077078c01dc1df007700ec01fc071007f069c01fcb31007f3b3c01fc56b007f391c01fc567007f384401fcd7d007f0e7401fcf75007f08ec01fc7f5007f195c01fc69b007f00fc023cf63008f1004023c2a9008f0de4023c2df1bd100fe597803f8ace00fe593803f873a00fe1e7803f807e011e0458047810e011e079804785e6011e17e8047815a011e02287be807f2cbc01fcb27007f0e1401fc493007f0b2401fc2bf007f0bcc01fc2fd007f011401fc075007f029401fcb3f007f0984120403b843200ee59d803b963e00ee357803b821a00ee137803b81e200ee045803b806e00ee1c2803b812e00ee04c8494805f0b1c017c6c3005f10cc017c1c7005f073c017cb31005f3b3c017c0db005f0b64017c067005f061c017c7f5005f0214017ce8f005f3b1c017c045005f3aa4017c717005f017c01740319d3a00c659780318a9600c605d803199a600c66be803180d200c607a803184ce00c66e7803180f200c603f803185aa00c63e880319bae00c62f480319d2600c618580318daa00c6756803192a200c63728031800200c62938031923600c61d180319d1e00c61f4803192220f42016cb1f005b008c016c6af005b334c016c011005b0864016c12f005b0434016cb3b005b0054016c017005b2c9c016c54b005b35f4016c39d005b2c8c016ccab005b400c016c51f005b17fc016c875005b1314016c46b005b1804016cdcf005b2cc4016c031005b3fac016c169005b1f8c016c415005b2cbc016ce9d005b00b401dc1e5007720a401dc6970077184401dc7850077391c01dc2e3007707b401dca1d007700ec01fc063007f06cc01fc86f007f08fc01fc25f007f07dc01fc1f5007f18e401fcde9007f325401fc66d007f257c062403b812200ee078803b81da00ee0e8803b910200ee056803b816a00ee19a803b80ca00ee0c3803b887a19da01cc1e50073232401ac049006b0634042402d843200b659d802d873a00b62ff802d88d600b6598802d898a00b6593802d90ea00b628f802d964600b601a802d963a00b6041802d8dce00b62ac802d803a00b632b802d807200b6232802d81da00b61b1802d810200b60d9802d805a090201ac091006b01a401ac0f5006b03c401ac0ed006b029401ac0a7006b00e401ac81d006b011c01ac7c9112500c610c8031967600c62358031966200c63008031898a00c60978031964600c610f8031899200c602180318e3a00c60bd8031811a00c60f280318dce00c640c8898802f2c9c00bc219002f2cec00bc015002f1abc00bc10d002f0e7400bc55d002f0ab400bc263002f147c00bc875002f08bc00bc583002f180400bc2f9002f12a400bc017006305a4018cb2f00630244018c0a100631974018c60700630eec018c54d00630cd4018c08b00630c3c018c26f00631a94018c01b006306e4018c1b303b9005e242807c80232c7c008c02300230864008cb3b00230054008c6a900231aec008c12f00230e74008cb23002302a4008c011002f15ac00bc0ab002f00c400bc1e5002f1b0c00bcb31002f005c01ac007006b119c01ac969006b129c01ac2c3006b073c01acb1d006b037c01ac7b9006b1f8c01ac851006b15d401ac4fd006b22d401ac23b006b1ae401ac559006b2b4401ac77b006b21fc01ac5f1006b015417640179646005e58f80178432005e59d8017873a005e00a80178046005e3578017825e005e05480178022005e0558017806a005e0f280178d86005e59880178ad6005e01880178d52005e35d8017821a005e00b803b807600fe58e803f810600fe0a0803f8dce00fe2ac803f807e024e03780938f0a024e3dc80938fc6024e42880938fd6024e3f380938476024e17180938ef6024e43f80938be2024e17680938b6a015647f8055908e172a01fc0f1007f08dc0e8403b80d200ee464803b846e03c201ac219006b2cec01acb23006b002401ac461006b25a401acb1d006b1f8c35c40178432005e59d80178022005e2b580179c8e005e6be80178046005e6a580178292005e1d080178a8a005e0398017963e005e357801799a6005e4b780179a7a005e6a980179ae6005e1f580179bc2005e2a380179c1e005e37880178dba005e09780179646005e055801783ca005e36180179d9e005e5988017a006005e1ce8017802a005e05480179fd6005e2ae801789f2005e3a48017811e005e4118017882a005e01880178d52005e35d8017821a005e7ba8017802e00d658e8035810600d60a080358dce00d60ce80359ada00d66e78035922e00d66ed80359bae00d636c80358daa00d637780358dca00d63e18035923600d674a8035807600d63818035894e00d61618035838e00d60e780358f7200d60b4803592fe00d63f180358eae00d6031803580ce00d608a80359d3a00d66f480358e8600d615480359d5a00d63598035806a00fe7b1803f9eca00fe763803f8dbe00fe47f803f877200fe1df803f8e2e00fe487803f8a5a00fe748803f84a600fe0c48676807715ac01dce470077383c01dcd7d00770e8401dc545007701cc01dccd3007725bc01dcd3d0077354c01dcd7300770fac01dcde10077373c01dcddb00771b6401dc6ef00771f0c01dc12f00771b0c01dcb3100772c8c01dcb1d0077020c01dc19d007735b401dc9170077375c01dc6d500771b9401dc91b0077)))) (q (q (ReplayFast.packedGroup 6 0x1b64004c6ef0013002c004c009002f001c00bc0e5002f119c00bc567002f15ac00bc55d002f373c00bc4a7002f0b1c00bcfeb002f391c00bc4f9002f375c00bc0df002f123400bc0f9002f05a400bc7e3002f105400bc749002f1f0c00bc6d5002f2cbc00bce9d002f1b9400bc311002f1cfc00bc91b002f00c400bce95002f2c7400bcead002f1b9c00bc001002f005c00dc6df0037243c00dce910037006c012c0b1004b180c012c5e907a1006e708801b9afa006e6a5801b8292006e1d0801b80e6006e669801b92de006e69e801b9aa6006e6b9801b87d6006e593801b8a96006e6b6801b922e006e6ee801b9bae006e36a801b8dca006e48d801b8176006e00b801b8dbe006e487801b9d22006e2a2801b9bc2006e36c801b8dde006e3e1801b9eea006e655801b963e006e078801b80e2006e033801b9d9e006e0ed801b9ec6006e7b2801b91da006e2f4801b8772006e1d6801b877e006e47f801b83d6006e060801b827e006e3e8801b85be006e11f801b84be006e185801b9bd2006e0d380ce802f32ac00bcb1f002f1acc00bc3e9002f37a400bc3a3002f18c400bc9150a4d002610c8009825e002659d80098022002659380099646002601680098ace002600b80098012006e230801b832a006e0e4801b8fc6006e0348514802f004400bce11002f35f400bc023002f352c00bc149002f0e8400bc545002f01cc00bcb1f002f1abc00bccd3002f25bc00bcd3d002f354c00bcd73002f0fac00bcde1002f2c9c00bc54b002f35b400bc917002f377400bc6d9002f1bbc00bc219002f2cec00bc02d002f15ac00bce47002f1f0c00bc12f002f005400bc0170037400c00dc56700373fac00dc4150037151c00dc6f10037002c00dc6bb00373dd400dcb230037180400dc0250037079400dc77300371b0c00dcb3100373b3c00dc16900371f8c00dcb2f00373a7400dc01b005f1a5c017c039005f1844017c73f005f018c017c067005f0b8c017cdcf005f1e14017c7f5005f375c017c1ed005f1d0c017c6d5005f1b94017c91b005f3a54017cead005f00bc01dc1b30077008401dc86f007708fc01dcde90077097c01dc0b100770aa401dc029006f0c5c2f440299d9e00a670880299afa00a66a58029829200a61d080298a8a00a6039802992de00a669e80299aa600a66b9802987d600a66f08029964e00a62a580299ada00a648b80299bba00a636c80298dde00a63e180299bae00a636a80298dca00a648d80299d2a00a675680298d6600a636f8029921e00a674880299d5200a676480298e2e00a62a380298de200a600580298e0600a60008029966200a605d80299eea00a66558029806e00a605080298b0600a6130802983ea00a61678029992a00a6014803b9d1600ee119803b9d4a00ee098803b9d8a00ee1aa8358806f3dd401bccab006f2c7c01bc17d006f031401bc045006f325c01bc05f006f1164184401b965e006e300801b964e006e10c801b9676006e00a801b8d5e006e086801b873a006e137801b81e2006e111801b83a2006e440801b815a006e05a801b8b06006e0c3801b887a006e042801b803600de0278037865a19da012c023004b1804012c011004b3844012cd7d004b352c012c149004b0e84012c545004b01cc012cb1f004b1abc012ccd3004b25bc012cd3d004b354c012cd73004b0fac012cde1004b2c9c012c54b004b35b4012c917004b3774012c6d9004b1bbc012c219004b2cec012c02d004b15ac012ce47004b1f0c012c12f004b0434012c015004b005c012d003004b159c012cfeb004b1054012c08f004b151c012c6f1004b002c012cf75004b2c8c012ccab004b05a4012c7e3004b2cbc012ce9d004b1cfc012c031004b2c74012c6f9004b1b9c012c6b9004b1564012c03b004b1314012c46b004b195c012c69b004b2cc4012cecf004b1fd4012c743004b0104012c6e5004b246c012ce95004b3ab4012cec7004b1c5c012c025006f018c01bc067006f06e401bc1b3006f22a401bc17d006f373c01bc045006f375c01bc021006f37a401bc6b3006f0aa401bc6df006f017c01bc90f006f097c01bce91006f094c01bc58305f100860fb802183e60082012ce9d004b2cbc012c6af004b0434012c219004b2cec012c39d004b3dd4012c26f004b03c4012c037004b02b4012c639004b02d4012c01b004b078c012c1df004b0b3c012c03f004b3a3c012c53b004b3aa401240418da201062568de8807f2cbc01fc5e9007f017c01fc0890af9006e05a801b965e006e31c801b815a006e0e8801b9102006e0be801b830e006e027801b808a006e00d803f808200fe12782fc80772c8c01dccab00773dd401dc21900772cec01dc39d0077008c01dcd4b0077052401dc10d00772c7c01dc6af0077004401dcb270077384401dcd7d007701cc01dccd3007725bc01dcd3d0077354c01dc54b007735b401dc91700770e8401dcd7300770fac01dcddd007700b401dc56b0077391c01dc12f0077005401dc0170077400c01dc56700773fac01dc4150077151401dcde100771b6401dc6ef00771f0c01dc1690077151c01dc6f10077002c01dce9d00771cfc01dc03100772c7401dc6f900771b9c01dc55900771f8c01dc6b900772cbc01dc4a700770b1c01dcdcf0077375c01dc6d500771b9401dc91b00773a5401dcead0077) (ReplayFast.packedGroup 6 0x23b4018cb23006301a4018cb1d00631b9c018cfeb00633dd4018d00300631f8c018cdcf00630c04018cdd700631fd4018c6b300631b7c018c90f00630c2420a402f873a00be2b5802f821600be10d802f854200be02e817e805b2cec016c567005b120c25f4027882e009e20c814a802f002400bc883002d006e03c801b963a006e034801b8092006e3858026802f006c00bc219002f2cec00bc017005b2c9c016c023005b13c4016c601005b13d4016c009005b04bc016cb23005b1b0c016c011005b2cc4016c025005b2cbc016c611005b00bc016c039005b2c74016c6f9005b1564016c031005b142c016c219005b2cec016c017005b2c9c016c4ed005b006c016cfeb005b400c016c023005b0024016c4f5005b13c4016cb23005b2c7c016c12f005b1804016c6c3005b2cc4016c025005b2cbc016c02f005b1844016c039005b2c74016c6f9005b1564016c415005b3a74016ce11005b35f4016cd4b005b0524016c3a1005b1514016c547005b152c016cd71005b0fac016cde1005b1bc4016c8a9005b086c016ce47005b1b74016cdcf005b376c016c6d9005b1bbc016c7c3005b1cfc016c597005b37a4016c6d1005b1b94016c91b005b3a54016cead005b0004016cecf005b023c016c0bb005b3dd4016ccab005b1f8c016c2e3005b1fd4016cec7005b1c5c016c02d0077179401dcb130077334c01dc1f90077354c01dcd6d00770aa401dc91700773d8c01dcdd7007725b401dc3bf00771acc01dc6df0077243c01dce9100773aa401dc25300773b0c01dc2f9007710c401dc88100771c4c01dc1e90077018c01dc0670077155c01dcf7b0077102c01dc91d00773afc01dcea50077091401dce8b007714c401dc2cf007714a401dc25f0077077401dc3a300770f8401dc0610077149c01dc3170077254401dc51b061500b610c802d967600b600b802d964e00b6276802d803600b67f5802da00600b6011802d801200b627a802d89e200b6591802d825e00b6008802d8c0200b6361802d966200b6012802d965e00b6017802d8c2200b601c802d963a00b637c802d8ab200b6018802d882a00b6288802d898a00b62cb802d9bd200b6454802d843600b6723802d9b9e00b674e802d89e600b60a4802d9a9600b61ce802d8bc200b6407802d8f0a00b60f6802d805a00ee18b803b86e200ee01f803b836600ee123803b81a200ee06a803b87f200ee26f803b85ce00ee17283fc805b2c9c016c54b005b35f4016cf75005b32ac016cb1f005b00b401dc03b0083334c020c8ff00832524020c8470ebd00fe097803f807200fe58e803f8f0200fe3b9803f964600fe300803f8c2200fe10c803f967600fe361803f966200fe58f803f83a200fe440803f831a00fe0cb803f863e00fe042803f85c600fe2e0803f8ef600fe43f803f8c3a17c201dcb270077152c01dce11007735f401dccab00772c7c01dc67d00771bf401dc2d9007702c401dc3e105f100c60978031807200c658e80318f0200c63b98031964600c630080318c2200c610c8031967600c63618031966200c658f8031886600c60e38031839e00c618f803181b600c63ab8031832e00c61718031810a00c63bd803189aa00c62e0803190fe00c647f803185da00c630e80318c3617c2017c023005f0024017c219005f2cec017c017005f2c9c017c4f1005f1804017c01b005f04bc017c6c3005f2cc4017c025005f2cbc017c8a9005f086c20b402d9c2200b61d0802d8a8a00b66b8802d87d600b66f0802d9bb600b636c802d8dde00b63e1802d8da200b6372802d923600b674a802d9d5a00b62a3802d8de200b636e802d8e7e00b63e8802d868e00b67b2802d91da00b6585802d91fe2ae2012c12f004b2c7c012c9d1004b242c012cab5004b0ecc012c4d5004b2c74012c181004b01a4012c21b004b071c012c7ad004b1314012cb09015d006e10c801b9676006e00b801b964e006e011801b89e2006e300801b89e6006e004801b873a006e591801b963e006e2b3801b843e006e00d802583ca00960f080259142009612d8025881e0096012802d805a00be597802f888a00be0bd802f809600be26a802f809200be2d8802f956200be58e802f813a00be37c802f8dce00be236845c805b2cec016c121005b2064016c45d0139009610f8025842200960a2886c8037087c00dc21900372cec00dc4f1003704bc00dc6c30037236400dc8a900372cc400dc7b700371c4400dcb2f003722dc00dc4c500370c4c04640178012005e09780178432005e59d80179106005e00b801b8472006e0e7801b8a16006e3de801b82160e5a00bc023002f04bc00bc009002f220c00bc48b002f180400bc219002f2cec00bc6c3002f13d400bc39d002f1ef400bc56b002f042c00bc21b002f04d400bc7ed002f060400bc4d5002f0de400bc3f9002f0ffc00bc065002f00cc00bc0b7002f0cec19c4011963e004647b80118ca2004616b801184022ad2004cd7d0013008c004cd4b00130524004c3a100131514004c547001301cc004c12f00130864004cb3b00130e74004cf7500132c8c004cb1f001332ac004d00300130434004c6af00130054004ccd3001325bc004cfc7001334f4004cd53001335cc004c3eb00133784004c01100132c9c004ce11001302ec004c54b00131bc4004cd6d0013245c004cddd0013)) (q (ReplayFast.packedGroup 6 0x2e7ba800b9646002e01f800b862e002e03d800b8036002e00580418fea1ae201dcb1f02d100960978025963e0096597802582820096012803b963a00ee0a386c480630864018c023006304bc018c01700630024018c02f00630034018cb2700632cec018c6c300632cc4018c39d00632c8c018cb1f006317fc018c8af006321d4018c601006305a4018c7e300632cbc018c611006322a4018c21b006300c401dcde90077146401dc2df0077202401dc6b70077271c01dc8ff00771e9c01dc8b500770c0401dc559007700ec2d84031843200c659d8031802e00c60118031825e00c60048031805e00c600680319fd600c680180318062010620a8041964e01061ce804190ea010658f8041964601060b48041965e010645480418436010672380419d3a01066e780418fc601063008041802201062a580418176010670880418d8601067678041966201066be80419eea01060208047862e011e03d80478036011e35c80478fea011e005804781b6011e2c180479102011e2f08047881e011e12f804780d2011e031804780ce011e2f280478ee6011e3c0804799a600a2005c8a90017086c005ce470017352c005c14900170e84005c545001735c4005c3eb00173784005cddb00171b64005c6ef00171f0c005c6d100171b94005c91b00173a54005cead00173b1c005c7170017151c005c6f10017002c023c73f008f0004023ccab008f2c7c023c2f9008f0214023c2d9008f0124023ce8f008f3aa4023cec3008f1c4c023c557008f3dec023c72f008f102c023cf63008f3d94023c91d008f25b4023c51b07ad010610c80419676010600b8041804601060978041801201060178041801a01067f58041a00601060188041882a01065938041873a010643a8041963e0106591804182d2010659780419152010610d80419c8e010630080418c22010674e80419b9e01063f180418a96010670880418d8601067678041966201060a480419afa01066a580419eea01066558041807e01062c1804183d201060c680418bc20106207804183ea010611f80418bca01061718041992a0106058804199a601063fa80418bd2101a01fc8a9007f086c01fce47007f052401fcd4b007f32ac01fcb1f007f0be401fc085007f0b6401fc4d5007f23fc33e4031963e00c65918031843200c60118031825e00c600b8031801200c60178031801a00c659d8031873a00c60b480319d3a00c670880319afa00c66a58031829200c61d080318a8a00c62a38031964e00c62a580319ae200c61f580319bc200c637880319b9e00c66ed80318db200c63778031801600c643a8031965e00c64548031843600c672380318f8600c639f80318c0200c630880318fc600c63618031966200c645780318bfe00c600880319fd600c605d8031811e00c676780319f8e00c603980319eea00c6801803189c600c613180318b0600c617c8031810a00c616c8031809600c626a8031809200c674980318b6200c647f8031963a00c675680318df200c635c8031800200c62ac80318fea00c676380318e2e00c601d80319bd200c63688031806200fe372803f868600fe48d803f8e2a00fe747803fa00a00fe754803f8d6200fe761803f8e9200fe389803f80ee1cd201dc12f007722a401dc21b00772c9c01dcb1f0077202401dc0210077193401dc62300771e9c01dc1b300772b3c01f40319d9e00c674e8031874200c62a280319ae200c61f580319bc200c66ed80318db200c637780318f8600c6597803185b200c674980319d5a00c659880318fea00c676380318e2e00c62a380318de200c600580318e7e00c60008031963a00c67ba8031995600c658f80318da200c63728031923600c674780319d5200c612980319d8600c648780318e2600c636f80318e5e00c635980319ef600c66eb8031903600c648b80319ef200c66b680318e6200c66a98031923a00c669e803183f200c61eb803187ba00c666980318a3600c61f880318bee00c643f8031926a163a006cb27001b2cec006c39d001b159c006c21f001b1b2c006c51f001b21d4006c2f9001b10c4006c881001b1804006c71d001b160c006c1e9001b048c006c23f001b018c006c067001b0604006c4c7001b097c006c00d006303440d5402f825e00be011802f843200be59d802f873a00be591802f963e00be3de802f900200be2b5802f843600be41a802f8a3e00be2ff802f869600be230802f965e00be3c2802f8c0200be090802f82d200be3c4802f8f2a00be0bf802f890a00be06c802f896a00be47e8802802f002400bc883002f086400bcb3b002f0e7400bc017005f119c017c02d005f001c017c4f5005f0024017cd7d005f008c017cd4b005f0524017c3a1005f1514017c547005f01cc017c12f005f2c8c017cb1f005f32ac017c6c3005f071c017cb31005f3b3c017c069005f018c017c067005f2c74017c6e7005f1564017c141005f110c017c3c5005f0ff4017c4d5005f0114017c379005f23fc017c90b005f2494017ce9d005f00bc018ce4700631ef4018cb2700633844018c0bb0063152c018c4ed00630c2c018cd710063165c018c3dd00630fac018cde9006334f4018cde100631b5c018c6db0063354c018c6ef00631b74018cd6d00631f0c018c91700631cfc018cddd00631b44018c6e50063246c018cde90063) (q (ReplayFast.packedGroup 6 0x2620c80098ab2002610c8009967600261ce80098012002e2b5800b8156002e260800b803a002e2e9800b8d36002e593800b81e2002e40e800b965e002e07a800b815a002e05a800b8092002e31c800b85960ff2004c77700131064004c00b001100163bb80058832001610c8005967600162b38005801600164638005800a105a005c21900172cec005c39d00171abc005c0ed0017207400e40098eee00264638009910600262f08026800f2ccc003c009000f2c94003c219000f2cec003c39d000f2c8c003cb1f000f002c003c007001b119c006c02d001b003400ac809002b29f400ac35d002b156400ac20d0325003610c800d96460036156800d92722c9a005c00900172c94005c21900172cec005c39d00172c8c005cb1f0017002c006c011001b003400ac56b12b9003610c800d96760036592800d90120036591800d963e003653e800d86ba00361ce800d8bf20032009c4f510c5004659280119012004653e801186ba00463b180118ab2004659d8011821a004600680118aba00461068192801b2c94006ca7d001b1d8c006c559001b0bc4006cb2f001b2024006c091001b1b34006c193001b199446d400b8012002e005800d964e0036592800d90120036097800d8432003659d800d873a0036591800d963e00362b3800d801a004645080118d86004659880118022004e28f80138bfe004e4578013802a004e00b80138ee6004e00d80138216004e110801382e2004e02180138b52004e3c2801389c2004e0cd801383da004e32580138b62004e1bc801383e2004e31180138c52004e3dd801387fe004e012801384ba004e05a80138992004e485801380262cba012cb31004b0094014cb11005328b4014c55900531624014c2710e190096598802592ea009606380258b1200960ec870c803725745924017964a005e4048834802b002400ac00b002b2c9c00acb25002b086400acb3b002b159c00ac00d002b05544ae40118432004659d8011825e00465918011963e00460048011964a00464048011801a004645080118d86004659880118ace00460058011964e00461ce801189ea004627680118022005600a80178216005e110801782e2005e021801789c2005e11280178c96005e2d88017839e005e0e880179192005e1bc80178d82005e30f8017898a005e0378017963a005e1ff80178e1a005e37c80178dce005e42380178ab2005e0638616802b002400acb25002b00344ae40118432004659d8011825e00463618011966200462b38011873a0046591801184b60046085801182e200460218011844a00460e7801183a20046262801180d2004630a801186be004658e801184f2004650e86b8801b0024006c00b001b2c9c006c023001b2c7c006c219001b2cec006c39d001b159c006c875001b04bc006cb23001b0434006c6af001b0054006c51f001b17fc006c485001b1314006c46b001b2cc4006c00d00230794008c5e7002307b4008c25d002302c4008c0ad002302d4008c0b90023180c008c42500230d8c008c3ff00230194008c4c900231334008c177002300cc4ac400d963e0036592800d821a0036021800d90120036135800d8c2a0036134800d8ab200361ae8aa680172c94005cb2312710026004800b9106002e10c800b9676002e00b800b8012002e6be800b8046002e6a5800b8292002e1d0800b8a8a002e2a3800b80e6002e097800b873a002e7ba800b9646002e58f800b9956002e801800b8d86002e598800b9d9e002e005800d81ca0036233800d8ace00362b5800d8aba00366e7800d894e00360e3800d839e00367f5800d9c8e003620a800d9bbe003606f800d891a0036034800d80c60036033800d8f7a00360b4800d8fc600361fe800d963a0036593800d9c220036597800d9d3a003626a800d808a003635c800d817600362a5800d830e0036378800d91fe003602f800d8fea00366b8800d8dba0036492800d87d60036185800d9bb600361ee800d8db2003669e800d8dde00366a9800d8f8600366b6800d8e7e003648b800d9bae003636a800d8dca003648d800d86120036487800d8dbe0036359800d8f0e37a2005c01700170024005c12f00170864005cb3b001700bc005cb270017002c006c0d71145002e591800b963e002e011800b8012002e10c800b9676002e097800b8d86002e598800b802e002e017800b801a002e012800b8062002e2ae800b8ad6002e593800b8c02002e308800b8fc6002e11d800b801600466f480118a32004616f80119012004635b8011938e004647f80118f4e004645a80118ab200463b980118f02004601c8011949600462d880118ffe00462bd8b1c80172c8c005cb1f00170864005c023001704bc005c01700170024005c02f00170034005c7e300172cec005c6c300172cc4005c0250017373c005c8a900171804005c611001700ec005ce9d00173fac005d003001700c4005c55d00171054005c56b0017391c005c01100173844005cb2700173b3c005c1490017352c005cf75001732ac005c00b0037036c00dc583003707a400dc18d0037220400dc5e1003725ac00dc25f003707d400dc23f003701a400dc0630037019c00dc5e500371dcc00dc78100370b8c00dcc95003702c400dccd300371fd400dc029003700dc203400b825e002e6e7800b8a96002e05d800b9afa) (ReplayFast.packedGroup 6 0x110c006c43d0019005e58f8017800a005e35e84168027001c009c21900272cec009cbb9002713d4009cb1f00270014009c9050027004c00bc01700372c9400dca7d0037165c00dca431579005e002801790ae005e0098017916a0fb2009cb1f00270014009c6bd082d001e0038013800a004e58f8013920a004e10c80138026005e296801a80272ccc009c21900272cec009c00500272c7c009c01700272c94009c6bd00272414009c0070027215c009c39d0027006c009c5ff00271314009c46b0027004c00ecb31003b22e400ec04b003b082c00ecb1d003b04ac00ec01d00432284404401d82ee00762668476802f001c00bc005002f2c7c00bc905002f086400bc017003b14b400dcb3b00370e7425540179646005e58f8017800a005e42b8017802e006e025801b8d7a006e243801b91060ff200bcb3300270014009c00700270864009cb3b00270e74009c77d0027274c009c59d0bfd001e59980078026001e08380078432001e59d80078036001e58f8007800a001e35e8007920a001e00380178856005e27b80179012005e42b8017802e0076025801d918e00760f0801d88d60076598801d9172007642a801d931200760a8801d89d600763af801d87be007658e801d965e0076034801d82560076158801d83a20076015801d803a008602d80a0803b05dc41c40139666004e01080138432004e59d80138036004e00380139012004e5918013963e004e002801390ae004e00b80138096004e48280138ce6004e29680139272004e593801383c2004e009801d94fa007641c801d957a00760bc801d94860076520801d947600764e3801d88ae0072010c0170043006c010c21b00430864010cb1f00430014010c8570043012c010c905004319cc010c52d10b1006e58f801b800a006e003801b90121c82003c021000f005c003cb25000f001c00dc21b0037001400dc8570037012c00dc0250037078400dc10700372c9400dc0dd0037180400dcb1f0037241400dc6bd0037006c0c04025809600960838025843600960f0802382ee008e0bc802381de1802010c01700432c94010c0070043086c010c21900432c7c010c0050043215c010c04b00432414010c673004314b442c4007963e001e00280078d7a001e441800680371fdc33a4007800a001e58f8007920a001e003801b802e006e7f5801b8042006e00d80238d6e2aca00dc21900372cec00dc46b00373b3c00dcb3100372c7c00dc0050037006c011cb250047119c011c60100471314011cd4b00470524011c3a100472ccc011c555004735f4011c5450047151c011ce47004701cc011cde90047215c011c04b00471af4011c90500471944011c11d004732ac011d00300470024011c17b00470ff4011cb2f00473a74011c12b004714dc011c1af0047373c011cb1d00470b64011cd630047377c011c5bb004713ac011cd7100471b5c011c3eb00471014011cddb00471b74011c6d100471ce4011c3f700471f0c011ce9300473ab4011c0010047008c012cb27004b3844012c0bb004b13b4012c6e5004b1054012c91b004b0c64012ce8f004b3aa4012cec9004b1c5c012c025004f1ad4013c7a7004f334c013c773004f07e4013c459004f354c013cec3004f35b4013c713004f245c013c72f004f375c013c409004f1acc013cf7d004f1b7c013c731004f243c013c783123900967678025874200962a280259bbe009636b80259ae200961f580259bb60096368802587ee00963e180259d26009675680258dca009648d80259d1e009675480259d92009638b80258a8e009620280258dba009639c8025800200965988025901e0096406802587120096761802589fe009675280259d16009648780258dbe009635980259bae009648b80259ada00966a980259a7a00960fc802587ba00966698025861600964a080258822146a011c6bd0f79008600b8021963e008600280218432008635e80218ce600864418021964a008658f8021964600860028021920a0086296802190ae00860258021890e0ff2003c219000f2cec003cb1f000f0014003c01b000f2c94003c017000f087c003cb1f000f0014003c857000f012c003c6bd000f0864003cb3b000f2ccc003c021000f19cc003c0070047119c011cb2f00471804011c44502f5008610f80218992008624180218c0205ea00dc7c10e41005e5998017963e005e0028017920a005e10c80179676005e4e980178036005e00b8ab280371df400dc249163d005e3be8017963e005e10c80179676005e00280178d7a005e1ce80179646005e4828017964a005e00b801b8ce6006e22e801b899a006e25c801b8042006e3f0801b964e006e279801b8496006e051801b842a006e2d6801a80431df4010cb1f0043126c002401b8462006e31b879a802f274c00bc77d002f001400bc219002f167459d40158096005645a801582f600560d7802080231e2c008c78d002315642bf400d8a6e10ca002c0050ed5002e597800b86e2002e197800b85460bca004cb1f0013242c004c7f70331001e10c80079676001e58f80079216001e06c8818800b2ccc002c007000b1ddc002cb23000b1bcc002cb1d000b1b8c002c6f5000b04bc002c023000b0864002cb3b000b0e74002cb1f000b1d6c002c069000b0014004c00900172c94005c0110e31002603480098eee))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc040cafd01032c94040c67f01030204054c829015302a4055c9650157085c3c240a9835202a640980a9838e02a658e80a98cbe22c2053c099014f15ac2f140a5937a02964e380a5813e029618080a38ed6028e0cd8784813f15ac2dc40998ada02665078099898a02665068099966202664098099963a02664fe80998fc6026635c876a812b15ac04ac5dd012b15b404ac7e3012b023404ac7910f09017e591805f96ee017e2b5805f8ada017e04a805f964e017e1fd805f8432017e0f0805f853e017e10d805f83fe017e58f805f964a017e363805f9022017e2d4805f80be0b7a04ac5dd012b078404ac1ff0d8d024e58f80938f4a024e01388de80070884001405f8872017e2f1805f83ae1fba001cb1f0007024c001c00300bf2c8402fcb8100bf086c02fcb2500bf1dac02fc5a900bf1e1402fc81100bf199402fc19b00bf023402fc05f012b2c8404acb23012b1e1404ac521012b1abc04ac15f012b23fc04a408d93fa0232001c09300072e040014097926e0256349809595f602560b385ae812709f4049c10d0127086c049cb2501272c8c049c12901272044049c10b01272c84049c7850127057c049c5a5012723fc049c59301270064049c9370d25006610d8019964a006600c8b1e811b281c180408b83c203da03bcb2900ef0a5403bc077053d022602580898d6e02263948176810f1ddc59940858f422022040c777166501fe590807f8bfa222203ecb1f00fb0014307407b844e01ee11e8b1480f3234403cc06f00f317d40e34077966601de2b6807780ee01e612c807994fa01e62b58079967601e603c807b8d0601ee58f807b8fc601ee55c807b8ec601ee47f82b480f32e4403cc25900f31a5403cc43900f328ec28c407784b201de5c88077964201de5928077849601de59380778ad601de2b68077967601de2d38077966601de3418077927a01de4a58077887201de5038077834201de2e283d280eb32ec03ac593197101ce49b892a80bf252c02f40719d5601c6754807190f63a2a034c6bf0bfd019e161876c80cb01b42cf4063874a018e27a806395ca12aa030cb2700c30024030c81500bf24dc1764009964e00260b280098b1600261e9800880bb1fe402dc5f710c901565938055838a22ca027cb27009f3844027c54b12a500fe598803f865e00fa023c801109101160ca8045831a011658f80458c9a01162d88045912201160908045809601161bc8045965e01161978045814201160be804585ea01161798045820a0116152843080870e642ad40418eea2c9a01fcb31007f0e641c1403b8efa2cca01cc6b700731a6c01cc1b106bd00de58f8037800a00de59080378d5e1a32019c5b10067192c019c1d7006707c40ae4031822e209a017cb31005f2534346402b83e21fca014cb21005317dc346402792961aaa012c663004b030c32940239676008e10c802390d22c82010ce950ec90076591801d8dda1e8a00bc6af1135000e591800380061482008c01d00232ca4008c01d00230934008cb2300230b7c008c8ff002329f4008c7630023005c008cb2700232044008c39700230964008c01100431e3c010c45300431e6c010c18f10ed0076591801d85be007647f801d94fa00763b1801d90220076404801d80221e1200dc0051651005e49c8b22802b079c00ac1fd0ca5004e3c48013964a004e12b837e801b1784006c809001b2004006c583164900263c98618800f2d74003c5071151001610c80059676001600380058ad6001658f8005800a002600b8009801a002659280098012004e35b88bc801b2c7c006c9051089002672380098432002659d8009963e00260028009800e0026009800983ca002635e8009920a0026328800990ae002639380098096002600d800988d6002659880099666002600e80099c2200266a5800988ce002623080098be600261d080098aaa00266be80098a8a00262a38009964e00262a580099ae200261f580099bc2002637880098dba002605d80098ee600267678009898a002600b80099fd600260ab8009801a00266558009804600261fe80098012005630080158256005629b8015965e005674e8015802a00866e78021963a008616c80219bd200866ed802189d6008639c80218dae0086368802188b200863a180218dde008637280218f86008648d80219d26008674780219d5a008675480219d8e008676180218e2e008638980219d3a008659980219662008645c80219d9e00868018021967600862ae802187de00861f9802187b6008620a802185e600867b18021909600863978021881200867be80218e62008648e80219d7e008675280219d16008648780218dbe008635980219bae008648b80219ada00866a9802183f2008666980218bee00864a08760803b1af43de401b802e006e591801b800a006e42b801b8026006e393801b8096006e0f2801b801a006e10c801b9676006e1ce801b894e006e58f801b920a006e296801b9252067a00bc219002f2cec00bc567000d004e10c80139676004e00380138ad6004e58f8013800a004e35e8416801b0864006cb3b001b001c006c56b001b2ccc006c219001b2cec006c007001b2c7c006c005001b1af4006c7bd001b2c9c006c4f1001b142c006c555001b004c006c857001b005c006c1e5001b25a4006cb1d001b16fc006cb2f001b) (ReplayFast.packedGroup 6 0x1df404bc1a9012f021c04bc1e5012f035404bc0d9012f2c9404bc6cb012f025c06dc44101b710c40e840d98c9a036606c80db888a036e59780db8b52030a06cc1a901b31abc06cc17701b3012c2d840d58046035600b80d59296035649b80d5803203563be80d5835203560f280d58d5e035606a80d9964a036632680d981b2036e0bb80db809617ba06cc08701b3079406cc43b01b3110406cc43103a1035601180d5803203563be80d58352035604380d583ca035636580d5812e035622080d58862074204bc023012f005c04bc94d012f2cc404bc77d012f06a404bc087012f07940354023802e008e4a680239662008e4a580238032008e0f280238d5e008e10c802380de008e2e880238066008e0368023963a008e0d480238d5e008e2de80238112008e06e80238cbe1e1200bc1a9002f021c00bc1e5002f025c00bc023002f178c00bcb31002f131400bc017038d025e00c80978efa025e0d48097810e025e0f280358d5e00d610c80358ac600d6037803580f200d60738035963a056a00cc77d003306a400cc0870033079400cc6af0033086400ccb230033028c00cc785003302fc00cc0970033086c00cc21f00331eb400cc1690033178400ccb2f0033036c00cc019006b158c01ac693006b1f5c01acb27006b010401a4019929a006600c8b30812f2c9404bc5a9012f1e1404bc0a3012f1abc04bc219012f035404bc8c3012f199404bc15f012f23fc04bc0d9012f023404b40d5964a03562fd8808808b04cc58e40198efa006659180198f0a006605180198ed600660d48019810e00660f280198d5e006610c80198d3e00660718019926e00664a58019803201163d68045808a03562e880d580de035616180d5902e035623580d58872035606d80d58fb2035606a8b24808b059c022c7d7008b0bb4022cb27008b011407dcb2501f7087c46140db843e036a071c76b01c706a4071c1e501c71abc071c21901c7158c071c68701c70b0c071c81701c711ac2f140378a5e00de1d28037839e00de0e38037844a00de037803781c600de01b824c81c701bc071c3a501c70434071c0e30d1903de0bb80f781fe060207acd5301eb355407acd4b01eb1a744a840f38f522c8a078c12f01e30484078c5b101e302bc59740ef843603be3fd8b2481db192c076c8d50b61017e02f8b3281c3078415040df9652037e0f0829c81bb170c55940db9676036e3f180db8b72036e04680db8602036e21c80db96021d8a06ccb1f01b313dc11440d5808a2c9a068c4370f09033e30080cf964a2022057c04b015d001e594800780fa001e3d680079652001e00280079642001e58f80078156001e3e080079012001e59280078f0a001e26080079666001e3be8007808e001e593800783fe001e58f800780fa001e4418007800a001e5908007806a001e2b180078ba2001e0b380078066001e45a80078d6e001e2218007888a001e00380cf8166033e3ee80cf88d6235a01ac06f006b01e401ac1d1006b071c01acb1d006b119c01a40c5815a0a6a060c3a510f902fe3ca82bc816b2c7c05ac8a7016b23fc05ac0b5166102f655a8b0881772ccc05dc0510ab102e60d88884816b001405acb1f016b01f405ac8f7098502b612b80ad84a202b204ac095003502ce22180b3887a02ce0b180b382d610ca04ac56b012b0254599405f80be02ce10c8b2880e33a4403840af8e4602ba058c1e1016308842b240af844221ca056cb25015b2c9c44340a981522c7a030c06116410096340802480af015c5994047808e2ca2039c073167502ae04384c0815303ec28140258412009200cc2210031015e38f80568087010c59d40a7815e2cca019c681006502964628b3a81332e04126409596760256102809580be2ca2026cb230013000c004c09500132534004cb310013252c004c93700130e94004c05f00130024026c10d009b1dac026c47d009b04bc026c099009b2cbc026c32f009b0244026c7c5009b0134176409f87f60a72048c6510123027c048c161012101361bc804d965e0136598804d8ed6013623e804d83f60136097804d886e01360b0804d8f260136592804d80de01362d8804d964e01362c8804d963a0136153804d8b1a013602680a58212029617980a585f6029606e80a581fa029645480a586de038204fcb1f013f194404fc64b013f058404fc5bd013f0bb404fcb1d013f080404fc97906650266086809993a202664198099824202661168abc8013000c004c00901332c9c04cc3fb0541024646182ec8013000c004c2a100130024048c939164900261fd800984b200260018009812a00264a58009926e00264a18009874a00263418009891e0026048800980120bb2048c6c1012329ec048c50501232af4048c091066d017e591805f8432017e02f809980060266085809983c20a5204acb21012b042c04acb21012b2c8c04ac05f012b086404ac003012b078414a40819646017e04a805f964e017e1fd805f8132017e052805f96ee017e2b5805f8ada017e02f8081888e0206310808195760206592808195fa020633f808183ca020610d829e80bf026402fc05f01032c84040c0a7010315ac040c447010315b4040c94d01032cc4040c94b01030294040c09f01030254040cb2701030fec040c29101032acc040cabb01030a34040c51901031f8c040ca7f0103)) (q (ReplayFast.packedGroup 6 0x21609e8085964a02160158085810a038606780e1920e1e6206ec00501bb078406ec03701bb019406ec0b901bb11ac06ecb3101bb038406ec0bb01bb1a3406ec1d701bb00ac06ec0dd01d32c74074c5c101d3039c0d440e19666038623080e188ce038605c80e1806e03860f080e18386038646380e18fda033a06ec03701bb02e406ec1e101bb2ccc06ec46101bb119c06ec04901bb04ac06ec0e701bb137406ec8c7019d02ee00d80bb91a202ee02d80bb8bfa02ee58e80bb8092039a05ccb2f0173019405cc90b163d017602e801a810f0014043c5b1010f07c4043c7f3010f075c346402b800a00aa032c00500cb006c032cb3300cb00dc032c1e100cb2c7c032c07d00cb02ec032c1a900cb004c032c0dd00cb05dc032c0b900cb1adc032cb2500cb2acc032c7b500cb192c032c65100cb16f4032c08700cb18bc032c61f00cb2c74032c68d00cb11fc032cb3100cb11ac032c06501c3092402140dd80fa0376025864a8173001405cc01b01732ccc05ccb1f0173004c05cc037017306a405cc0bb017301f405cc1e10173137405cc0f7017305dc05cc13901731adc05cc6ad01732acc05cc56901731c4405cc64b0173194405cc08701731a3405cc3a5017317fc05cc48b01731f042cc40878036021e0a1808780de021e08e80878096021e59980878112021e0bb808781ce021e04380b98b3202e63ae80b98bd602e634d80b986be02e60c580b8817701f405dc2210177086c05dcb250177057c0794037806e02ee3be8b32806f01f401bc0371069028e00280a38d1a028e161876a806f209401bcb23006d00ee0098b1e807322ac00d40378ed600de01c8037806e00ee35b803b83c200ee097803b8dd600ee374803b8dc200ee376803b963a00ee0e3803b80da00ee59880ba80732c7c01cc01b007311ac01ccb3100731abc01cc039007716dc01dc03b00a30014028c01b00a315c4028c66b069100ee002803b803600ee01c803b8b6e00ee01b803b966600ee3be803b8d5e00ee41a803b84b200ee10e803b965e00ee235803b966200ee230803b814200ee2b8803b8b6200ee1a4803b8c5200ee337803b87c22c9201cc0050073006c01cc03700731adc01ccb3300731df401cc6af007320d401cc46b00732cc401cc051007306b401cc03b0073131401cc8bb007300e4051c571014705d4051c54301471624051c0bd01471a34051c7c508fd00ee599803b8efa00ee10e803b965e00ee2228037964600de2b5803780fa00de051803781ba00de01d8037815600de01b80e188d6038659980e1966203863be80e180a2038607080e9964a1c62070cb3301c31284070c6ad01d100de05180378ad600de01d8037897200de110803780fa00de0f08037821200de41a803784b200de400803781c200de5938037963e00de5998037821600de25f8037901200de225803789d200de01b8115964a04560e58115825a09ea085c01b02172c7c00941098efa2cca07fc15b01ff04ac07fc21b0e09028e05580a39666028e30280a3963a028e59180a38efa028e07f80a3965e028e01f80a381ba028e05180ba81ff207c58f40ab93a62cca01dc221007703fc01dc4e70077120c01dc0050077181401dcb1d00772c8c01dc1e1007701f401dc375007703cc01dc5cf0077037401dc0a300772cbc01dc03f007700ec055cb33015715c4055c83501571f5c055cb27015702ac084c6a30ab103fe1bc80ff8bda03fe03e864a81fb05dc0ad40fb967603ee27680fb8aba14ba071c6a701c705ec071c43b0a6d03363268120816302c4594409592162c7a02fc00519a1006e5908005812a001600d800582160016002805f83c2017e066805f963e017e02f80e381c603ee59280fb80222cca071c00501c72ca4071c21b01c7042c41f40998c8e23ba02fc01b00bf017c04ccb3b0133157c04cc0050133042c04c40c5817e084a056c0490305026605680998132031206ec6ed0ed5036e1ca845c81b3094406cc4ed0b4902ae26280ab847602ae08f8608807f2cc401fc46b007d025e46e83c681170994599406b81562ca201ecb29007b094401ec55f053900d606a82ec80472cbc011c37700471114216401d8eaa2c7200cc06f003301b400cc5d100332c7400cc5bd0065004e00c801380260076260801d83c20076040804c8033004c00cc4c10033078400cc6af0033086400cc0810033000c00cc68d003301bc00cc76b0033028c00cc12f00331d6400cc8170033178c00cc03500331a8c00cc01d0ab1005e03780178116005e0d48017963a005e40b801780f2178a009c1e50027021c009c77d002706a4009c0190027005c009c3a5002724dc009c94b00272534009cb310027008c009c013007b05a401ecb2f007b1a5c01ec32f007b073401ec03d00d72c94035c81100d707ec176403d966200f64b2803d8cb622a2009c09700272c9c009c013007b221c5924013802e004e0118013929a004e59880138efa004e0d48013810e004e0f2801380d6004e3578013802e004e4a58013812e004e59380138032004e2228013965e004e59180138f0a004e0118013929a004e59880138352004e043801383ca004e2ed80139586004e06c8013807a004e466801281b3281c06cc73b01b310e406ccb1d01b311ac03240d58f722c8a04bc023012f005c04bc94b012f24dc04bc019012f) (q (ReplayFast.packedGroup 6 0x96402bc0b100af043402bc43b00af078402bc4cb00af056c02bc0fd00af060c02bc41d00af274c02bc05700d30414034cabd00d320cc034c4bb00d30b4c034c7cd00d32074034c76f0115011e00d804780de011e2fe81d0807b15a401ec069007b2cc401ec46b007b088401ec037007b037c01ec24b007b096401ec1e1007b02c401ec10d007b10ec01ec03d008f0204023c0470133075c04cc2250133007404cc12b01332c7c04cc64b01332c7404cc04b0133136404cc5bf0133041404ccb2f01330ddc17a403d844200f62b4803d806e00f60f0803d807a026606f809984960266592809984b2026610380998406026658a8a7c810302c4040c10d00cd00760e9801d839e0076036801c80d3006c034c22100d300dc034c56900d3037c034c24b00d30964034c1e100d302c4034c10d00d32524034c93500cf2c94033cb1f00cf1934033c0d700cf0324033c89100cf16c4033c04b00cf0264033c71b00cf04f407140518036014600280519646014627a8051806e01460588051821a014611080518ad2014606f805183c201463e7805180a2019e0d4806780ce01a6235806988ce01a62308069966201a61fd8069895601a61f1806980d2020644b81d080d3006c034c10d00d306dc034c43100d3258c034c4e700d3040c034c10100d3060c034c17f00d3012c034c15b00d31544034c05700d321ac034cb1d00d3212c034c3e505f9019e0d48067806e019e0f0806789ea019e0588067821a019e2b48067838e019e060853280a30014028c01b00a300dc028c0b100a30434028c1e100a32c9c028c68d00a31a4c028c7e900a3019c028c8d100a32194028c00500a3006c028c1e100a300dc028c0b100a30434028cb2700a31a34028c69300a31fa4028c22100a315a4028c0df00a311ac028cb3100a317f4028c06900a30d6c028c0bd00a31c8c028406989ea01a625580698d0601a64438b2480cb13540c140478036011e0da8047837a011e1d280479296011e23f8068808311ac409402f96660202003cb23000f006c003c007005f2cec017c0131665003e002800f8f0a003e3b5800f858610da006c005001b006c006c06f001b01b401740078036001e03280078d5e001e59980078082001e01b80078f5a001e4338007801e001e48580078f0e001e0238007965e001e5928007964e001e003800d801a028605380a1963a028609580a182b602861fe80a1814202d621e80b58886228a053c01b014f23dc053c6af014d001e01b8006814f006c053c005014f06a4053c785014f01e421b400f8036003e357800f9666003e01b800f80ca003e00780a78f0e029e59280a785ae121a007c00f014f159c55940418036010600780418ad601aa007c00f00832ccc020c0b5008300dc020c0b900830104053cb31014f11ac053c5ff014f05a4053c007165d010600d8041814e01065e1804180821e12053c01b014f0014053cb33014f003c053c6af014f00dc053c867014f032c053c0b9014f02d4053c76b014f04bc053c065014f1a34053c935014f2524053c0cf014f0344053c0a701b32cbc0b440d1930e1e12067c01b019f0014067c6af019f23dc067c4370f09032e00d80cb8d5e032e02580cb82b6032e26a80cb963a032e2fb8086816b0e9405ac78500830014020c01b00831abc020c06500831dac020c12f0083158c020c07900832c74020cb33008300dc020c8670083056c020c2c3008311ac020cb3100831184020c46700831eb4020c4c10083010405ac6b7016902f600d80bd800a02f61d280bd81d602f601480bd81ce02f60ad8b1c814f00dc053c0070955010600280418036010635780418ae2010601b80418f5a01063eb8041964e01062f08041817e010602080a79666029e3be80a7801e029e03280a78ac6029e01480a780de029e02d80a78ff2029e58e80a78ea6029e26280a788ce029e0ad80a7831a029e06780a782fa029e05080a7965e029e48580a7817a029a05cc01b0025003e00d800f9666003e032800f8d5e003e01b800f80d6003e3d6800f90ce003e00780b9843e02e65928808816b033c0be400f801e2002042c379010b139c042c445107901f62de807d809601f60938b1c801f1784007cb27001f003c03ec0cb00fb035c03ec46100fb1f0403ec10f0865003e00d800f8bc2003e357800f810a003e007807d824a01f6096807d825601f605f807d8e2201f658e807d8dee01f603e80b58f621702042c01b010b2c9c042c6af010b021405ac0cf016b119c05ac441016b071c05ac07d016b01bc05ac04b016b021c26a408581c602160bf80858096021626a808592c60216037808680fb178403ec17b00fb05dc03ec00f00fb04b403ec0bf00fb01040674065803601960f2806583c2130201bc005006f019401bcb1f006f01f401bc8f7006f034401bc037010b0784042c2c30ed500de0428037844200da042c005010b006c042c46b010b2cc4042cb33010b0194042cb23010b0784042c037010b0a34042c28b010b086c042c0b5010b2c94042cb1f010b01f4042c4f7010b2c9c042c8ff010b15c4042c593010b1e14042c0d9002100de03e8037803600de002803788d600de598803788c200de2338037806e021603280859646021605c808583c2021606e808580de02160df80858d1a02163f68085915202160eb8085926a) (ReplayFast.packedGroup 6 0x7601e801d8ad200761d2801d803200764a6801d897e0076255801d820e007629b801d88ce007649a801d9292007601b801d81620076086801d8ae2007658f801d8442007606f801d84b200760f0801d888a0076016801d8692007607f829280332c8c00ccb31003311ac00cc037003302c400cc10d0033006400ec01d00630784018c46b014500762b4801d83c200761d2801d897e002200ccb31003311ac00cc03100330e9400cc041003323ac00cc483003300f400cc221003300dc00cc0b10033043400cc1e10033007400ccb2500330fb400c40158092005600a804d9062194a024c015009307bc58a4019800a006600d801988d6006658f8019803201263b58049838e01260e98049858601263748049823201262e8804980fa00ca020c01b00832c7c020c037008302c4020c10d00830784020c94b00832b94020c04100932c94024c027008b03c43b54041800a010658f80418442010601b80418ad2010606f804184b201060588041821a010612b804184960106030804190160106360865080632cc4018c46b006300dc018c0b100630434018c1e1014500b658f802d964a00b6448802d955200b62298b2280472c8c011c81d004700f4011c037004702c4011c10d00470884011c0490047008c016cb2f005b04dc016c8b7005b2cc4016c399005b0784016c1a9005b00b4018cb1d006301b4018c2b70063182c018c0410063074c018c11b00630be4018c05900630dd40bf402d803600b658f802d8b7e00b603c802d810e0eca011c0050047006c011c02d00470124011c221004700f4011c037004702c4011c10d00470784011c1a9004700c4011c68d0047008c022c079008900c60f0803080470014011c01b00471a34011c07900472c74011c03f004722dc01140318ad20132016c005005b0124016c81d005b00f4016c221005b00dc016c569005b037c016c259005b02c4016c10d005b0784016c02d0063201c018c8b7006315c4018cb2f006300c402bc46700af118402bc53700af008c029c01b00a71dac029c0af0065008e00280238036008e59780238d1a008e014802380de008e0118053963a014e2c080ac80630014018c01b00630ddc018c05d0063036c018c68d00630e94018c949006300e4018c9350063100c018c4f5006314fc018c84f00632c54018caa9006324a4018c09101e500b601e802d8ad200b60f0802d966200b6235802d873200b6021802d805a00c600e8031964a00c60188053965e014e01f8053963a014e20d805387da014e2eb88d880630884018cb31006311ac018cb1f006300f4018c1e10063014c018cb1d006316fc018c41b0063015c018c12f006300c429b405780d21c72029cb3100a711ac029cb1f00a70784029c22100a704ac029c04100a701a4029c3750e39012601b8049816201260888049903a012658f8049807a012611080498ad2012606f804980a60126086804983c201262208049888a012645f8049965e012609b8049916e01265988049873201260248057964a015e12a805780c6015e02b806781b6019e43c80678086019e25a8067898e019e2018067816e019a034cb3100d3045c034c48b00d3182c034c31500d30c6c034cb1d00d301bc034c2bb00d31bcc034c5bd0b35019e00d8067800a019e59280679662019e58f80678242019e3c280678146019e04e8067817e019e00c80678426019e16d831480af088402bc56900af00dc02bc0df00af02c402bc44500af2cbc02bc13700af22dc02bc04900af2c9402bc24b00af043402bc68300ad018e59280639662018e2228063965e018e09780638256018e29b806382a6018e58e80638b7e018e4138063822e018e17f8063860e018e18180638a66018e59f8063890a018e25a80638136018e062876c80af001402bc01b00af2c7c02bc25900af048402bc47300af018402bc8fd00af192c02bc94b00af217c3af4049966201262208049807a01260f0801d890e0076443801d8b42007201ec005007b00f4024c221009300dc024c5690093037c024c259009302c4024c10d00930784024cb1f0093012402bc08500af29fc02bc49700af128402bc8ff00af019c02bc07b00af1a4c02bc06300af080c58a40498442012601e80498876012601b80498162012608680498ad201260f080498092015e0958057963a015e054805790e2139a024c43b0093012402bc10300c9012621d804989ce012626a8049827603da01ec1e1007b00dc01ec0b1007b043401ec049007b2c7401ec057007b2c9c01ec03d00d30014034c01b00d31a34034c1a900f1015e0248057963a015e110805783c2015e0d480579646015e06b80578192015e02b80698c0201a659280698f121e1202bc43b00af106c0bf40499646012621d804981ae01260648049806e01260588049821a01260f0804984420126095804980ae0126593804980d2012659280498c0201260c180498092022e58f808b965e022e48580648103208400d40698f121e1202bc22100af00dc02bc56900af037c02bc24b00af2c9402bc03d00af02c402bc10d00af01a402bc05714f901a60f0806988d6028a02bcb3100af2c8c02bc22100af00dc02bc56900af037c02bc24b00af078402bc12b00af00f402bc0b100af043402bc0a300af2ccc02bc4c500af088402bc03700af15a402bc0df00af)))) (q (q (ReplayFast.packedGroup 6 0x2c9c024c251002100b658f802d805a012600688bc805b0784016c02d00932c7c024c90500932ccc024c9d100932cbc024c6b70093107c42c402f843600ba009cb1f0027004c024c21b0093006c024c02f0091003602a800d801a2ca2024c017164d00d60098b248067391c019c0371c91008e26d8b28802f23dc00b401b80b6192a00bc8ff0069004e00980179652005e0038b1e80270024009c017002700dc009c02300272cc4009c46b002715ac009c1e100270164009c10d0027004c00dc1ff038d004e0378012802f002400bc017003700dc00dc76b0037086c00dc7590037004c00dc10d0091005e00d8b1e8027005c009402f806e00be125829c8047017c011cb290047086c011c05f00472ca4011c02f00470704011c1d50047008c019c56b00670184019c10d006700cc031cb2700c7092c06f4061965201860f08294806706ec019c1c10065017e0038b1e80932ca4024c1e1009100a612c8029918200a6125802988a600a202dc0891565005e104801680b3093402ccb89052900260048b1e805f2c7c004cb3300132cec004c00700132ca4004c02f0013000c004c00900b32c9c02ccb2300b32ca402cc1e1013d006638180198e7e006643d8e9280130164004cb2900130034004c0d50013002400cc2b30033178c00cc01900b72c7c02dc76b00b703cc02dc19b00b709b402dc30100b705cc0d2400980b200265948009966600265918009967600260f08009805e002202cc007163d015e47f864a80a7091402b40199676006600c805280af3afc02bc91d00af102c02bcf7b00af102402bc73500af1d2402bc4f900af248402bc4e30e1d01560038b1e80a72b2c306401b80d6006a028c05f01e90016002807e809b01e400d4049800a01da023c0750035011602f814c8083017c4a8403d80be0d3201dc05f12dd00e602f834e8067001440a403187a6006a016c3510035009e0028570804b252400d402388fe006a00ec9350035006649b801a802f00142e84015800a1a42009c0050d19003600d800d9666003600a800d967600360068013964e004e03980139586004e2ea80138872004e59180138026005e07980178f22005e04680178f8a1f7a009c01b00272c8c009cb3b0027252c009c2ed00271e4c079400d80360036110800d83c2003600a800d96760036599800d8ada003600c800d964a00360068013965e004e1bb8013888a004e0d48013963e004e0098017852a005e4348017821a005e598801786c2005e58e80178b7a005e32580178126005e04380178836005a00cc01b0033092c00cc03b0539003600d800d8032003600a800d835200362b6800d9666003659d800d83c20036110800d963e0036009800d852a00363b5800d821a0036006801d81e20076262801d804e178a00ccb1f0033006c00cc015003315b400ccb3300332cec00cc1e10033088400cc01300332f0400cc2950033043400cc07301d9003658f800d8b0e0036325800d963a0036025800d8b920036006801982ee006607b801983a600662208430802b2ccc00ac005002b00dc00ac0b1002b043400ac1e1002b006400ac571002b008c00ac015003b0fb402940158036005600c8015804600565e18015963e00565978015802a0076097801d8256034a00ac005002b006400ac023002b00dc00ac0b1002b043400ac571002b007400acb2f002b00b400ac483002b088400ac569002b037c00ac1e1002b009400ac0150063012c018c177099100a64488b24802b006c00ac005002b24d400acbc3002b2c7c00ac259002b03b400acb25002b095c00ac24b002b180400acb27002b118400ac8b3002b00e400ac4f5002900960028025803600962b88025965e00960168025926a00964a480259786009658f80258442009601480258d6e00960c08025809600960768025964a00961258025964e00964598025810200960b78024805b006c016cb1f005b17240194029844200a6032802980560112011c0050047006c011c01d0047120c011c037004702c4011c10d00470064011c5710047008c014c03d00530884014c1e100531a34014c029005b01bc016c05b005b0174016c5fd005b2c74016c461005b2184016c961005b2c9c016c887005b2c94016c02d00631114056401d800a007600d801d806e0076058801d821a007600c801d8ae20076011801d807a0076110801d8ad2007606f801d84b200760f0801d803a00c63468031805200c6037803180b600c602e80318bfa00c60238031963a00c6028803188ce00c623080318d5a00c62c0803192c200c60c88031964600c659380318f3a00c63c48031964a00c60168031888a03fa016cb1f005b0434016c221005b2cbc016c081005b0194016c6b7005b00b4018c837006310a4018c5c900f900b600d802d963e00b6040802d8cd600c200ec01b003b006400ec023003b2c7c00ec03d003b00dc00ec0b1003b043400ec221003b15a400ec0df003b078400ec3a5003b253400ecbc3003b252400ec935003b12ac00ec4bf003b041c00ec467003b14dc00ec01d005b2cbc016c02d0083092c020c0cd164900b6002802d965e00b6086802d963e00b612c802d80aa00b6061802d805a010635b80418582010658e8031821a00c6448803189aa00c60898031824e2c92016c10d005b00b4018c1130e390076002801d8036) (ReplayFast.packedGroup 5 0x2c74005c41500172cbc005ce9d0017020c005c2df001700e4005c32f001702cc005c37900171564005c00b0805000610d8001964a00065998001801a0006000800f938e1462000c21b00032c94000c4f700030784000c00d00030004007cb31001f11ac007c00f05bd002e30b800b909e002e063800b8016006602588d280032c7c000c21b00032c94000c631000332ac000cb23000313dc000c04700030c2c000cb3300030034000c03700030784000c0110003221c000cb270003152c000ce1100030f34000c03b0003000c000d0030003379c000cdcf000300b4000cf75000300cc000cfeb0003352c000c005000335f4000c0010033105400cca7d0033146400cc2f100330b7c00cc04500331adc00ccb2f00330de400ccf6300333d9400cc233003323b400cc3d5003325b400cc78d0033187c00cc44900331e6c00cc5b1003304bc00cc04b003305f400cc2f300330aac22740018066000658f8001843600065928001910e000670880019bce00066e780019a96000665580018c6200061e68001807600062068001964e00062a58001879200066ef80018dae000637780018f8600066b8800189ee000602380018616000601e800180a2000604b80019bb6000636880018dca000648d8001804200066b68001800a00066be8001922e00066eb80018d66000636f8001921e000603880019d92000638b80019d22000600f80018db6000636e80018032000600080239666008e0068023806e008e0f080238022008e0018023805a008e7ba80239fd6008e2768023804600c617680318e8e00c601880419d8601063898041910e010680180419b9e010600680419fd601067e38041966601066a58041811e010628c804185e2010616f804180a6010635b804186f20106027804180820126699804992e201260ac804981ca012607c804987ca0bca011cb1f0047086c011cb250047221c011cb27004713b4011cb33004700dc011c1e100470044011cb230047000c011c42b00471e34011c61f00470de4011c09500471e6c011c5b1004704bc011c04b00471464011c82b00471adc011c17d0047113c011c46700470394011c3e50047229407d40058b520012008c88700232c9c008c023002100c6010803180e200c676480318e2e00c67488031800200c65938031a00600c601980319f8e00c659980319a9600c60ea80318e8e00c61198031861200c67618031882a00c63898031814a00c6233803192e200c62388031808200c60278052804f00c4013402d806e00b6016804981be20e2016cb33005b0784016c00d005b00b4024c21b009309f4024cb2500932c7c024c0ef0093)) (q (ReplayFast.packedGroup 4 0x1daa000c1e1000300dc000c00100070a54001c10d00070034001c003000b004c59240039666000e001800583c2001601b80058002001658f8005852a00160868005801a001628c800585e2001653e80058112001659780059572001602b8005807e001658e80058b620016026802a8007000c002c12f0ed5000e0f08003806e000e0008003852a000e086800381be000e0018005964600160128005803a001658f8005801a00160148005918600160138b2680070784001c03700070004001cb1f00070a54001c10d0007037c001c25900070034001cb230007230c001c3690007006c001c01300072c94001c005000729f4001c0030017114c005c07b0029000e58f800380de000e02e80038176000e0738003965e000e02585cc80030784000c03700030034000cb330003086c000cb2500032c7c000c001000704340084001963e000610d8001964a000600680018002000e47f8003957229f2000cb1f0003086c000cb250003221c000cb270003152c000ce1100032c8c000c4f7000318c4000cb330003000c000d003000332ac000cde70003373c000c02d00033dd4000c03300030034000cfeb0003352c000c04700030004005ced100173b3c005c00500170e64005c46b0017010c005cd7d0017204c005c331001713d4005c8e30017) (q (ReplayFast.packedGroup 2 0x658f80018002000e0028b268003002c000cb3300030004001c003000f274c0034003910e000e01a801680030004001400b8ad6000a002c003000b002c002c56b000b0784002c02f000b2c94002400b8006002e2b5800b81560002003c00d15650016006866880072ca4001c007163d00060008003825e) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x18210000000000000110000000010000000010002000000001010220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x18210000000000000110000000010000000010002000000001010220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x18210000000000000110000000010000000010002000000001010220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 52, 60, 97, 112, 148, 184, 188, 244, 249, 255, 256] 0x18210000000000000110000000010000000010002000000001010220001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
