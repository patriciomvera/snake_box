import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3345688d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x134838)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x4f01e)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf7de825a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc0d7a2f2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a64d276)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x129822)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc728e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1422741081d)) (.fork (leaf 0x1b22644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1035ff3fc)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x122814)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e684ce)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438861) (leaf 0x148689510))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114621440)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2744a815) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfe5f525e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x132e5e27c)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12b8a6)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xea1942a845)) (.fork (leaf 0x1b627c4d893) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x124818)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13d673282)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1f61ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdfdb836e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2844f897) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11161b434)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7506a)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc4581300)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d84a)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12a8a4)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11a804)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ee36270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda1ac1682b)) (.fork (leaf 0x17627c4e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x123816)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x130830)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcbd9031e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x134e624c2)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf3de0258)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbcd722e2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x126645274)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x12589a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1428d4)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdedb624c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12e82c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc2d7e23c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x10616d) (leaf 0x12c651278)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea5cd252)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xb1d5c2b6)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x138840)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xea1941a825)) (.fork (leaf 0x1722844c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1318b2)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1408d0)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x104147) (leaf 0xe3dc037e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63cc5d8b3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x115623444)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12222408809)) (.fork (leaf 0x16e2644b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xff5f73ec)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc9d8c240)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x133e604be)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf1ddc256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb9d6c236)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x124e42274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13ee76282)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3b85f) (leaf 0x144858))) (.fork (.fork (leaf 0x109145) (leaf 0xe0dba372)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394568a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2744c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1398c2)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x108e0a264)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd55a3246)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13be70280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19226444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe6dc638a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x118e2a26c)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xcdd94242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf5de4258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11d88a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128649276)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2844e81d) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14266)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x141e7c284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4688b1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x143856))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12681c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10fe18268)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5702e)) (.fork (leaf 0x16625449883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf8dea25a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11e80c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13c8c8)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19623c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xb0d5a2b2)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11be3026e)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xda19416825)) (.fork (leaf 0x1722644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x103e003fe)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1386694d0)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe35bf24e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14620c11803)) (.fork (leaf 0x10e195) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfedf63ea)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x120810)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f4bc)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13e2444788b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10a60d418)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd7da8248)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13de744e6)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x146685286))) (.fork (.fork (leaf 0x103145) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x2bb))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11f80e)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xed5d3254)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb4d62234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11fe38270)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1622b41882d)) (.fork (leaf 0x1762744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd45a1246)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13b66f280)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 1 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x117e2826c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x101dfc260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x121892)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023e478881)) (.fork (leaf 0x1a224447889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf4de2258)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbdd742e6)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13b846)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c440871)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10d613266)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14167b284)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x110e1a432)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x72064)) (.fork (leaf 0x16a2644a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfadee25c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc357f2fc)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12d653278)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb2d5e2ba)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11de34270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22e44c889) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x105e04262)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd259d338)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0x128820)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da394668c5)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xffdf83ee)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcad8e240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x1346614c0)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x11018f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12c828)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbbd702de)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x125643484)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1338b6)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd9dac248)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13f6774ec)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c5b8a7)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xeedd63aa)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x121e3c272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b414)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd5da4346)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x141852)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11e23445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc8250)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1378be)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x102dfe3fa)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xced96242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x87)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12d8aa)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbfd782ee)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12964b276)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x14267d284)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdd5b3364)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x5602c)) (.fork (leaf 0x12e25449883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf85e925a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc157b2f4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13c848)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1298a2)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ee3cc738e3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11b62f26e)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7a0d416825)) (.fork (leaf 0x1422644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e00260)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x122894)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13866927e)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x20220430841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2ec5a8b3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x12620c09803)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfedf625e)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc8589310)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13365f27c)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf05d9256)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12363f272)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10a60d264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x124898)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13de74282)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x145e84506))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b924c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2844f88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x111e1c268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x79072)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf025c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc4d82302)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13d8ca)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xecdd2254)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb4561234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11f637270)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x106e06262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x123896)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba36c668cb)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x121812)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13f8ce)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf45e1258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbd5732e4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x126e46274)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744a88d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12422)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x140e7a284)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdf5b724c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110e1a268)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x6a054)) (.fork (leaf 0x13a2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e8ac)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc357f23c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10c16d) (leaf 0x12ce52278)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeadce252)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb255d2b8)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1388c0)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd1d9c336)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139e6c280)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c124e)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba354668c5)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xffdf825e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xca58d240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13466127c)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10d18f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf25dd256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba56d236)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x125643274)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xd95ab248)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12781e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x63e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x113e2026a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744c895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf23e2)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc6d8623e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee5d53a8)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b62744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10960b264)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd5da4246)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13be704de)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1922a444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13783e)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x102dfe260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xce595242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12d82a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbf57723a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x128e4a276)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14426)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x141e7c4f6)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12689c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3545a895)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5b036)) (.fork (leaf 0x1a625449883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf95eb25a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12be50278)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe9dcc252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb155b2b4)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11c63126e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x131832)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xd159b244)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140850)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x101147) (leaf 0xe3dc024e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x17e2ec5b8b3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xff5f725e)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x120890)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x133e6027c)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf15db256)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb956b236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x13a8c4)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9248)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13e675282)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0x105145) (leaf 0xe0dba24c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13583a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa25449815) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfc5f13e0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11f88e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xeddd4254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb5563234)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x139842)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x720dc1a833)) (.fork (leaf 0x1b62744d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd4da2246)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe6dc6250)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11862926c)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1025fd260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcd593242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5)) (.fork (leaf 0x14224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf55e3258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11d80a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13b8c6)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e440879)) (.fork (leaf 0x1422744681d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613424)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14167b4f4)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e638c59873)) (.fork (leaf 0x1f61ec3986b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdfdb824c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4d897) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11161b268)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x73066)) (.fork (leaf 0x1aa2644a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef25c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc3d802fe)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12de54278)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12a824)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb355f2bc)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11e635270)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd2d9e33a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1288a0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcb58f240)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x134e6227c)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12c8a8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbc5712e0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x125e44274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10c611266)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12581a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x142854)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f861) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x17a2ec568ab)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44e895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12f8ae)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xc758730c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13e84c)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19a2b44680d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12b826)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x20230440841)) (.fork (leaf 0x17627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10aa13) (leaf 0x109e0c264)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd65a5348)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1418d2)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe7dc838e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728e3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11a62d26e)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcf597242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4e01c)) (.fork (leaf 0x1a228448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf75e725a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xc05792f0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x129e4c276)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615428)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xdcdb2362)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14267d4f8)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164e1fb83be8b0b1dfc3c2889e87f30fe442a88868b031c8c2c0458385020a0c20d457b8af61c0c2c0c7270845142e285887e8aff221c44983bf00aa06b22bec6cd0da2107a2bdc88b0dfe0fa4381457980de02a22bbc27f04fa106a2bac6cb0eb515ce6858d1a88f311e45b1457188f22d822a9c47916bd154623c8b5c8a9f11e45ad4439887229e22a6c43914ed14f621c8a748a7710e45394527887229c2079c0f314d5145e0798a688a0303cc53344ff81e6299227ec0f314c510f621e8a4c899b10f452544cb887a2922264c43d148d131e21e8a44898b002c51e44c388ee27aa260c47713d112fe23b89e6897b11dc4f244a188862722237c46f1371121e23789b688e311c44d5447b88e226a221fc99b08f610fc4c6448588f62622234c87d08d1119e43e846688c321e4230422590f60892107c877041d083643b820c81bf21dc06f44838a7614f444f4481911a19ec3ec87b888ff2dd43458b7688f32d5c0008b5888e717fc30086030c0a108c36086c5113d112e0a78884888b01bc03444419382270c03ec4a100fa222a21eca410852290a079ca5f14c203c644280f101e6221c2b8888e8877293c4638a50887329b42168a6e886f28bc5168a051182281a005c00b143628aa005c47f087611dc4f6847513be11cc4e7846f137e112c21c843d0882111421b800b1a32345c4a7400b8016257221bc43712d511162228974888311044c1443d887a264a21cc4391345112e22589b0887711dc23a844308de11c45008a0313e227ac4ed89dd13a6272c4dc89ab08f210fc21d898b131a261c4bd825112f111e64cd8479132d11fe23b84750886285c50c8a05140e11f44fe89eb13ba27244e088b9138511f65038a0513de22fc4f8447b88f625dc212897888f710ec4bd44798a2e220223bc9e10856278a23ac44308e62732221c47508ee110c21f843b133a267c4cb898b131a261c4bd824f12f111de23889ac88eb11bc4dd447388e611c422589ae88e711bc4de4471934a000c4d3446f9366109c4da444b8872110c4d04439887a10e44c8443d888210f44c04441888a11044b94445888a112c68b8d151299112e005895a888b10dc4b44443887210fc4c74439887a10e44bf443d888210f44b844418882110c68a8d131295110e0058958888310dc4b3443f887210ec4be4439887a10e44b7443d887a10fc6898d11129110fe0058956887b10dc4b2443b887225b421d843d1a1e34344a2443d8016254a21dc43712c110e621c843b1a22343c4a3443b8016255221cc963086f21ec4af400b90ee2542004c00911f6002a21ac00911f2002a219c00911ee002a218c00911ea002a217c00911da002a003c00911be002a002c005115e001a216c005115a001a215c0051156001a001c0051152001a000c001114e000a214c001114a000a213c0011146000a212c0011142000a211c87d10f2226a210c87b10ee226220fc87910fa225a20dc87710f6225220cc00b10ea0022208c85b0015102e42b800a88031e4400543fb8d36001a1f8c699000d0fae34b800687d31a5400343e38d26001a1f0c691000d0f6e3478006879b1a3400343cb8cda000a1dec66900050eee3328002876f198400543b38cbe002a1d6c65d00150e8e2c280068743160c003439f8b02001a1cac57f000d0dae2be800686af15ec00343558af2001a1a6c577000d0d2e2ba8006868315cc003433f8aa6000a19dc55100050c7e2a78002863b133400343198996001a188c4c9000d0c3e2638006861b130c00342f78982001a173c4bf000d0b9625e800685c7121c00142e1890a000a169c48300050b162408006858311fc00342bb88fa001a15ac47b000d0ace23c8006856311dc00342af88ea001a147c473000d0a2e2388006851311bc003427b888a000a130c4430005095e220800284a310fc001424f887a000a11ec0070876001211dc0070872001211cc007086e001211bc007086a001211ac00708660012119c00708620012118c003085e0002117c00308520002116c003084e0002115c003084a00020ffc0090846002a0fec0090842002a0fdc009083e002a0fcc41b001107de20c800883eb100400441f3874200220f8c39f001107be172800883db0b8c00441eb85c200220dbc23d0009066e11d8004832f08e4002415b846e001208fc2350009041e1198004820b08c40024103845e0012080c22d000903fe115800481fb07fc00040fb83fa000207cc1fb000103de0fc800081eb07dc00040cb83ea0002064c1f30001031e0f88000818b07b400440c383d6002205cc107000902ce08280048163040c00240978202001204ac0ff0009024e07e8004812303e4002408f81ee0012046c0f50009022e06180008113025c0024087812a0012042c0930009019e048800480cb023c0024063811a0012030c08b0009017e044800480bb0214002405b80ce000202bc06500010156031800080a7017c000405180ba0002027c0570009013602880048097013c0024049809a0012017c049000900b60178000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c0a394cc190e52306a305cb010c162c0a404c7871101201e12482430ead1b5659e847716751a4e5878b1116022c0c57a88dd15d917c62f888868cb7139c31645938c8218ba287c2490ea90e661cc888889df03bc1a2415782ae2212262c657110113063928721113d12862c9889286f30e5c087837888fb114435844778cb6220223ac4b90a39111e34988928887036c207443d85620b04357443b854a1ca4445425f84be222206ec425088d036e06d80dd110510e636c86d5083d03ce5e382751791027e3ac89370ea9002e21d8807087203cc2378a5d087a1304250800b088611d423b8a3d147e11f426289f113de28bc51689c11386027c277887e898b27244ee84c513e228bc4e9850f110113164f589d913d227fc5098a1b144d128625089f9098a10dc50744c1898a10dc2608a131452002c51f4807822e2a1a21dca9b1532201c544843b1515201e2378a590a2e1534266c117150911be2668807097e28a423784c11429201e51d84bf1436289225fc46f1422283c23e8471887e27d2237c43f094227ea21fc4bf100e20242378471100a10fa404c441138d201e2a289d6900b22244428997008e2652003cb49000e2d2a401cb83000a2e12400cb9104922e4a3c4cc4f0f1231323ffc7ff111a32c43fd8cae8fff32bc1c18cb08fe7336c1ef8cd88f9f33ec21a8cfc8987340c0048d04898312844ff84c30a8a11d44ed44a189821f3c22084a08f9f15144ec44419382110443f807b1385045e53d811714f6163453e4117910629f408b889088ff22245bb8b7508fe088c44741ad835a221a3dfc0e702ba055a2a5cb0103a62c0a2a2c9d10976274a0a9ca2d145e152c2a28422829f1a843b5844f0d61023e442814f011e054a3dac76b08b21a7c35843cd8d661ae422b83cd08450d76649835d19291ec644687b9125e1eea37ec6fd11151eae044806703190f161e288928b3b167444143df87be224a3d3c52d084505e60bb81790835192e32581db11051426284887e8f4b22ec0c847a39106043c44180d302ba04f23d0c1bb01a6064a3cfc88d07020bc4195479d869e0d44210479586120c1c20d42639112098c3c788808f271afc364842284932244124888885cb220429082e50a391bfe37f888a8f231ed4446478d837a10823c2c07901511dfe2a38549113d16d63ed87d70faa1f6421185410a86227a2d8cc930fba32522d7c88b0846123c2c087048b5b1d7448b875e876f0edc200889e881f063445a819087070e0c448432f81aa0cba1b7c24906e50c2e448837511ca0dba0e2cb01038a2c0a01bc4930a0500d62d885ad113d00ce2d785b5113d00a6014802b004e109401980370096013401a830b1102224c4418891110a21fc2ea840f081a1dac26986470efe1e3c34d477f8eb21d6c34f82e31112107c33085890cb618c23bdc5cb0b92183634f841e87770eec34f87568c131834304889e8ee7191c31747718e6a1cbc211476f8ac61efa345c8cb02a90c2e442802b004e0c2c026869b112119ce19f841e84bb0974444464d956e2b3231dcb0103822c0a19ac71d12161c5a185c029006600d4015804d009600dc00180270c9a0cd444188930c7621fc32386730682221c4428889112219b41cb86ed06160bec44788510d151cf644882fb07221bb2383c70711151c6e170831f083d1c4617785dc8cd719ac448468b8d161f32335c2fb077b0e4c376433590fe220c3b588810cd6220c449863b0f1e221c44284b911120cd430d888710a21c54345866d11210cd6447839b02aa097c19a86ec87770eec1de86b086bf0d7c44e468d8d1a220a387c88711060d0434685f88de715742aa436d91220db447783708d1f22441c8868e8ddb0db4448465d998610c4662464d911222140258029004e1974465864c8dd70bbc1e446e9992632543f187e5084519e621186790e0d1b9e3c385c48c7718ec44844bb89762202370cbeb180110be62c842f18b51a6667286988dbb0bec1df46d791d20f1a2fdc5fb110d1b3e17783c08d3722241cb825c86970d2c6774699869633b2331c66311151a5e3eb87d5113d1a5626985048d270f2446c83be8d231f3c44743eb87d60fec357468390fe191c268850489eb0f341ed86ae8413082434144f189e213d4291468f85d20db2341c68311190d5e441859d06ae166a339c6731105186e187861a8d1b0e7c1b585988c37186c21143418682220a342c8890722097a335c66b10fd133e26784888ce70e841ca85988ce3158c211466d91120e5c12f466b8ed618fa334c3dd02f60f1230dc61b07e21aba333c3dd0789199644983f70bb9198e14b88e10531186e187861a8cc322141cb85c08cbf324c1a98c94869733a42198cea86830d041a585988c9b221432681548cbb22142e0864d872e224231fc87f0c8e1344281408389ae140a00cc019010505660ac88848c771fe4400888d05de0dba112c2250c4f1a2c44743198632108a197c32f11c20cc22eec89302f6177230dc3e90845070e58081c31605175643f86470ba915ee2bd888a8bbb0f641e34569877a107a06ec0dd0ad222321e1c3c31125175643f876b09ba140a2e9c88501de0e4c22543e18e260f8438c45d181de0cf22e6c56f083d171e34487128b8b1c6c49887188b83054c44243cb8796107c3d38799112622341eb83c08a0f141c43f459585f6) (ReplayFast.packedGroup 6 0x200e63a8c868a7b31a4622853c9003307c61847ff97ea303a3f9cbf518111f4e5e68be28f9f2e8c5db46d597462ef22a7c54f0da91e965838b1a8f432c1c590479b88da2bc23c7cadb15e11dfe56d8af6888b11145664117822e2aa232eca8f1551164e08b8aa28a4f2a3c55144fd8992209461044c9890a208c6054485890a20145fb448588fe200c5f2447f88fe20045e7447f800e1ffc5dc400788fe1214264800716d911fe23f8ba4890b13f424287d3166513f626387cf1639131e25287a51611129623687a115e511b6236879b15b911b6222878f159d111620a85271571105608b84fd1549104e21380130aee111208bc4c7022e2a421ffc10f023a164c44142df90de11b20f4c86d0949038e0f480e284330b7c10c421787fe085a114c4150451084e2098212887f10fc416445b887e288422d877f1469131e21f84c70cba288a2b8c5710fe520a62b88828904f209c414487d9922328243dcc8f194121d66488c9e90e7323c64f487198de3202434cc6f18fd219e61e855090c7305c616485f982a30b242ecc171855216e60a8c2a90b32fac601485797da3002425cbc317b121265e28bd8908f2f145ed48458a762eba23ccb2708f1210e5948478907f2bfc589483395fa2c4a418caff1629002e0058ac4905f002c561482d9442131a21fc82d087e27da416c9f31419130e67984c28a9b33c4261451799e633da266ccf119ed11be2378aac88f711bc555400b88de002c557447188f62a4a237c82d099a153428b847108de296a416c47b152d20ae23d8a94898733d4261434b99ce0d2a3f9ccd70fe520a666a87f2901b33444064571995a15c2413ccab0ae1154e65485528f13329c2a94551989615422a2cc490a8910be623842f0f12314a217c42f18bd2096603882397e620165f08803979620065da87ff88fe2e8229dcb730a7514065b8850089ff2dbc27f46d596d6132223fc0070daa1ffc5b4847f16f11ffe4018b868dab20045ca4479967211e225ecb370979121e59a84868a9f2cc424240078fa6153c0038b2f0daa2cfa003c00716991f4e58c87cf960a1e9657787a195b21e6e565878f956a149e55084fd822e2a32263ca3308b5045e3bf81170a4e13f45298a31098d045e08b8a7e8eff287c32ec9f3141111064c384408ae7261422044c38ae6130c3e78d008987130c68445738ae619743e78cfe8cbb130c68345718ae233043ff8cb68ae3197466545538aa632fc3ff8cb48aa7197466445518aa21e2462b4551885e318a2a2c5450f1231522a2c42f18c114f629e878918a114f62178c5c8a7714ec29e847f170114f64018b8e8a7720045ce45018a0214ec23f8b7e8a77200c5c6450190022e6a27fc4ff0a0211fc5be450190062e2a27fc8011731132626484ff08fe2dea27fc803171113264008b9688f311e426486d5168d13260038b54897b15c425e86d5168912f60038b52890f154c24386d51685121e0038b50890b154424286d5168112160038b4e88f711ec29e847114ae140223dc1171505116e22d853b09fe132452a445b822e2a02220c4bd0a8a1104243847b090a2012180c45b007a21fa17ac301111e0bd43cd888c8ebf32e41cc8cba891f1e3c44040cd8852046407480cc8913109c2478488892f109c24b848880d3109c03680688de706ec06987a50f411bae44983d70dd50d4621486f2865f22341a8832e8b6b1f543eb877f0b6900de43f84d5006d133e21384ce89e313c444045958b2a224a282c87f0a0a2414285413b8eae24543af4139910604e4461813a813310ac04c43c7878e224a1dfc3bf11250f261e48892867b0cf444745f98bf2221a2fac5f5110d17de2fb88868be717cc44345a38b46220a149c293111519be000866e8f6f1edc44647d18fa6223a3e6c7cd111d10ce219885c8d3b001434e44358fa2223a20bc435082d02b6056887e8a07140c43f48218a0a21fa382c70511151c06380888a810312ec43d80808403000410047038e06222a195c32b1119207e21480cc85230a444454295852a222a14bc29711150a6e14d888a85330a644454587885a161a40ec42700d1029e053887e815302a443f40ab815621fa057c0af10fd00c6212803082ab0554442433386662232196c32d11190cc6198888c868f0d1c4474345868a223a1a1c343111d04262168108874b10c41d2415182a2221209fc13f1105206e09c888280b3000c02c47bd8276220a09ec13d11050dd61ba889086e70dcc448437186e222422aac4290aa906c60d88886836706cc44341af835e221a0dac1b5110d096e12d888886ef0ddc44847b98f7222323ddc7bb1119167e2cf88828b33166444145a18b42220a2cdc59b11051ece3de888c8a4b10d4438425984b22222004c00910e5148e3d9888c87830f0444945218a46220228fc4270911147628e88808997149444044bf8a3e220222fc52111011076004841c807b00f422f888288e3132c25f8a37147210dc4408a1b1442282c23889ef09d227c225fca1b097d206660c8771183504de09b8882902f0904123841a902b221408c80e908951a0e43f84590d05204e3aa89330eb5143e448837506e621ac473850e90230bcc20d480f91220dd44738372900b20144cc44bf897e28923f9c7f319bd20363f98cdc888311044e245458a8a2752405c18f1192064a303cb010c0e))) (q (q (ReplayFast.packedGroup 6 0x25c23afc45d12a10b6616c88668a7b1d7c16c853c885f0b64217482b8ae620aa2a7c6050a9d001e2b986050882001c5de44ff8c0a13fa263c5730882131c59045018c0a1402422c605108911ee2b9847a93b315cc2384117888215cc08b446f8ae611ba242c4410c0a15cc2428c088f3715cc220879a894b15cc22084a4899311043028573099111fe22085730c0a11fc5f14593888215cc2c949d7888215cc2638b1a888b15cc2208444882b15cc2208414886f15cc220843688db15cc220846d15ed209e22e88268ae311742b8482988ba20a22a9c45d0aa51e2622e878890e31d7c43848698ebe21a22a2c2d90a89154616c8c3f0aa124ae3af8c6a8d031d7c63642098d02082444540ed81da207a09bc137009604f230cc0ef0369185e31d8b0e815f186430b8422815b02bc45880ac8e071c04495870293ab0e4c075844a93a7047c21049d19106168c48c859c91a705444698158939f22441cb811b0dd9273658081d11605272e111871c8a6728bc2998a2c9393326c64e85b1190a32224e3c64f0b35271664987eb1929270e2208573153e11124e0c07900f61bfa224c6a10eca1d5a055c87f015622d405740dd88ca112406e49bf80e606f40c949bd81de055a4cdc3e7133526ee5d98bd713732eec4dbcb9f174d26ce5e98b9f0f9d264e22e8c8d133a21f4414878912df0d2c4068699136924862f989210be110fe32b85cb087d0d6e3ee835b111d20be323807910fd002e2b9882f12de2a743be89b3001525be23d800a8efb2634544475f9122319417a8c668ae7293c06d8a5088bb1d7c44844418882264c43f845d0ae51816302896f11150b666218c4105b21df443f49b599f2130a4d9c47108dd26c61c8833c8073220c01c83810fdb036409b4041808200a401847eb8fda1fac21149af85aa0b5c44e49ad859e0b1a272c4e109ca107a4d5c3f107b61c524bbc76512ed251e4a38886935321541e4493d87e20f6c38e49038eda0b3c3ae425184a2093c28e48af8a420a2c28e43fb911a108c457867b07f61ae2267c87f0a5a11542678903104124162978531113d133e49e887e868b2414383414d910214ac2568520807f00a401f8030829705340a58344896712cc26747fb8ff60e0e1c1888c934f081429b43e38d660f8c3584537843e080229ac5370a6a227a059c0b3084125b64b686b8934b12e42fe407f84d61082035c07f00d5268e1bd889c934312e4389499f991a21f44a8899d9936327432f8c831911266e03c897e93332ac40b98ab2932f2c043078b02932b2a7c293445b981a308a21fc4b30be110de21f843708b5264e2b9803d088126465d38bba931f2ac42d58ab28153324c3f68c94809302b402480a8931b2ac40b28ab2827f220c210882d007604fa4c5c581066a171434384af0845262644185610b5616824c3c727095e1c624c2cc771911184630884228423222c34088770421260e03981c71015260656b8ade92ff03640c5497d96021844581497b81b20cc21a6c5f7069a17c24bcc707061e1bfa4bbc681056925d6110871292e7091411f841a92e3223c642865f10e6322c64d895092df2d941048b6685b3310416c8c428c0b2d943408b668aaf155c2aa45ff8bfe18124b6c9010d6d25ae2b287db0a4525a644386011035259e2b3888292cb28bc5168963816e02f421049618b1a220a302c605113d257e5fe895d9822309a035c06b1039256e1c8837692b30114086422184420802159c59b056616824abcc7b12ab322c64d4953887610824a8c8270f120d2c40684cd0d3215324a7c6030845253656f8af4929716cc2cc4319910212e438c83e1063214824a4c49d0e11251e30184b10bed142643f84550d6623ec16089030a11251633d86bd0d69250e248851e872b1e441ca87b2928319fc15ac6b1056a1ae233cc88b0af6160424e8678927b11542968508927322441c0830a925f220429584af0a4124a61ee83c086f30e041bc4925911619fc41e86fe923b11643fc86b0922b12d428f490f90fe1dd422c887f093e193c28148fd9116108c2c0849d0e0923ee16082b5104123e644688a3115d229e453888691ef026c04e841a919719044708638836706c446581b2903715b42fc43bd90fe00ec05e80aa827f220c40d88c5027d030608783bc817f030405f889c91eb224c1ef817b078923be316891f0c6523b60c0817f049523a622780dc91cf044c20d48e5911a227c34b87f10f71238e335888491c3162c2c4841e91bf114406e478580721e12466c0cf119303ac40f48c7819e042c40f43119116125441e88bc85cf0b9c18885209183223441e867f0f6d22fe2c48350917b222c33f88229173139c43f8767093614ac3238506915f22343d987bb0cf6159421148ad8f2e1e6420f48ab8cea19ba454c10f110619042c68636914f12b430188a58bf624742fb48a38fb21f6c21148a1821e220c2c6877280fb01f443f481188ee18ca345c8850d161702178c2f110211e1643f81d70f0907960f281e71139043601c809d021a00c244dc89307ba06041e246698cd2224a44cc657110d225e0c281830835225644983d902fe0f02437c2050401078e0f1863286070c14181841a90db04fc416c15d02c210823bbc4df0a3d0b6616c87771115092e125824d0835209603c888a9047222c3b286fe900b21fc05b80750159) (ReplayFast.packedGroup 6 0x216c6088a39184e21cc525878d0ebd29e65e089ba94ef1344321863893032c3c3498607130129d61f3818a86b30d641ad842085eb0bd44484a6d90a212dc52946f58dea24fc53645b3956216cc5594a738c762c2a538cc7118ed27d61ad89f494330acc50c85a094df0f5420b46f58df21bd42914a6d8df21bd43c84a698f0e29a21a9cc93192a1f941a94a6b978e2f24079807e8f6f22443db88d10e7929a6272841f0d421d72480c5a312021682533c63d0c92227a4fec9fd11152996002842293eb0d644fa4a63832206340ed807b0a05298625a851c8af7222c2bd849b0e3927f64fe857a868b222c3918344936326c444741bf837e06e444e46e9978e1e4c5e44547911e0e6c2e845418a82151c3744a5f965a076c595446f88de2a7c553435399260d4c64a453f8a4624fc3c842ff8a7214fc21140c5831603140c640ed82ee0bfc0764a5d80f2075c0c588d791ae062252dc4b9141d0b4625c88ae85970b1c16882cb11390a660db815b05311b763b2876d13e6047c149457990fe106c47b85788b8716dc2e1888711260fdc13c840d0db9174644783f70ba1256e449857712511ede17d895a8e2322343db892d0f75138e388889289bf137c271841e94b3058c0af889c94af124c28f4a538e2624d438a409988421e1403b806380c6019c02e809894872ff464d8c111916309c5258a0292572a2c32e888315762af44c68a9d0a4d0d7e21c835e909f213c00448dd8e52308a1a2c67d06891c762c084230d0e1c723e6c56d0f9922ee33a891c8327064445d8192907f2c040e68b02906320fc4188b0116062be457688dd15d50c36410830d0a0521c6435863088171e4420587b890d32f1c3638bc890ab0b0415784ca8d03223434b889f106e1eda16cc2d90d0115462a8868089ff15444344487890e13fa23dc47b157d11be2378ac08d031a04438453b8d0231f2280c5010c0a14ec5d846518a022eb22a2c501175510be217892a87fb30ec2a241df90aa0ff444341db83b6220c0ef865110fd275611a8a428607005418148cd8eea294a3bbc11913a90bb617689a68a5f134432a852f08bd03060608890892b16fc24a87768217042c46644ef911e0fdc2774413801a104a526c2411499138637184e086a70d8c1a948c985fe2322381c7031115234e46988848b7716ec24684a90a3d10fe21f888690f316fc253848d0eed21de43583df0789128e03d887909450836104820c8417082443b820a8cbb20ac32e4a3d8ece134c3ad49218b7628f21c5c921110d038e071838a94ab224c3ca83c094a7127c3844a5188aa1ada384c67f107a1c22527c2fb111d293617e8536949730e42a24a4394862232524c6d1096a1712523c04500610c0e1818536948b0f8c2114a43914615943db4a418abe155251fc88f0fb21a1c3e64a3d892a184a2bac7670ae928ee33f891c94730b644344a378b62223a51ac26f04e62272155c2ab0e52222a023c0471109017602e805f031d083e104820e9467308c518c92b186a10ba515c647143d28a63f38c94944f1d944034a25956200cc55941b3956205d455940858366221a033c0670112063a031c063010a063a511c5cb0b92107a50cc3a108450aae60c82ab18352726011802112ca21fc2998880936b22346388c77191a21f4413834b136a1a6440689c90f1123ae50c88eb10d61b9440987871101288632b88808a4b20e4292464b8c96287e31889270c5d28662738880942f197c374888e84e72f1c1398bc8942b0abc211426f97922f1c137888884e709cc4444801900214f23aac6e50ea91aa63548bc88c1b1a8430649118c5a244431a44d789ae12442dd8612815b02b443f4065831601940c84a13910e2bac3038a1195ea2c2a4e3c88308b2271a4abc3e700f206523dfc7890f1b1a044ab41c58f7e22120a0c03b02c205020e1c1c5038622723c2c1bb0f19027643f82cf10fe02743c24a0f910e22bc1a68318941b1b7c371841e8c271b8c25b851e8c172c04581860b0c26227a4d1c37f13451a4e588869315d62bd2505c8a3086927b64cb897d0845189e43f876b08b220821afc7670ead0d766498c9506ba0d7a057cb01015e2c0a111c2230c4d0d4e1a98361111e10843f189ec9413309c64d8c3919161514501c68118f51fd61cb844a8c8b19143fa8524904b1d9441289f2940301e414b49ff80f606324fec49b08450d661ac87dd111d13ae27684eb083d27ee44582070535232608c88c893e71db43b28296916f13b44f9429b91160a6c45b829493f3041c13684208ee723843b949f3845e08ac4f949f78cae17c248cc919111901f6321849f0a0501ee03d807c93eb1fac001842093e71904470862e92331edc48c87b293db000c21149eb8d1219ba4f4c0cf13cf075c0c548ab8d3e22aa4f2c58d06e5278e138889c93c3077c0c549df8eda1d9414949dd8d3e19ba4edc87f08b21752274c4e91101267e35c82b507e2108a270c4e112291e9e29587a69213220422f8909099502560c58095031d1b3e44983d70d9d011e02388889137224c4cf830911361e524cfc89307ba0f1c1e4817f0aed226e2bb889a8447088c4444971943610da4a8c3dd05251c0644280e702ba05521a2c88b068a1c0222ec95108ba267a4a8c88d08ba323443e89c912a111c62b98a9f110a220c545898d08e22a9c55d486788ba)) (q (ReplayFast.packedGroup 6 0x27fe3c281b4918b06b402f81b491872c2c3d047d1918a29ca379cc230cfb301460645038132076c46189ff0a05131e2c088a30cfa108a243c4c7090d01f603e887e8d230f5c2bb88da829b220425c888f10a2053429088af11461a443e8856d0d0e1e9a04cc6f307ba02625bac261083d25fe1ec897e96e7304451c8c2714962dc6641888f111a31c42d8895496df16044664b638c9a1dfa5a0c87d16c52c1e11c8b068f4b1e6c31d87a48d3b2fe46088c0d184e308c5258b408cfb1a1c33e869c95ab2b545ea8a0312bf2bf44af8a4a88b7116c1fe48b18f921f141c547bd827a22c43de447188e22b42495c92b15a12bfe5e98afe96b7134432b8b5a918b2da458544a9910a2a7c4c6847e866728bc51684a912c90cb64468333118a0cb225ec4bd15d12db6453896908452dae2168a6a96d3181c5764b199632153a5b3c00505fd2c860a98b12838709bc2a781c30f49264e645899310fa31dc63985b11641196e32b865a96cb14ec6454b19967e1e922dcc5b916312d8e64d875e85630ac42814b61910a2a7c4c684a496a72a2c4418885153e26345a94b5f97762d5a0e6caf10c762c2a084c1cd021111766138bf9149630342a88a3308b92d765918a9286b3324c1ac8c9496b716dc321863296b3333c29e4abb95762b425abcbd115fd12a621682fe891312a42444b558906228a5a9c5270c992d460bf818108352d3e2a284870a79124e2e58492969b2fbc29e4b4b8ada1f6c2b286010b0d2d264318c27168f28e4525895496672f5442d8afd14722ff44398c1116652d160c688c3031d2d0e3268ae09683154451884fc967f19343c74b3d978e2f2443486c3113d2cee5d48bba9673303459bcbd115fe2fe2135cbc704d62f22259c4b315fd2cd651e800513d92bc65708af0966728243af4b279406333c5934b31890e2b8458f8af195d6284c57a8af0965f2c7c2434b2d8c9a2b8457a4b2b8f0a0652594ca0510fe220450d85330f352c9e6458b2199362c763c4896e92ab21cc50189550ebd2c6e22a86b2867f324c19f8c94963315bc5204b15883e125625a849496272e7c23f4af795ee2232584c3ef07a30f441e347d38f9e1f4a583c2330b0212bc3734b058e4e1c0a567c89304f22aaa564c0d1103d2b06229852d0a090cd63438334951b1e9c28249b38b9626ca52bc3f90e390ac61588506936712dc52b4925893e2492259cbb317522eec4d94493892612ca538c88d0cfa2b0252fc34513f903b606780ec947b2c040e88b0293df15b42114929912609e449448678856108a1a8c56f06a11f863ef87e1113d203626d844f0a051e3625c885114a51a6640686988c2f1d9c365860589a61e1c3ae45738d961e1c51e453d95922b3c3c644fd959e2a3222ecacf0a7611744338a70885f2b2430b89ef085d110656489ef0c2e297c29e8605088215cc27e8c3088f32b245678478936b2b3c4da4ae9959e11724c9cacf1325270e30b89ef13852b5656788668ebf2b3c3af47d395921f4a003c61713de297c00344c793de185c263485995922162370cac90dc1045e4f78116890b2b244f7861714be12123cdc9ef0c2e1e6a252c9ef0c2e1292264cac90c2e27bc52f84c88b2727bc2c949d793de185c4eb444593de185c222443793de10da326c6170c9911b630b89ef08d9002e30b800b15aa2ba21a5cacf06951a66567869895ff2b245f34ad38c2e2b4a568c61715a12bf65648be8924b1dd449248db91260f2446d83c0929f18044a74af781b20f64195447f8c2e2b244f78bb308fd25be567882912dd2bce31d8aea867f0d6421587ea863f0c7c19f879095e32c3456b878e95df072444e47a18f42121a53ac0d114e92b9e1ef83210cfe1eca56ec1b70172108256dc321064a0a4a56cc67f12612b3e567888f19c2214c6714acf99c2077c6714ac997ba1b945ef4ac795f61a4a1d6c3ad11522212285c50711fe142a0e8c1d1039a108230bcac702fa2b222e7c88715da2be430b417d8b9e05f44434acd9126103413c86ce95972f1c35f8bc8958b308c25e4ac39406322a560c88d0fb21eca473c11511cd2afe3d2854e84af1d7412b85029573136c3b586a10eb123a612488e8956f2b5c31d8adf14211c5e38b893b0e292ad63fd83708cdf107c506866e955f034406649f191120e5c1218258882b27bc4408a1b0a6610524b8c97113df27bc27489f094e72b8457a8a7282771d9421c813a955b15145df46fd91161dd424f86fc95570f5c17786cf11b60f224eec6df13b92aa637286ce8f7f292c3df497b911a0e044bd4aa58b7a16fc20f4aa3902e0dc2550c44f0d421dac35b493191161d9438346918d2224c421a4a9b8232046c2c14a99822a044c2c14a978ac61ec254ac48716162c7a521c0b1084112f65188c76885f297c21785730c0a110427e8c36890f297c243447994be20c457d8479161e2114591884b097a1b842a2885b177e28e45ea887317d2290c3af454f94be153a549ca5f0979210e52f88429523297c23c447f94be11fa547c4d30ed61d82546cc83111e14ec645845d10fa31dc3af8c730b62326a1e9c3cf07a62962543c3d3082d2a1644882fb06e51dee350877a950722441748a8187020dca1a4c0ef069129fe3fd838107c611644414a7d90fe1dd422c850294f7090c42bc39706d91e365d38bc114f2211c5f4885717fa) (ReplayFast.packedGroup 6 0xc8e5ec84b9072e0ddc3fd820907b20c8c5bb8bcb018e032c12f89a9130e1c641a68bb897b32e2c1fc8447042e032c0c08bca97171c4c38c834d044613042c0825f0d8e2e2a5dcc7930b022e2e22b86ae92631c941c4cb3d08f1085e1468209078e111c1ef83d5019624c410584c1042e10c41c48386970305ec27181a1171527e63c384e71025257e273886b102508460a28ccf04120e5c4438aed0c7605ec5ee886b10c221941468ca30dda0ddc08787fb180a2f645ef801b003a03cc5c0895f0ff605ec146820909c60f641fa83c1019623f41088bb9042a27e41148bda92bf31c454489d908de002c4198729162e2fbc6178b9f11fa145c5d98ad710962b8c3708af910b62c3c51c8b5d12bd2f7e60287fb110e05ec1468aed199e1e1430c8bd097bb1e1c273881292bf2dc42a2895e97b708943364b819702221a5ecc39701fe041c12f4b85907a2e125e9c22304bd2f46641888f0c762a244ec846f001620cc3948b1717de05ec6178209173e145c47e8ad715c62be45878b5d0a8a2e2c4468c710b6214f45978ab712e226525c5c3d90646103a47ec76509ce19045c587050b7a156c39287230e4218dc2d082b311fa19542d4889e970303bc5c0428d851a0a1c1e041ad910e0fdc07781ac9423158c291434987ee0d2230cc88707ee18624ffc641154a18ba224c17d02f622644774145808e139c0a288870f0e11d2192c7650c1a1d72189c13b0cb5098e07f810704c5051e56f8a11165d04ee2e484e708921dec09d41458086011c273839702f627fc0bd863b143610dc415846f001601140238c2f09ce333c1cb8bd1062616c460287290f0e11d4576883319461bb41bb8b17021e04640a38145064a2a244ad8a9f156231c44ca8bef0a4e2b9432685cf16ba14045c08c83173e23a24ffc88f09de0fdc077815b0f0e11d44ff4b8187ee16542bf80cb17950c4e5e8817b143610dc415846f001601140238c2f09ce333c1cb888d18e619941bc8aaf19062a243488c05132a2fbc394878708ea2b9458b88310b9e2d742808ca30dda0ddc0a28313153e2ac45cf8c931701265632e899515792f4643584e70f0e204a23ac65708e903ae08c817f01d62b22132c0ff020e09925e7c7fd06ed035e0dd80d68aaf15ac2ab4bcd8b1a1bb25e5c397139e2ef437647df8fbe324a5e2c87f09ba191c45c8ac111452f0e4468239047a158c50c8522977b046420d40d781ae103a5dcc37f06f60c8c0df840e8edf1c74451876e976f18bc4898634976b190c26e862e97632c2c5494baf8c1e29940e84bad84de27d25d5cb5b140d2de6443885116f12d362a28b4c92bf2efc4af436b911a1f6c1b587b08ab308d42b2855889b321fc22a852d104101f643f84d900f92296452888680cf019c2104399873222425d2c01d17491bf649a86fc974b006c00f813e97472f5442c4b29940a21fc4408a1b165214cc55f8607120d2e86483879b0c0e2afa5cec7fb173719fc3584b9985de24e25cbc74f0e9a18b25cac9170c69260e535842b0dd10a065358983146908fe11f82808fdb075c3f644c393da000c51e434b8696130a5acc54516b12da666788db07b22dc224ec83d09392c163d08b69090d127624e8b04972725e44cf87069723308c1fe4b8f8fde1f543d94b8d912222141cb888897171d9424a87870c1a16b25b5c651177d04e601d813892bf2f544af4a87984a0ff24a4cb6b0dd107860f08a868e4f1c9c4a4484f884e1e523c5c8650f16213a2fdc90d0bf52e261fc866681db044c0764b8797522e7c4eb4b85883e22b42af8790970706142ca45e98cee27aa2acc5b7129e17a22aac5590aa915361ef83c0899b13342a64b818a4e19344744a1394262cba5bfca2f05fe28b203ec87f0eea113c03e48f1925223c43334b7d91e20f025bdc4370a4d2d365df8b2597aa2b42591cc050fe52c762c184a08ccf09e4333445d977e2f5442c885b08b92bf61ee8079031d02fe51780bf14590f461f683d088bb2eec5688b5718221172577cb9f13ad073656b8adf0efe07324ebc6d515fe2ecc3e740b7816e1082483cad7094a2afc57989d68e0b1d9449889070e0926fe11c823313f926ce09089be89ab13544d949f596022c0c2a58aee90fb324c4fa8c94908714ec4da8c8b0cbe326c43e8b1c8a6f15dc5a64281850214da280c8430a012a465488500908b210c4224517952221121a5c34b0a2d13361a584cc90b32bf442c4ad395fa2ffa568cafd17f911ee23d8ad288df11bc5694a93964a2a4a55ecabd15a123a659188868d231a4444944db89b623a2560cac110fd2036406887e96132c244494aab9556224a573c7fb15cd2d3e3c388808deb1bd44464a7b94f622424eac23913a90c0e00883028b731e642dc4925924a222a285c50b10fd1dde3bb88848a5f14bc4404add8b921e642b788be81bf036c06f4469808e11a2233c04708cd1f463e88af094e7022456e47a594e62bc225ecc2717f2292c6068a03184612f22a7c7a50a9d2c8e57685cf14e62c7e5918b1f15262d3a52ec3dd14b92de62b789a496ef0604036818a96cf28bc5168b6712c927de03689e08fc31f8464a49a5910e12e44fb477990a215bc4d2449b87b20f0210dc87f0b6a228c24d850a8403086c10046f78dee2fba379c6f3146114963bc852493af275c2a747df8fbe32525a6cc051699)))) (q (q (ReplayFast.packedGroup 6 0x240838213044e221c0bd820910fe22343b3826509a2191c56088b9050e1b6c065878704c60bd417d83b1111e1fe411285810846131c37380050d7e12ec1068085042a1e14114804317b5098e4468265072e2f3c5e586ed084e043c2c6825707be0f1c1fb83f9111e262c1128357089a22b212bc88d068a2f0c4fe42278db621fc249865709a2191c446876704121e1c25c822705ea0bec4478bc515ba214437385c71232107c37c8256844f08243b382650c8e0e5c376858d0c6e17241464213820e0a1c36d80cb111a002443f84d10c8e2b04104839704860a0c54d87f9044e10344468397020e1fe41418243050e1b6c0658213020e103454d82430e79084e447826305ea1e5407f8045091e084a131c2431795089e443817b044e0bd417d83b10f2a223c0228041091e084a113c40d04862f2a020c2250b0201144438243111a171425d84af010a108c26381bb037a001435f842100820adc34d4225911a158c3ed87b88427098c4f88225041a084c1134107911a002443f82090ece0994083886b081a15ca132c2491239041e0838009110e05ec4468397058a223c5e2887f09a2191c56088b90ece0824365878704ca0bd448c88f507f21c742b187f90f71041e0048397020d0b8625c85810d0e214438f42c585f6111c1fb8107110d0a36306891c84cb22341048bcf088e0a342a683f9142215ea083c7870d9621fc3b3888d09a2191c56082090cae12e42498265111a082417d8bcf088e05141fc83f7051a15340838a5e84cb223c5e285c515ba21442c085c70ac6107c226863f0df21bd448c82f5179d082e2b187a6828b04ec2c686ec820f041c446413b82fa18da083c56306aa148a07fc851111a2b7425c86570b8e137c25c88af10a222344c3826481eb03fc083825e816f115c42a86ae80c701cc03140ab99461bb429e810f028a2cba004c2090276103405582f501ea0bec177830911ee223c44687f90d961e1c583820b0012195c32a8659110e05ec16282fb111e1b2c583878705de22343fc876505ea139c15686e70e4a1c8405b85630b02115c42a86ae858b25dc45189190f6223d42b18a56801304ec05580f505f60bbc184820b111e1b2c5838787111a1fe417a84e7058a02ac17d888f0d962c1c3c382ef111a1fe417a813b081a0824004875112ee228c48c87b111ea158c1fc898a801304ec0bd80ab05f6223c3658b070f0e0bbc44687f90eca0c2407a88f705ea103412184e704121d8447782ad0dce0c8c170888d0ff2157418f87b9107223d436083f900121f0452942e18c1a109c3ca811b00620c042d786af11460b041578528858b221c25c8851115e09964518a970631082e121839704f20ae42c1820b008a08541328229044a0962156c69f05de22343fc82fb111e0bd412184bb096a01a430688e10f2a157408d8045021a1ee401888a306021abc162859e842f037420f40b7911a23943fb888d11ca20e43c840ab8276103412184e704120e5c365878705c2195c25c80ab07b21d943768377042e2a6c3fd87511352236c1e089870e3205f41d140ab89ce1e1c17084b90cae0c8c365813b081a090c1048397111a1d943fc86ed042e2a6c3a8844712ee1ac435c891d07f20c0449e898714a6108c111842d04b219b429082ad057a041c13a80b701550e8e1a6899e86ab0d541d185f285c31e1c365813b081a090c2738209072e221c0bd828d0eca1bb41bb8a9b0b1a1fec22388db0b2a0fe41ef83d9111e261c37f8707111a1c9439086f50aba158c4cf871d0ea2183422b82e10d5e23bc31786c50cb2299a189c4b50e25085e477877b0ec104ee365813a833330445ae8b4c82771bec09d4145956e2a244ca413b8eca04ec12487870b5904ee09d888d0ff231c40a2839703321bb4087858d0292050c5588a9f097a0c4c4308865042d12f65cf8b1708f6002c54489d9154e2aec57288310a2e139c6518765185e333c104888715da173c31d817b16ba0a3450d854517de301421b87290f0e149c3ad8bb30c9a21844328bbf0f4a23f44238b2f15ae1b844dd878f10b62b4455f8a3918222e1c25e41998eca139c43587870eb504ee3b2813b04921e1c2d6413b828a11dc1cb819902761bb42c681490626218443282168333139c6518765028a333c1cb888715da05ec60287870eb621ac430886509c60de437683770cca0a340cc858d0ff62f4210bc787042d04ee273886b02751c8e4ca8ae30b9e2adc58f4439926e1b6421c860d08f9051636581450df71e1c17d888f160e0bbc44682f509ce08243b2881310c221942058a49096a1a5c2d786c18ff2228c3ae84570a520abc35745af8e4622343fc820912321ee437d8563115e16ba34bc72110ca218444686550c4a1a5c27086f91231102e3b285ad0d3e204c432888d0ff20c94470855d0f62102c3ea88a308ae1abc16286c114ce16923aec7d50fae2d52191c0470a3904ee09d88ee828b139c0a282490eca1e1c3ae4145872e05142c684e70dda21ac3c38812842305fc0c08816828b05143c3821113f2218443282178972257c1cb86ed021e2a241bb87fb162e328c32b8c2f09ce08243b2875d17661dec454863715ae076c31e8971132a2b7c1918a8913b211bc56b8ae3173e1ca4602800b0ff6333c31d817b051a2fbc5c0888d18e2085c1fb83f9111e320c38c85b11261) (q (ReplayFast.packedGroup 6 0x1bb40878053110e224c0bd89cf076e04642bb80491946245c4328861110e2a244ec846f0c822b5c5718971132a2b7c57d8693001620c45ae85010c7a2fbc44685b118e21b2c3948c05199e224c6178b9f0eca19fc3918c8307ee0f1c1ef8ad9117a25e42608679171e0b4c3e286c480a7014c3c3888080a7014c641888d00922b7415a886b072e1bb40878a8913b211bc3208ad715c625c44ca8adf00162c5c30f861d0c7a273c1db8893023215dc5f787a518e2328c667891710ca218442885b10d961ca46028c2f173e1d9433f8325176612dc2e2832317161c9431d838880a722340248add0c3e18f415a891710ca218402987871101014e44686cb0cfe0c9430984b714da17143e384c10df22e3a024c2b50d9601242e487871101012643589cf076e224c1cb86ed023215dc44787b70f4a2f3444686cb122e014c43589cf076e224c1cb86ed023215dc44787b706ee1e945e6888d0d962194430804900aa012443582b5072e2f3448b8b4f0d961d942d6877b0c6e195c4404055910e0fdc277854701de05ec0f880f9043a0f441e38bcb07be0f5402a857f0362079c0f28785017609b40a1830106ae0c8456c405390fe191c3b3820d00a61d0c3e0405380b60ad4365887f09aa22344358893072e245c5e6888f0f6e191c3d2805280b7221c1fb84ef0a8e03bc0bd83c701f20f7c5e58345137e297c12b84270afe1fac2b183570cee11dc3d8844d0ce618da029c32508b2098a024c86b072e1bb41bb888f076e224c0ed86470e060fe402487030dfe2104486845c8093221c277854701de05ec0f880f9043a0f441e38bcb07aa016c02a80530afe06c40a481e50f0a09b402481eb0d35117630e82b5122e21ac449888f0f6e2a243208647140e0e5c58b863d139e0edc37681190aee2fbc6518ccf10ca21844408a1b115e14844ec846f15ae2b8c4b8899515be2bec349800b10622d742808c8518e222343948c05185e2e7c59e8545176621245df845d0dc22f545d3885b15a22cbc51c8c11039a309c4e18a4b145a280c29c8c8b138a2d02381c86b056a30bc4308893199e1ca44468c71076e190431e86ff111e1edc54489d908de2b5c5718971132a2b7c57d8693001620c41cb8b1716ba14044e786ed023215dc5f78c850d96301465188650e06224c30f861d0d96245c25e4703910e13bc2a389cb09821f9c64a8b9f0e451bfe3c38880897b220425c84bc8bd31e5c2f443b79102224c435844707f20ad448b878710d61b2c2e483b7111e2c1c00485e50cf32234365867f064a1e6420545e5884e12d44ba8bca876f0ad436587870b92223400487870d96224c4358397179a1e9437686ff076d172612487650b5914f60ed85c88a2b0c8433c87030bca0aca288c9950e5230144438aeb09722bd454f8bb30bee149c5df8bd515a230446138a4b14062ba463b8a31184630345fc8b5717762e9c597853d15e100d6392888d0cfe2f0c01a42b5856a224a161c5150a221c5215ac2430ea21cfc15a82ef061222343c68a9b0586160c3fc804500620c045cd478d856a0bbc44687f90ea21d3415a82f505f6223c177888d0e7e1d1c4358881160e03fc44389410de10c863928034856b090c43583970dda0ad444688811536273c3a3800906421c665a8849a8643090c11f8221111e1e3444383d911b50ad6440824310d60e5c3768a9b06ee1e945e6874d0e7e1d1c3a88009076e1bfc46d888f06422c1c1ef867f056a0f744518a1117250ede440810f122e2194430886b110e195c25c8521115e111c1fc8719141e0c64392861f0ac616842d483b68f831dd451d47a58ff60dda25eca53097a283a378c88d114619c43d888f50ac60fe419ac581066a108a377c6f10dde18fa391caed110e2764237864115ae25c4391475d910e288c4d246ff86062e0c1324671911a228c3dd8a710ce11bee43f864715190026004889280c71e1403184208db705dc55744bf8996244c25f4179883605e455740bb8f0a02ec0df418d881e063403d8a7c8347068c0d0840e8d8b1f1c52946c190fe1344323877514fa1a0c37c85150a221c6235fc265083601142e9416b82d610820a1c1430292016201ac7210b02115c01a43a1874222320b3c167113917d65188b391845172646b89e08a47043c54143a18ac6148c1d085a488fb1a8423e45af913a06fc0ea818e8af7025c0c4453d96161934580897d133216cc5d7450580060742271c48f141d137e5ca88a8898f22345e7883d0ace14fa25ec2230a8d124e0878a8088a71e1c273881288670acc2d0871d07420e7c2d484c10866227a1d1c58d06d90d5643f849f13b50ade27382b6858b1fec1bb42b78b6e195c45442878afa2c52132c11b1779073e078844a8397073c0e5842084c715742cd410b82fe042a114c77d1575089e651878880130024440421395ba135420f420d88a6141415d89d0806b00d42ce41458be617d44938886820f28a464940cb818e0962042c18100d10026004887f010a21ac2068572810b0e5c004887f010a041c36d80cb09a2191c560814501960bbc12182831795051645c876707b20bbc10483970f0e185c124837906da2f2c1bb858d03021fec1e383f908b21abc1ab893d0845041e1ec82ef09a2191c083886b081a15ca083c8db0782221c108865702890216004887f010a21ac1098572810b) (ReplayFast.packedGroup 6 0xd62ff86bd08e50026004803504261b2c513421389ce2202106c3f707850026004889283e3183454741eb81b2279a0f2c9f504ce02da03fc27500fd00264408035008200241cb81e5081a00241ec82ef006a139c22483c083cb103454d836c820309740808258839f137445041bb88ee073a0d8c7870285068e370885a831b320c19b8c84806f004c00b803682932d444ad40f38cae03ca0a1c8af063100de1848bca801322044498037001221fc3238775111a1fe433f84590d5e134447d830d0d0600d4292814905ea0bec4478671044a20d437d83350d7a050a0a4c009006a00dc1cb887f0ae610345e684d10892191c3ba888d0ff219fc22c86af11f624a40a483df078e0fe43608630829322341a283a113f9050e4268904806f002443f87750c8e11642688683006a15cc44687f90cfe1abc01b86d3126a1b34377889311c20e8420686fb07d60f6c48c82f5088e0fe4161863081ff039421040098012224a07cc78504da06fa004c009081a00d43658453110102de5808b030a9628f40e4826d13c5002600480351102010636584528013224c0048309060e23dc17d888f05ea1b2c3b2888d0ff219fc440878701fe221c0bd80b715360ae42c183b1008a00c4020869b06021b2435740b782f61b2c01a87651102139c3c3876105f6223c5838309060e23dc17a888d0ff219fc37882ad016d002644980f9111e22043658765111a1fe433f803500120e5c27387870ec21bb42248a9b0a9a24a41df88230e0e0fe437a85e50aba183207cc88d0ff21d9433f847d1102002411f8397179a1b2c3b2888d0ff219fc01a84e70f0e1d843768bcb0d3e112454d84270a9a107c18f865b0942221a079c5cb11dd02ee4708262815719042b385a0806b0ad4449803505de0bec44782f50d9622343fc867f044a220448b8b070f0e102c52484b50b021a5c457405b8c8e27dc43f405588722e4a029c6cb0f0e0c9201ac2b50d9600d42e48787110101265ab8b8704d603cc51e8abe806b00d43c38880806b012401a82b511260f64435837915122764237800b0d96245c1cb837717661d945cf86ed02322c5c1bf89cf0f4a2f343948c051946333c4328861185e16b43508053110e2bb433286910bba18ec0bd8b0917de0fe41fa88330a2e02ec07c8c7300b611641ab859d0b3601542f3851480ab02ac5cf8b170c760de454489d908de2b5c5718af9161e2d742a28055143610da055c627061a0aec38e405b90d60ad46178917199e328c01a8397179a1e941bb8379162e1b2c5d9889307b201243b285ad0d42014c4438aed0cca273c37681190d2205ec2ee83f9180a1ca41bf8a89173e2c245f783f513b211bc005863b1066145c05d80f918e6320c1bd886510c221fc50380bf12e2265457285cf16ba151402a80ab0d3e1a84365828711fa156c02d40ab943a270c4748c93192a1f9419085150e0a179c02dc6ab0b3501561cb8b1706ee2e7c1bc8a8913b211bc005863b1066145c5d98bbf108e1b8442d89951906328c05580551766035c0c68ab7037a2cbc5358ba71376016a07ccb9f15122764237800b0c7620cc28b8bef0e52301419380f90cfe1b2c2b3883d093a0c4415988ad0edd03e656b818d15c606ec0de8af914d62c3c4258b5d0dc2151442d8bbf17aa2b446088c271496154427e8a31184630345fc8b5717762e9c5978ab712e2265205dcaed110e276423781db0c8e190443f8ad701ae25c45718281132a212c2e78ab70dc22d74597885b0a8a2e9c53c805b97762b445ab869c80a70ad4365839710d61d942d68917179a1dec02d8397056a00d44358bcd0f4a0ddc1bc889307b201240298c730d961d942d6877b1512245c3768119162e273c651886510c230bc32386410c7a187443f897111022e7c4ec846f15ae2b8c4ca8adf15f61a4c5ae8545001620c428b8bb3177e211c428889307b21ca46028ccf097217141918725167a2f5442c885b147202ec33286910bba18ec6418bef0346015423c40bb8b8a2e7c5c586f70a21016e31b86571101015618a8c9280a71b2c3b285ad0ef6214434f86a1122e219443083270cfe084c56e887f064a24843098489096e125c2e287210df2014c31e861d0a7a0c8c5c540538c6e0c843298563086501265a7886b056a0e5c01a888f0cca221c36589170eca2f342d6877b00a621ac01a82b5111e199444383970d961d942d6877b139e1bb408c8893001201242bb8bef15d6197c642837915122764237800b122e2ecc5cf8b170e5230146518ccf185e076c32386410c3a21fc56b8055110e223c1ec839706ee0c9c18b8b771796087c1a383f9097901564b88ae318e626544188af915be145c4c08af516ba15145df8537108e2cbc3708b0b10b6265c4be8a390dd22b52029c6370cae2202024c89306061c6201ac2b5006a1b2c2e48787110100d615a886b072e1bb44e783b7112604642bb87a5009221944308c2f00a601544438aed0c7605ec376810f15122764237800b10662fbc58b8bcd111a16c46388729180a333c4498b9f0cfe145c2638ad715c62be45878b5d0a8a00d41ef83c707ee320c4b880aa806b2234365803515b1015602a878711010156024805310d60ad41cb86ed021e1e945e6891710ca21844468add0d960c942e58613096e171437c803480a7014c3c3888080a70ad41cb886b162e))) (q (q (ReplayFast.packedGroup 6 0x220a0d8c8810cae12e40d8483991220e4441c48499122090c39e484389721e1c1f048418f0e19c241cc2430dd912c6211894f096217f241ac1a115f9208e06d80cf0b350d36443865709720d32410c39b0895206e05e80a69003220c22c859886271b8c18947fd91260fdc1df456b963a224a101c0e9118d080610182008aab15ac2aa47f782ca16ac44146fb883e183437d47b998320a8460d441d8cf6108a1cec3f5073a10723c1c889176629ac4254531910214c43c185208f671ecc48d87b88c2b18542c347578eb224ec3ab47ed8ace16923f5c795112506be4428159035e20b23f3c4b5128514e629c8a40897b12f460d463f88b218fa285c4990a151f8644188e10fa31fe42b389c68f8319044178a748c2f185c3b5888b155218120b6c16d1139105e4428161082d1ef64418589080d1ec624884e08f4311642cd479f910e183c40d479d8ada050a3c6ca4b14621544131445f86ee258437642e585ca117c16084228f17159c360476f92e22d4a1a2cc8b10ea0d123b3c91f0b311d7e5fc894916ad1cce43584e711dd1cb6272860d0eb10196068801716a20f64032472584561834369472384921b4a390c891102e1bb20acc88502ae22cc0ac471d82f6103a23cc4b910a211e238cc88109721e1c32b84e70a411c1e4c7886702d5199640c80030661039e33280e708411c163d98919098f1fec26388828e071fec18546ff83be0efa37dca0d0cf10f261ef83c88df324b435b42c387020b0a37bc3df0e211bd63b28b9a8523081c21d82908de309e420684c08ddf224412187b68db7224c1eb82eb041914465fc8c1310c628e443985110ebd1b5e5918c248da7162c46f46c991262df41e245e7911a0bac44684210f3a179a362c54106211b0644188e10b351afe4488247139d171e448839305f60dd228fc00911050cbe4468381065d129e44283931379126e2e386b88603075c4cd40d5910603540ae8300807f00fc20d448d891a129c28f41858306061440b431d8936224a0efc1df10a6223a17bc31d05ee17ca35ec63b12fa221a23dc47b156211bc4ec8a8b15122354559458f910a220c088858e870f1fec1c3446190fe00f4230405580aa222a043c08710fd1a765b4889281ff03fc442438f8c1a0e3a18ac3150399111635f888486ff11141bf449d888a12721c4c3891121012602488888d2f1c644494693979622422acc23d0ab109d613a888487d70fac44842ad83020ab221cc439110919e63cb84a48433190410c45238726148a249c493112100de01b88908b93090c2e4447588ea2202075c30501d5078616b81e08ccf19643c545fb8cce224a2fcc8f11125156e4b5888c8a6f2b6444543bf91261b5c1df44d5849214da25fc8870bf617e2179c2f30db5125625f8880848b09144ac448b8da2135219ec6d109290cc62ad8c18827b007c00d816a81fb0094010816a81ef03dc07e833c816721e420f4057866202cc09e405180a2015c5a242b589160ad21bbc8910dda23441bb467787fa308c612872917e21fca339c2650cd519c642889a08cdb10b440c43e787ce222a332c157005e290a326c889021e09241cb86ec8c3f23844ff43e787ba05ec031c88b00f20a4c14b8095023e018a1dbc88d07ce223410283b686f30bbc1bc461d832e19b22ffc33b16e906be0448061035d179e103832c8bcb0824149455b98360aac4a94137821e220a059c1370165105e02185c0880f220c2ad89c6815b101c20b408791160b3c03785dd015a0a5c04389d28bbb222c167806f0525172e23b80470b81133e26784228b8f23fc35a45a188461e4c58d457f91160f7413c8292832305ec0df819081ff1a2c0ab804301fd00be0ab802f0895153631889230c59152e0dd853d919e0542283c6431042141c22a8499114514e6078844a8a6f088c12c4525910e17fc2db88a48a2b304c4318a3910e6209c1a586990f12144664d8c8b1406292c27ec67d1851131e087837087071ff41c144c187be236a25ec72d0e66227a255c22f045608b453443f987f20efa252c67513d5121643f876b099d11062428801088212863948bf0893b0dfc5974497939a05aa244c07b00f2276a243c009111108660ed882f031505ce0b9815081c3037c107821901c111e63c385c688e70024444426784ce06fa22ec0450d1504e609c8420889b09241b9443982ba10e2224c453110110e60728156886701bc056440b88ee17c21f5c39709250f6e3fd837287ab0554078868b0717221c32b838a87a32214087839704e90e261cb8388876f223406c879e841b083444943b190d6236a01ac0350d7611ca05ac87f00ea0b5405a80a687432b7c2e78afb13010e3e20f84e511bd0e26004849311050dfe4b8882b154e2aec570846d0fa207321a2cc9b05731e2415c433588b21fe42d2432587ba21ac1e343219122043c1c7831f86fa0dc2060c89105fa030218bc2490d6d0c562528b0486231f8464943018f7a220a0f5c06d03d50b4e4f785fc82f30bc40bc42c391220ba41c98374857320a44b7869910d6133215ac4ab0a3d0ab6006857700e220720b5cab1156622144cc816a850f1fb444140399106075c01c427582c2010c3454263990a210c44741cd92e220ac5538abb0a4e19340e68ad7094a121c57987a084af05f4477423f91020fe41fb88870972050a109c83f16cd) (ReplayFast.packedGroup 6 0x5f42f886571101048e09187970f3213ac39b805513d222443e387c90f8a0bd40e48055110e195c44041c9828a1c5c208889307ba221c44485f1144610942c5821903da087419b889b064a0dfc201840910e2192c38986490c7a20bc0c7848f0b0a07240e981d104ba10c4136889c83db224c12c848f0e260dfc1f983ed11260f74444825904be123c0f687130dca1b24201886b10e2192c417818f03922274134827103a10bde444800911090866404832282471e5c3cc84eb00aa221c3e387c90f8a0bdc44888890ff2224c108824704921f2402a87c50f2e1e64275888713d20bd426285f11446162c3918451008e1bd4445889307ba2214087810912b615dc438855504320ce4091815485ef0bdc32b888085ef1fe41248145110e17c4511858b0e46114438b82f71076167c21182af051e1ad43d482cc8b3f158c1cf859e90770fa41f886b48e6f1f2402a87c50716220236cc5771245099e510863280ab0bd444889f100aa1e5c3cc84eb11121cdc13389e90dda04dc44240ab8156220a07cc0f904e21e12133c891112610343cc89f100aa1e5c275883b11021e1c13386d9102520ee448879913e201543cb84eb1075099e3cc860c81f3099c07c483b912610343b287568e6f1b2c5134055912621ac4f883f7111222444fb86cb127e172439b883b00a924fe43582f513e222244f488910dda04dc442405591222224121824911260fdc17a83c707be0efc3cb879909d624fc02a888313f2109c076881693f3014c44049f782f6224a4f8c9f10dca1f143e387130f0e22024fac99b0b9d27c6448888b1246224a4f7c51d04c21532491c3f702f6248a02ac88b0cfe1fe4508805493d72384486478b88a21e2a4f4c891072222224f3caeb167d278e22c876b0d65274e4438aed0c76273e57a8bb0886f10dc55e8a9f16f524c637e888a924b23945a1893115111bf633f883d0dfa24924cac971133620c42e789948a731e6429c41179302045a4e5cbd715a121665eb8ad2908f2f5c42c46518ca2211a4e1c651178115162a28846937f15145e049bd961a2a4a4ddcb0d165d268657c8b1088f711ec571499f88f62b92005c47b001511be2378ae2933711bc572497188de002a3bfc9c30efd1e3e4e1878e91cb270c570465d92e21972415c971105510de21b865c820b0414443402f805e221226fc11d09bd10ce00a843285e30bc4448437f91ca224a148c29111150c561bf83148daf1b5c448431f863e22423fac7f51109237e5cc889090af215c448483b91be224a3e0c1db0f81191641d86448e4b08b4392405b8c82016a2aac3c31125080e3cc855482ef05dc10143138f0e0c4a032c00f00c9148e29188908bd31b342f449998f0e28343b04997941a114a4bec69f12eb1b7c33c478b910619043c5476f953e11ec2388975162e2a445ae876f12f926565ae8a90930f221c576863b1065260621b882a92fb2b945708ac692f3221c576863b117125de4438aeb0c0e22e24bac00b15ca20c24b7c47b15ae002c5718830859b0b34441449391c2124c441496b90d61afc3484137801204da3cfc4770f3d24063b584dd0ead1ab64808882855b004c156454b910a11dc078854a8d571aac35685ac92cf05ec06b496180f20f740bf89e892bf15bc2f84959907e19920f5c015001a2d440f5440b81e2102a4a9c0b9081d0cae35a86b30412277a02bc32b00ad23763ff88dc8657056c195494388ee23ba49dc7870b5923c647888928c6b18d448b86368daf0e04087880e8ad32fc43ff86d685c70b8c2b4443390fe23dc219493790fe116418648a7910e16dc32b88a6926b16342e94931931a2212495ca0b111d249e44983d905d605ec106492387ba0f0a3e7caff17661f3a490c0790129246e55f8919827a16cc59a4547911e087c2a3476780122212166c7670b3d0766448810f0b8d02b61f281d9059a02b242bc10f10ad243626e8a2a85e30bc449c48c1911a157c4604905910608bc11587f908a21b0247fc1df077d23f630781c1110d14f629e844a8d3b328c448889302f6333c2ca8b7105de1a7247ac89310d605ec3fe82fb112123c617d87fc871b211c5cf8544868b280c1a2431f871a0c7a474c26904cd239636586e511160f741e14853881a21ac3ad43c3878a23cc1e147f5821e1fd2336c0db090113be4298884841721fc44187a104161a0a25ec88d0f4a0ddc4b3853e860b19b41984105910a223c27785d1020a00ba085c4bd183103ee07d80c913bd0426182810a81a70574069810891bf0f6417583c6908f211c5d98bbe918f286c21b892b16a6231a0c3c88303ae28f401d818691af22441cb87208a4f25c429348d584221eda410c0ef10411566321849f107a1562016c02d112d21360ef884c90db15144258bbf0dc22cca3eccb79141916d6446867b0fb21eca283c5b50a0d061e4418b01139a061c43648d1954e2aea467cb1716b91ece3d9888c918f05ec58b8b30903b01bc40e45e78046009400f888d07ae179a34ac87f0f4e1a5229fc53f111922e657c8b0e8e0f16cc38348b3829e22b2457c49f0a19219e0ef8b6c8a171e9c2854855877e222a429c0e502ba056230cc7f70b0d06b63fb815681cf048440f405f915a28fa017c88701de00bc30c81ad00be039a285c6430a15213607881ab134920864108884893719ec24d47a18f42)) (q (ReplayFast.packedGroup 6 0x93c232850d0932175c2ec88a30b0e2ad4522457595ea202228dcba115dd0cb60db832c8573090c3d440e597e22c92047cb5710b101de6028a1b153e260455381ed08ee011c4448bb31126333c4488ca3072e220432c86551226195c28d888700ee21ac20688f30b0a24044098ab90aea2ed41b7808f1042092434f86e3141a2fc43fd888f09261ef41e88b9f06621a0203bc889112618545cf88810cae2bb44c68a1b153e260455381ed008e11dc44888e70572090c1cb810f06e204b45458b7b16862bd4443812513d22e9c58b8bb313ea274c556800b133e20c4422838d02421ea418383b301ca0f4419889f9111e215c40a85331946333c602873711162fc413c86e110b601dc608860f0a9e281412288f7135a1fac44b82dd05b6104c1e981a90789185644488910572090c23b8047072e220432b88870c86220c004888b159e2234208826108be24d42c482f5127e223a15cc477008e224444483971102195c44388150a36195432c8ca3199e224c5d98c0514362a7c4c08aa703da30bc3d886c30766152c08788e713f20f445cf80e511be05944478331111a31c439b8bf10d02218458b82b913062cf42b287db0c291b0e32b8887122622441cb88930c86220c004888b0d8618a4208888d05de25aa361c76b0f6222442c2857b013e2ad43de468198e222343b58c2f08ee240455c809f0c8a22b42af8b1705722f1c5e488690d861a8c3404195911a19fc5c24077962e22ac59288c7142617c41ee8077037a065239bc76b09ba223439b867f107a1b2c466858113aa25b42ad4a118f660f7c2f249f796ae12cc56589f6886305b4218810a9417239457a45a98b522062504cb6b1155123e5d3848e85732a7c005899f1062145c42586e110b628e444389f50ba62d744478c83155a16c415c416d9832306c18282a9054205b244fcb43113d27fe5a18b628b5316a408549bf955a2c945d386e1137d0a3e14782890b3127f64ea8580868b30441a249f981de0e6c1d949f782a62e82247c9c3091d27c6104857e8ac3158435649e9962e20224dfcbbb16ae14465f885108823220c2b384108e6f0a2c1448736936b224417783ea857321cc59282b89363159c19a49938ff2278a4b6c2f50e05254626b8688927f1ec434448c58cae2312382c37705ea1c12485c799148122fe3cc88be91cf043c33040399106106c473803891c7221c576863b163123762068ace9163046c44248af9032309a2a4cc2709fa0aac3af45418a82285c2a48310915726e44e548a18c76051a15ccc1114120ae244fcaf5101318ec54a4345984e28e452583448fff2b5c19145698ad228c23e4cbfb0ffd1f1e03c89508f8b2e7c36a89d713961442178c8910026003c08982f08f870bbc44940d591060e0406a405982c2010c02c47a991220e5c1bb47979122090c01b478b974e26fa39bc643115d1c8e1eb88da8d13107c5068689115505060eb80d90702043c0a0471384921edc44446c7801e225c066450b8a1621fa333cba90da9197614486b48c930e0457b456991ba15a231eca1f023a238a168c8810f0e139c32b82d08af709241218758817302e42bd460f97e231c44eb8bf909fa303427f8b7107fa308c2b48c1918360aac3e987351291047608e888484971034125460399261fa464a45f194d622222cfc447108d161626888a1110914f65bd8b3e8a0b1c1c59f448f9396111e5d98bba883b1dac30241bb8bee06ec0a243cd8c02180c211888307c226ac39c8749079a180c300842311060fa44b643cd879a1c52208c8830ff21e8201ac89105f6180c300864d03b21fec3b580350d661ae422a841c84972244125866a81c3108401d80e084e3197455e8a9f0a4d098e6388c1110c628e44468c85181a13f428a8a4b19263254054826306b609c21d9c53d11090cde1ef83c486472d8c54a89bb05ef18ec4f3427194621994611425d9102286c299859283db2aec3be843683a314ec4c989b483932cfc3be878e82130bf410f89b0813f183448040558f8e1f144408055062622b202ac8811126072443581090f2e1e64272805512161a8404f875503a2222a0e9c893030a1b6a0e8c8910972248c44341c99102042402a88930f321e5c0e483f7084a08ac272889100a6226c44541c98972221a084c8910212090c444412391061fe43c5410991022244449840d05ea0424376812315362212091c8911126103402a82f50972221c1fb844682130e4444440559122048c4418055021e221202ac7971122048c44182f513d204241bb8055110e1f143e481c90be2288c0be81450f3213ac3e387c306e61fec3bd88810cce2204449886b081a1c5c42087571202086438c80410f0e1044372837f0ec61da443f83b31116094419b83a7113e01e412f86c70655072602a84c5110d042644488911126084402a88870212195c44041099126048c44181c9021222120e4c0551162224c0e4886b0f921f140a287970f3213ac4488889048e090c12481231106221c3e3881703a215dc1ee80710e2e2d143ab860f13e61b74282877083a3224444481c910d61e5c3cc84eb0486092444587650ead072602a88910246220c44987990f2e0bd40e481d1021222120e8c22b09d62224123824312b6222c02988808393221c3e487c50f2e288c26285f08247015444388910f921f1417b888b0246) (ReplayFast.packedGroup 6 0xe4c0ec8385110216dc0238657069a26944a387f508461c040b0812514b204a405a435f91220d7c26f88830012222226fc6ef11110fee157865c86bf222c13c889107f60d7c44443fb9246221a1cac88b059e220c3fc85670f2201e44f8435f9122212415b8880816b001405a8420821320f433f83950eca1b2c4a0872707f500d603b828d09ba137c2db876b112222a433582490b8e1fec2f08889006a0d7c44685590a7900d6445828d1122222417d86bf006a077c44d4035851a137403b889109be16dc454866b04921dac3ab886510c2135c44481090b8e1fec2f08643128e18dc130846705be164401a87fb1122107c2c7845911760f8c446842307021c3a29ec6cb16dd00d619d87bd097e203401a888c89bf221c4448109851a0fdc44882fb071603bc35f8109112e1ff444581370dfa0d7c44643c991062a244c7853c87170e2c44883c9026e22221e4c88906be1cda1c5c88b07160a341e485c311210f2626e828d00ee224417d88a9107222221c5c4dd051a01dc44087870716222c14683c902fa23c444843c9851a1854446805507ee01dc26e88810f0e24bc3d8876b094a22443f082fb0c9a076449d84df0ff61b941e488f88717221c2db885109ae0b4425c85dd03620e2c5b689ab0fb21b7c3e585ff04f6093c38b8a7707d2188639c86b68c2b222c03b86210b7e1852146c4dd0519147e448813714f50d7e44888670a3d0a36146807710ae2244436886b0c8621c431982610b7a16fc306835e90db103444948579112215c448486791be224a42bc28d0012220c09b888f0e6e203646f88928feb011c07881548a23333c28845bb8b76107a361c04701e21fd2359c11d021e1042311c8f90b6a219c19b44df8bc224b4436428d9126137c146840d1121178e3e78bf883db2a9c0f644df89be16fc3d888808bbb221c42889688bb731c460280af10322a5442d8b6b11562dca285c23b0a1515265d9888917e22e9c2478bbb182215244318b4689bf223c26f85bd0c1a178c4488975154a1f84087842502fa0a344458acd112609e43b584dd111e01dc3218889072e090c15c8ab505ea1e542f0814f110208243c3892f11f20f7c2ed85dd1019178e146888b09be224c2db8887111a2374448450d8222153226fc0770c86223c44884df051a22241cb824314f62ad437682f50b6a1b0c321850d00ee223c44884df11120e5c14682430dda0bd425287e114f62ad43b584dd0c4617843bb86350c6609842ff87470d12157c49786b3114623e42f185868d87221c428894712d20b4421146238ea218ca252c69f0dbe1292286c88d051a01dc32188891122137c53d428d80ee190c26e828d10d6240413d869f154a18ca146c28d0b7e1ec4440428d80ee190c448828d0b6e137c44788510c4622343b588890a1a2244311888d051a2224361889f048e222c02388571135227e448888d00ee190c2db84df111e1b0c1cb87a9156a0bd42da863504c21a2440f88808a1b251c4b4850d04921acc496870310da0bd4447885108461a1c51f89dd0bfe18d2436c2af14a11ace446876b0bc2108c33d88b30b6917861578b1a8a1b223c42885b700ee25a44a38891111a190c26f88890d860e5c3b584dd0f522ad417a85b508460a2c15784550a1a1acc306856f0bc212fa42bc1a703561fd240fc2d10f87253c3bc428d973e22443218623111a0a342de809f0c5610440878b170c1a221c6678ca30ed630bc0238889072e1ddc3e186259516276444483971766043c4c6888718e230145f88a9f04ea1a2c238815d13ea26541988b5d071a2ab4370885b14722dc45258c27182222ac293860e851b01dc321889109be221c311888d199e31c4651876b185e30145f8804711122ecc1cb8b9f051a0924361898d0eee1f0c54589d912e2286c21b899b13ea20c44228a9f0d1609d45bd815d0662119455685450dc2216c51c8b711496309c60888ab162e183a146c623111a01dc321889109be22245cf83971766221c6678c71194630bc6028bf1008e0dc455a828d131a189454589d912e22a7c345827508e2266c4fa8831108a05741988a1b16f6119455685450dc2216c51c8b711496309c60888ab162e183a3f5c887180a1a2c13a815f02ba0cc451a8b170b091f0e32188bb11c226c23bbc04702ca1a2a361c8830ff20a32340c235047223e2312c047025a1a2a146c76b11061f843de86750519188e448888b111e01dc3218621110e16dc42884df0f86251c4b4888911221dac1cb830b12720db43fd88830492278c53f8a148c432244444861502fa16f43678893013e09fc13e82ef0c560994185893912d61fec074881f01b6271a30ac89111120e5c32184df0f860db435f82490482224c44b861711010d1642d848f0689183e576889f110d1766472877d1685175e4c089f508ca263454488e513a516164fa899516ba21b21e2c3d314b20fbc1e2456b918626fa2a5c4650c0e2ec2232cb4313a501de023847700ee05f42db85bd0b7e1894443889108ca1ddc2e9811b09321834480449991260bec206856a88cb224444484650012220c09b8077111e224c31285bf0b7a027c206873706f3090c206837888cb01dc2db888b1122223c44988870c46188431285bf0b7a190c04f88dd111a104402384771112239c0b283970a96043c121840d0ed6183444085131332))))) (q (q (q (ReplayFast.packedGroup 6 0x218c3c6826318462e941984289855e0a24357428b9926325408389c50fd214d2135ca4b199e25520ccc547112d04a607e8b66819b066461340b5941a12e4428847910860e544a782d28157224405580b511120e5c09b867f0eca033205ac88901561d9433f883d016a223c3658727114604a444040e7826e19fc41e87030ab6039a094c6cb0012220c09b83970f0e237c2e4870481cf002444181370eca19fc365864d0e062e4a066c2af05121abc18b8ab48157220409480b5111e333c44483971766281c1358a89110619043fc8567153e149c147890504e2039c6178bf11116320c41580470156046408e811b056e15dc58b8aed13ea26543678b5d071a1b8406682f50f2a12942da8ca3084e2a943448a1b0aae2dfc50585da819b222c3678b170f0e139c2b387f9185e23fc1df84c10a7e328c33a8aa5051502ae0948787016a223c6678889072e09ac54488830c821fe42b38a9f0a4e0a3c482827101ce30bc4458c83008e1a2c06682f505de12942da8aa519462c5c18c8423095e02ac5bf82ef11120e5c5d98bf1140e20ac16f8aed13ea26545ae838d0dc2176c57a8a1b0bb102ae33486e508a6171443c886110ca1cac39880aa819b1e1c2738889072e30bc445882b11fe0efc58b8ca30dda0dd435f824912ea2a941458691064e0332055c8e1006602aa18cc8830c8226243fb82250b12166450686aa85bf21340d3844a851725c44cd8831173e145c6028ccf17e2222c2d88c7105161b942bb8429102a107c0d3848d096a27d41f08b5d08460e344c786e106310a2e44583dd11b509ae09480b5111e333c087898d01ce30bc5f885b11906281c415804711122ecc1cb8b1704d608d4119828b0dd228bc16f82ef18e2286c16881170d162aec651815d173e1994602858485bf09ac08780e711122c5c1cb8129016a2fc4445882b077e2e7c602823504661ba45d98889199e26346178047153e1a2c1af8aa702ba2aec33289f5132a2d741c68aad0dc22c9442d8c11184e292c2a88ca311be2dc2135c0e7162e04a405a8ccf185e011c16f83d505ea0bbc4408a1b19462e7c6028c7111120e5c5d9810f131a2fc444785b11906281c415887f153e1a2c1e88625154e057418287f9157616142da89f5132a09ac4c18b5d071a0ccc11c86e10b260c621eac889173e039c09480b511160efc1fa83ef021e0b7c1cb887f176630bc5f88a071946237c1ba8c71070a0df405f888f199e26342d88c831056011c50d811715761faa18cc60f0a910b7e08780e711120e5c3bb80b5111e21445a582df1102139c32b88810f0e0dfc18c42df872e011c1af40e781ce0e5c44440e7910e02d4447885107e602d4447888710a216dc07386e511020b44453834d1086108a073c88101ce0bbc17a810f025202d44478ccf110e21442db8c2f190621fc02388a709720d3454f83d50dd205745b382d1140e20ac4c68aa71576266c4bb888718e22ecc4b8860715d620cc5f885b105be1fe45458ca30a4e2e7c5a1884514362bd4425879b176215aa1f9c8830c821fe42b38add051e24145068881110e16dc32b884316d90eb632087f911c21fb2073c0b5111e2204444888b077e043c44388510b6e011c27384b90f0e21341ea83ad04fe1b9428780e711ad0eb644583dd07810e5650685ba86bf069c0d583b285bf221c45385b70cae188a094c2df15da221c43f888b04f2222450d888117660b3c5f880b5111e281c41584e70f0e333c5668c71180a04a43a8874d10c22194651897506be0474087888315122c5c32087f90ace09c44ca828f120a1ab44fa8aa5153e0eb45ae88a90b520e3428985190dc228bc2e2885b11ca2bd44048b6b1156304461384ff16e20ff46118c0d17f212cc2a7898f0ee20fea1afc797111609e44408243072e011c1b886ed156a0c1c47b89ad05b60b741af822b02461a2c1c283c486bf222c56682f50b6a0b3c13c8047154a0d7c13c8385078a1a2a1afc883072a19042b383df051e0fcc20f88e10a7211dc31a412991120e5c12181290ff2131a094c2df110e21fc445888904860e5c16780b5111e011c3cb835f045608bc2128123021e0ae41b8868b060e04a21fdc3dd14010fce43c84e1084601ec2f2822482530494094857886bf2204273835f07fe16f42df86fa86bf1e5c4458acd1102139c1218397008e0dc437682f5094a16d4552835f048609e418388f7135a0b7416d8397070a0f14345435f91060e54320856712860a3c345844b01e222fc3448a0d10f2138421188a30bbe186216fc88b016a223c4288889110212e432b85b704860e5c27382b70f0e0b4456682df0e9a2ad437682f50b6a253c3ce85fc85bf02d44478acd111222043c382b709ce090c1cb82df110212e432b89ee85bf2ad41688881056e139c42884b90cae16dc12183970dda0bd42da894f0bfa1de42b68a0d036102d644880b505be221c47842df91160b7c2438882816b224405a82df1106002444442df821e0fcc1af82fb0c9a1d9433f888900120fec5cd824f08c2118c16f8469079b1b2c49d40b5816a220c2b386410ff20a3c445835f008e224447888891106159c32089050ff2222c17d88810dfe0e6c44186410b6e195c25c82b709ce1e1c0dd83cd0c72204c2c48a0c816b224416880b487e71fec2e340b5911623c417d888b077e0fcc1f686ff021e) (q (ReplayFast.packedGroup 6 0x56c1cb810f030a10840d7802f0482030403a83ab13e5060e3ab857b0c9a0f6c29184090306151c44b815b041a0f3c4d7418385f601541cb821f149a0d24104848682b7224c17d8397111608741a487dd069e0a640ad818300de293422241d197e2002c4c08aa71576266c4188b9f0a2e2d0c5638b5d0a8a1b84503888b15da183c2478ba701d22fe4577854f12ca01e41ee86dc832b039c4408893005a010444584530dca248c4474185872e043c44087870766151c0abc04708e904ae274875681d321740744127916e187a074cc1309fa292c16c86f303a1039e0168033111222042298041199e2fc44488a1b13021b7c44385b71102139c3718657119611c44cd89770c0e2a7c0058aeb106626345458b7b16861414280850d097208643c3847503c630bc1cb8b1713de284c65187d90ca2223c3708701180a2e7c5458aeb110e2c5c5ad865b1426281c2ff8ba7091e12fc131860117f22d9c28d40bf89ce195c477402d806621ac4498891021e049c4be88810f0e22241cb88df005a1b2c3b2833d0956172455a8194805b224c4488033153e00b454580e9024e16c4095886b162e22043c3847508e2263450d8b7b0c1e27644fa8b4313a62654328888907a22e7c5d389c30b3e02fc17d8c83021e237c6388ca3122e30bc5f8848f072a039c6678235060a2d246028c1081cf2ecc5dd8b5717920fec4c181d905c902fe4498891021e21ac46f8c71072e220458b8ca3199e263432687a906ea06141be838501ce0fdc1f783f5190602fc60280f702ad076623b84ee82af2e7c5d389c311021e1c23a8aed143630bc5f887c5091e153c6088a0716921dac60d83050c0a1c2c296849481cf224443580e710a904ae0748557110d049e0198891112621ac44782fb0c9a049c4448199111603dc440412781d2155c44340f78eca0f32074c89310d600d2059c149112500b60198891021e224c43589170c8200b44be83d50e4a2a9405980f7016600b44be891700662244087889310d60f543928aa50ace190423b862911120e5c004888b03c203a40b2816302be04b4093812b066a0dd41b88309102e01bc13f866907de0fd41d48a59135e0a5c0f780a681d322441cb81570b8203c407480451102242c1c784270f2a1c8207bc63511c2109c444839701ee0c243ca8817008a0dc4096868a81ef22441cb810f0f520dd446b824102661b1a059c8930a82221a016c7f900662244087889310d6223c17d839303b219ac326812d005a224c2db88870ba21a2c12a8888805b02cc2cb86f5111603dc07783f70d1600b43fe40f79126150444340b3806621ac449888f03b204b44488641021e02cc18b84a68167224c2a08886805b03dc0164033910600cc3208567120a22044cb85890b7a2eda019c89310d6245c44888831112002444588810f0e1564443819912fa00cc31488e107aa2982019ca89153e286c5bd88830c82159c482886b11122244004888b0ab2221c0cc897d154a120c44083971126245c3fc8c2f056600cc17a82ef0902080c08d80450d1618dc4c48477084614e450680b28407224444982ef11061fe42b382f509020bec43586410822281c1598a8913b2286c21b899b0b9e24144be8aa50b622bb44438ccf19461e542138689040630145bf88e50bae2bd42808b1710122e7c169403390d6220c320841107e61fe42b3859b0d5a2244004888b033225f43c3889310ca245c48282af0ab610a400b811901d200dc3638a0d083e0c2c12483270d5624ec25a853f0ec6147441b8477006605622adc88310d62244004888b11261afc2bb83dd11b506664498891111e0bec47886bf0331156644185411125115e44184571295155e44085498f0e11d22a3c887104200bc02288968a87139c32c88650a991506440878708ea12bc01ac0350155146650887ba8a230ff418244759102139c23a450b8702043c1cb893906de21ac4804505910e2bac30389ce89c31b142a1854089bf224c13c8722898f228c3d944c1851a0fca241c00b130d0a2e18486c6820f041c3018483051512f65a888c90835048e44687f90ace19040be85bd0b7e155430683df0a7e19d455288e10da6048c228810f0eee1692257c5b7095d12ce2828abe895f195c39944a5812e0e92246c86b0b8d121e3ee87b28307224c17d80170d8e060c06d86f704190abe43082ae83c30e140f040e7872e223433f883d112612f40c283bf01cd078e2db865703c50f561c583d4845320ac55382290b2617642ba44698c520d5a1e9c98f0b660f4a231c7810ec61d62230c87f09a208e42854447888e2162147caeb110e12cc5ab89f7174208e4147403f92e600fa225cb0311fa2c021ffc025004617c21fec233046a1ba21fdc23b047a1ba200ec01b003a17c21f9c0ab11250f560558892816b22441c982e90dad02ae05a817b015508a61148270816b221c16880ab07aa223c0be88811122221c15b8889072e214425c865716f21e1c2738b6d0d0e19ec1f082490ce202d44d58261049e188431643e18dda2ad41b682f50b690f564408891110e0adc44480ab04221cf21e9ca6502d50e56617851086332e7c57786d510b10c5e23b863485bf222c52c83d3105a01d4153829685a7320c6388bf1071a123c3708c1110c628e45b88549149608e445742af8ed21912147c9c91291098e6068c1109fa) (ReplayFast.packedGroup 6 0xbcc4b542b78f0e139c447819910d6204c37286e30dbe1b6c0be81268167221c3038aeb0016223444488931102224415b84af11be2a244ec81e7072e0db41248b9f194612e432b85b70f0e04243208bf118e62a7c58b80bf0c6a145c43088650b12162c50685ad0ec609c4293899b12ee2d742a286e101661494428841910d21f7c4d28a251686284c5d3848f0586320c1ca8b5717662eea161c7cb0ce102ce44982ef110e0e5c15b84af06da090435f888f1126221c25782ef111603ac059421f843e26743c481af05860d2a19ec77d11a105b60d7834a82cf05b40018166866f25743708a4b10ba2b0c16c824b05b90cd612089a6865b080c6068a39041a0cb201ac4370efa00d2196c87314962c9a18bc48f174e080c5dd8a3910e6076426681af0f12326c5618a4b12ba07bc60d8c0d0e6a1d7a084c00b111a222c4498881112204242068887056e29ec444426b90b6257451c826a85bb076464d82dd09990aa6154878885ff0f2455f42e5958a087a16fcc9b06960b763c481ae85a707644ae834b0f7e06ba161c571057321ec125865f19050ace519878918ee2672154cc9b054331dc10f41679832306c19882a90542059a016c883103200b42b042af89923094217429990063262131c53b10e9095629d8c8c8497280c43a421f94063232106cc131851080e608885e83df304461441e792e220ca0f0c97110610766667882683a3333c41441af999e1a620a4c149112506563398890830b092c44841838dca0f2a039c02300e505ce08782c282c7079c1ce415f857222420aec6491119056e177889282471f1c44540f991d203e208bc0c108d9042e20181e08213237444940e981821dfa056c3850159039e2768724818309c447240738036075c06c807302f60f6459540ab83ae03645a8895680df0cb44fd400b8016224202fca310216308a01ac117157500ce23b88c480631b8442e402f808605ca016c8190b4e16a2005c00b005a1034449402d806600b401782f50016222433f883d04860e5c09b8ab50f22157c440833d0c1a0422017c2ef112500b6449805f11120e5c0058243006a222c167803305ea2204017802d060e0c2413c88f70f0e0b1c27382db05ba00c4087824503c21e5444b83c500d6104c25d84950a3a11dc0ac80ff0352001419b8ab50d021e9c17f843280632204005888b059e017c444824304f2139c0198307061223dc3c38035005a0e5c17a802f110619042b382af12fa1fe43928481154a01bc08d8045006200f42cc86c10d161fdc3718879018101be44188810f2a01bc213865910ca232a037c8830ace1904183888b05ea22043ca8897084e01bc20988e10a3212ec50c87d50fae02aa060c457084502ae29a849480bf002c445802f159d00d6019888f05f6224a019c03300160ae44444033910600cc00488888067222c005802f09be224c019800b11160b3c44185670ff200bc37882790a7e08243e340339116002c0178893111e09e4491402f801600bc2068892805f221c440802f110e002c444888111260adc424402f89821522016c38b0155002e448888914362604019898d153e2a9c55d899b005a22040208bf108a61b8c36f8ccf1126139c0738c2f07a22c5c0ca85b1001611dc2a688e119462a2c3b78b9f16f62d0c5638b5d0a8a1b8402f82490d4218344da8aa5115a2ecc6388aad005e222c3728922805f320c0178035000a0ffc592851517f22d5c5dd8ba7103e183a02fc02d110201045f8803301ce224c22986df0dc6139c00584770a9a23843b78889173e2c5c50d8981131a2a7c5538abb13362a2c5bd8b43158e2d742a286e1194606542d8839707a2043c3728ccf185e24043ab805f01ce2204449802d08a61b9402089231115017e641802f066203040e887770bfe017a017ca1b1302263454f8aa71576266c5458b7b16862b1c5ae8397021e2204273878702ba03543458c71008e086423a870b0c1e301460d8344801706542d8803301ce22044498b1711120e5c1e8810f143626044c68a9f154e2aec4cd802d00822fc422986e30dbe333c2738c2f08722ecc0178c8300160924350860d136a2a94456861f194631c4545876f173e2dec5a18ac716ba0e3455686e1006a00141ff8b250a2a2fe45ab8bbb174e183c16886570f8500d658b8981154e2aec4cd8b7b16862b1c5ae8aad18e216c44b28421085600d4592851517f22d5c5dd8ba70c1e2eac24e403597920ff435386a3098d002e44084e7005a1d5c480802f19062ecc01980e711120f44087839708720cc40ca8893162e2a7c0058a1b130226345538abb133620c40208bf108a61b8c37286df199e30bc6518b9f0a2e03040238777006a1b0c473805f13ea2d741c68aad0dc2048c1ff8b2501d22fe45ab8bbb174e183c2938a8b0c3e11441d641239126100c204876d140e0cc458b888b199e139c4c6896508420b7c2c98075053e07444f9866315160e9c091812680bf220427387870b6e214416884b90cae2d2c4f7805f096103061988b171102139c3c38a1b08ea01545458b7b03a10156392861e805f065444483970066043c01688810082222c22986e51126139c3c380e700aa0bec25385d302c6057c023804508ea060c44087870066043c07385d3008e11d444983f701de065402a8889072e10e41e8802d0082222c22986e50eda))) (q (q (ReplayFast.packedGroup 6 0x82e43f888b09ba220c323876b126e223c02a897d0bf6077c3fc8459110e2204168878709720734211820b0682162c3ae42f789fe1a720e6c67b13561aba0cac87f1106191c44880550ff211643b584dd126e0c4444581cd07ba0bec3fe86c9077e221c372827d04fe077c4448885032a1afc1248817100e12f44f183e3098a208c47d84230c561c3a0e6c8831122222417b887f00aa220c4478889110214cc5448a05082a286c5d985b119061dac32384dd126e30bc6518b9f15ae222c5f88885153e0b4c63883150c7602d46028aad03990c564448bf115ae03a45d98c2f173e20ac237827107422bac0e489bd155a30140e6431191061d9c44441cd839a2c9424783ff07f61c1c18a41cd973e20ac56b82c308de09c41d088450a8a1b841358c1905560f4c0e6831685ef0024442416f911e16c46418aef0632080c1358a390e5205bc01642f189fe00b20b7cbf102dd0566442887f09a61dac02a88830ff211640d081ab14c6056406d880109021fdc34a42eb973e012422340fd9512220c5cf8b130fa603f44c7898285d32b5c5448aeb0f1e221c441891b120d0b96247833685bb281450d825d039102d64158ad708de2a2413883a115be220c10f8bb107a627240744055910a222402a889305ba2234175887f112202d428542dd85ba221444488830012224216ec889110a223416e805505ca222a16ec055111a221443f82f100aa22344458889110a21fc16e82e885e3220c178888885bb1634449889105ba03ac08d886b0db2243444342e990fe2234442888900aa222c44982eb0736224416e82f110d62204174838306de2402178c89305d6142c44842e985ca21fc4418459112613443b5889105ba21ac1dd82e1110e249c372845285cb224c448840d05b90b8607989ea85bb03ac17586bf05d605242bb833485972a544e68ad706462a5435e83d2822300742884055912604441658b9f11022224442888d10562b5c161846f10fe224420688f3162e1dac2698517180a2404229850b0f0e092434f86e3153e220c4f5817308b21754323868312f22b7c186805482230b2c4408889110a223443f82dd02fa224c0bd888709a2195c12b89111106044446f42dd859622044448885111a21fc16e42df8c7e21fa16ec2d31116147c020429d94362ecc594829c8597223444982dd110a0b2c44442dd9112221444182dd0012224216ec88d110a2224440889310d621fc26888830c8e0b74445887f10d62234440888905a6221216ec17b110e195c448813b072e0844177845e85a7224c4488acd05de1b3c30b827f04fa09243494049976626ec4c88048859721ac165421f95ae0b4a02ac8891122223444982ef0a16220c0048bf108b2191c1cb8ca309ba1dac6178bb3162e2d741c68aad0dc2015444186471126223444882ef1946320c4478c7310d6218443287a508be13842ce835705761ba440c821e80ab240455c875b0d3e283437185890ee627ac38d888715da1e8431d8af50d4e2a545e48ba716be0152169cb63042d056e448815b0a15096e081825a8597237c087889080df224c4358c731122328c206806f185e2b12161c46f03c10156641888f18e622345048054822b224c17788df05e204540a442b782fa05ec4d2429d95ae281443f87d3053a0fec216883f16410ace0ba87a685532ecc556429d95ae1f4c1ff801d0be228f414e42a3964a22ac1ff801d147a2a5214ec9c908fd0976502825d10fd09565198983167108a64db859e805b223c641802c843f2c94135421797620bdc4de42078cbe28da0fecb5715de2eb455f41ef889625620d9cc0d05c905be5fc8a4b181a07ba03acab1156606cc0b5816f00e9078e1258c7703b2095416f41d3897222920bac7870d960b820b9c33d04e1051e468814682cf1b7c23c40818dca1b6a00cc019010104fe60c82ab062d049e0fe82db059504264d48a0e805b2b0c2d8802c81ab139410b40b382ea0e92055c2a9035d01d614e82a3113901ce198817102cd00b643982dc8017224c005888d112200b44448009110622043c386cb0b9226d2037cc73043e2232016c00b111a00b4448815a80ab2fe41968c93192a0d8c059402d805a220c005888d00aa224c0398891005a220c0878889072e222c005888d07020dbc03a80d511021e1c273805507ae02ac03783d1084102ce1018a39181a08345258ac310f60cb40ec8c9506961f940d78665056501560168883001622344448055110e16dc44084e70f0e195c25c8b791122043c1c0839700ea203c4f78996815709e43aa407590d624e2037c88b111a081c037405580162234447805505d2224202ac8810f0e139c005888d111e00b4441888b11120e6c448810f07020cbc1b7880f06e605cc2878241048e21ac37288930eae074c2f3876d110e078c09f80750cc60224055402d91021e1c2738891021230bc005888d1116224c3208bf118e622241cb80b3056e0b0c43584af0812100c4098b1715da1b9437186df153e049c30f88e100aa05f42de86a11572037431885431766011c50d86db0e5a118c50386550a2626046028c830ed20c445178593006a08a44ca85d7141219443708203147221cc1a2810f005a328c16943458d1610c44ae8a4b1586326c0e8834b035e328c3c442c38166224444488811126002c44682ef0212222c55586e508a6) (ReplayFast.packedGroup 6 0x12144be80af143609744928af501ce2a544418a8b174e123c1e8898d0a9e02ec182813e832b21fc44187e109220b7a073c87f0ed6190c22c80e70327020c30f416f800e2d6c43f415f88aa142447d86f8822b001c43f888116b6221a041c87f0922020a05ac7d11105001e4448007112202d4206887f10d615cc44040b5910a2e7c0038891162e20ac56b846f02de25e45ae887f081a21ac443888b17662ab45f880b50812100c26e8901022a2c9460282c30a2e151437083dd0c762bb461788f31946015408783970a160dbc638815f151609c456f8af5152a2e9c5dd8b5717f2064c49186e508a622020c9c88f190616c41964191840e31c20b7c881112205bc003840d10d601020b7c885000e2244206887f10d62404350877b09ba02d40b7887f000e2244435840d12021a7c350877b111622044cb84530cb60cec372837f1246077c3ae416f911e22041cb8657132e12e4229821916f20d7c1bf415f891204cc09a818a82b327b435d860a824b1e4c24d85a0815b19f410640ab973e09c456f852706462e9c415846f07422d744e18aeb15ea2cfc024844717f2083416185170a8a167c05d8a4b0aa22ecc44380ad0496306460d82ab03b21cd4397843b129230141a584c3055e02aa08ac3dd178e2f241ff801d0d5203e435285028177301410140ad90ba28cc51c81e2800f001c08a80b50dde2222028c1a115d5001e44480510e5230145cf882b15ae0b0c2378891110a002454582710742211456f80ad13a615145768af5110e18ec08a80b5162e2a545d389c30b3e216c1bc8c71131a015465180bb00a21ca46028b9f140a20ac56b82c308de22444428009151609c41d0884515be02b44e9854515da2bd4443863b022a02d458b8a95174e270c2cf885b021e090c1cb8371070a0de46388321131a21fc4408533194601542fd83f51436105454f8b610952238c00381fd17f60c6409240bb97de123c4ae84ff005a2e446068bf913ae238c54f8526815b01444488885016a043c08a8243072e0de455a815f05ea21fc4408055111e214424586570cfe25f40a786fb032a288c1b5877880e323f43084051911202ec0ac888b17e221fc4408533110a28144158ad705862e7c4488115016a2c5c28b810f04860e5c1b88321131a0f7413c8c050bf60fd41778c71015a11bc54f807102e61ee416482db15be0e841638b5d143609742a287ff0dc22e9c247885b12ba13fc34e8b91181a2fe44eb890711c62a2c0d0813500a1049660680cf92ba2e441784071872e043c1ee81bf168a01c4067845d0f29033e0928121032102ee444888115d622440ac82ef18e20c1c18482f5016a045444583dd17e221fc2998ca315ae090c5c48885021e0e5c54f825d05ba2e7c4158ad7058611bc0678ac7108a3014442898d043e15143708aeb15ea015444384b90cae21fc268888f01760b4410c88a30326223c58b82bd02de096440c82230f99064e0c98b1702dd06563c387190ed612e426887a7036219ec4d5874b0d71064e4438819060a15b401f814500e223f45a2416f90b62e7c3ff848f12ba13fc0168b91181a01245fc413f92ba04fa07ec0fd1109056608a80b5110a057c444413f89fe2bbc0ac4115816a21fc3b58115110204fc4458713079904fe1ee86c90dca1c4c20e4115822a2ecc5cf8b17039a18ec0c98aed15ae28144448891110a0024545827115be2bd454a8ba710560b0c28b846f12f22d742a28aad045202d4440887f032a31c44c68ca300aa30bc602816f082a238a08ac8891766328c58b81cd0c76064c576882b15ae11bc4bc8b5d17e2222c60280b5022a31c444282c3173e145c2a286e100aa223c2d88c83185e04fc54a8af515be2a7c0b94193962e064c44280b5131a2b5c4158a9f02e62b7c12e83228327223c428888109721e1c32b889110fe13743b580b500aa22140878195032619fc1e686cb09160924350877b0c1a222445687790ade0e5c51f8ab506d61e9c29482891315064e43f80b511222204442819518e226344158ad705862e7c58b8517194601542378bf1180a2a7c067825d158e087c2a286e10325045644886cf04fa0454444420b955a04fc2a28228839b20ac56b82c3173e2c5c28b846f1122328c4408885153e05cc1d08b5d0a8a2bac56f8af5016a2634443888f10fe1dac02a88510f0e12e40298bf10dc230140ca8c7103260c8c54a852708962a2c22c87f90c8e073434a419585de193430b4193973e2fc4247888f0b62320c617826b18320aac4448bb3062d014e44384dd0ed60f3424580530ef62de20b0c13f094209aa09fcb9f091e04fc135415997f2116c01640fd82c2010c0aa40cf90fe22042998a1b140a2b7c01a8884817722043c3892e80a322440288193019e04cc55140b580aa224405a840d11061fe443f845910d61dac26e83bb0c8e1754440890108a61a8417186e3017502d644880b5032a17e4188888a816b2244188888910fe224444584dd032a0f7413c8929153e22142fd82f5159a31c45f8888f1106191c502876b126e082c6028881143614cc05a887f0ed6015444187f908b206840d3815914c6163406d87a0816b2bb45cf882b15ae0b0c2378a8904e20e84422863b0a4e02d42a286e101d20724461848f04062c5c5d98a8915ae03a431d8b9f00922afc5fc80fd181a1fcc1068a8705ed)) (q (ReplayFast.packedGroup 6 0x220203ec007111a21fc0028033126221ac1ee83c0806722240198c2f000e01f4446856505ea001444882fb111e1f6c388887f046a033c5f88c83061220ac4428a9f02e6266c0f086430d66328c49880a918e221ac5cf8397022e301409f8881173e223c05a897d190621fc3b580a9089608d4299819504ea0c14502882b110a2a7c0b9899b03c227d44228aed1436097406085d716b104fe43b827f0aee2ecc40b8045156a0dc434587f715662d2c40089f5025a21145458527162e1194307820a822f221c2db8851069a2202019c889000a001c03e888d0aca0bd444882fb111e1f6c388887f0e8e20dc11a80cf17e225f4442828d140a20ac54f81731336078432186b319462194430876b089621ac5cf839708ea221c57689f5108a30144408a1b04ba14bc29981950bae2cf413a8545060a1b8442d80c1174e123c0198c0d17f22d5c5d98bba81832214502882b153e05cc12e887f110214cc50d892515ea2c5c54a40b5910a06ac0d381ad169501f64428889000e001405a889100fa0bbc48b887f0ed6190c435850b11061164004888b0d9e09fc13e869304ca092418587fb02c901f6444800710fe2234321800511222214359886b036a223c48b876b072e01f4502882b110a2a7c0b9899b03c2001c002886b016a30bc0da888d111e16c4641887f18e2328c48b876b0c862e7c119823b08c224dc40c853d02a628744418a8b17e2164c4c680c1022e2b1c2a58b17108a1514602849d05c901f609f8885000a2244003887f0c8621ac0da888f0ed6245c03e824903260664440407d8dd2001405a8891061222144158a9f02e6266c0f0887f000e06d4446864310d630bc03e876b122e223c5cf815f103214f42118bf10cf6064c48e881711062a2c4c6852716862b1c4228183084e223c343867b05ea21fc4288a3f0bde15bc37d8aa107e21c5a0c1c4650a8a1b84446888f0b62320c6178b9f18e2328c5d98aad164a3014135413f8e061bb4124815f084619ec2da814f0f3204fc440407d911221fc446864311222214359888f12fa221c26b87e1122e1dac03e82f5115a1934381844f020901f644781bf03061ba45cf88870c0e20ac57581e7110a2a7c0b9899b12ee211443f888d111e25f426b87e1131a0a344288c711946224443288610c86108c29e867b032628fc03e868717e209242b787f90fde19bc54584db1542149c31486bb16862ecc2928b170a0a212c25c86e1143a0732082c3e3020906fe2308880830721fc44384d70b6e1dac446891710ca21840c1864302be0ac4306855f0b7215bc38886290bbe12fa0dac88d10fe001c498800510d6224417d83bf03be23c44438917036a1b940d841b5800e0014435888d10fe24c41ee86c8816b222400380b511222b34445800505de21ac0da84dd10fd06d6487888307020c7454c830a816b02d4444419988c2133a05ac88d10fe001c4988279000a21ac44880b50b2a223443f886b0486190c44286b3072e1bb4121887f111a190c44286b310d60e5c55a888108c2137444782f50b6a12142114193911a1acc1cb83e08307141c43f40b59112001c4468891000a21ac43f84dd016a2204447888710a2090c2db887f0c86195c44286b3072e0f843b58182816b1bbc424811d0169060e26c8b6c82cb29fc082c30d0a12108a077c87f000a21ac169888481cf0e041778b8d06e9033e446883d111a1b2c33f89fd119902be05d81be80fb223c428867b147e053c2b78950800b00144444077879e0fb41e1403398e2033c4464005800a001c03b887f006601f4019889106f2221203ec885120209244da407786aa220a019c00510fe01dc002888d0cfe001c41e887f0c861dd424f8033111e2244206893109ba0ac4057800710fe001424f87750c862244206888d12621374158864500fa1b44366857d03062a9446086330436196444040af8e1216044ea82f5125101de2b988808067224420686ee800b21fc057876b000e221448082490d421a7c0c9888d00662244442800510fe02bc0f189010492001c350869f0326223426e898d111606642d888f1190631c45d98ca310562a7c0b9899b03c230bc5f88b9f162e0a3428b80e71516149c5a18ac716ba1514370807716b6220203bc60f091e30140b040339106193c22c85670ff2020c3604005800e02bc442887f1122078c48082490d421a7c0c98c71111a328c4158a9f02e6266c0f08c2f17e22e7c58b864309ba2a9428b86b3102218cc03b80e711062a2c1e8898d09de149c5a18331158e2d742a286e1000a223c64185b10066001c43f8b5b110100ce307848f017628e443981d9069606bc3c48c9b1586292c602895c800b21fc26e888512021a7c32186a1154a18cc03b80e7110618bc40882490326223435988f3072e03bc1fb84a71102099c0da803302ca20b42428461132e041400288a30abe0cec21181c10b0d064e43f876b136a220c327845909ba064a0afc15f10fd078e0b78006839b2ecc5cf8a0510fe284c5d3848f177602ec14781bf94722fe401680ad149505be443887f16b6220209fc97d141a1bec55287e6822b0f3c1f78554815f22044428891081a328c43f811509a22e7c502882b153e05cc4cd81e102de27d44228aed0a66222c5668c71111a09e42ca888f072e090c5f88007162e190c1468b5d0d6615141f086e1180a) (ReplayFast.packedGroup 6 0x7e444e41e5909a0d0a0f1c091011a0622005c00b000902de0f28269016d076623783a11172125c46841d18896084a0e4c271129a2cb456b81c90a4d073e01d881a839b220c1c082868393002c54e41c3911a220c1db8038837f0f640f54097812e254a0ddc88b059e048a0b8c07903ba0f940c7416982e205a20cac2ef063905de0bb858281572c9459b80aa82a7223463880a9032903be067815301dd06660058884815702ac0568198836b2b0c43d80bb030a06bc06780ef19263254054898506b609520d6cbb3141106464ae8a4b1586033c0d7818501ce21cc51c89b9015504ce07381330321064e247899112ba2cdc5258c0d146615445b282630325066651c8a4b032b21cc56181938176033c0c8c1af030b1334435834a829f3034435814f0b6201ba0c1c851025105865cf815a8253220427381b0822b045444940d996f6058202bc88d0702036402b897a80f7023c0e1807a806b286c5448b7b0792286c4408b3f025200d20a3ca8913b2220c4ae813f1832306c15589910e6a0f4c0a3416982d210820bac3ff07f6057c2594173819e03bc0b28984829f30341068a4b0aa228cc1318b65029d05be54a891902c105b656180ce82cb0644639416193fe20244f389ba82bf0ffc00e8a3c80ab301402a413f92ba02b4394813e80ab01540568c0d0ced056e33385e280fb1ca403e41538cbe320c4c2414f819e039c0b6413f97e22cda09ac98501dd04ce64b80e881573014055412d846e08f40ba4125905605cc4424117910a26040f64105993a0742077cc9d044d03a664e855281cf326c0e840cf9936089a060cc79191102ee65181d8815f2e8c10140ab908e080a04fc6e10405020e5d1885a80fb211c42e407b8f9e216202acb5717f5014e29682b28093134c17040358392221200bc0170515001e0038a9f0b2624944428b630efa03a2003c035110900164448891000e00140be887f11260124441845900a6103443585d5176a12442c4809e80a7224c024805310fe13741778005110a0e5c108887f110611643b580070c86020c1d182c506ae101c306810480a70124446887f1106116400386430ed600cc04187e08093224c002817b009221ac0b780068093224c0248211000901264498885021e1edc4478007072e0f84002887f09ba1dac440819902f6045a016c8d51121001e002817d000e223c449817b00fa01ec350802d10d602d4440402d80f61a84444800500aa05f4003888f112622144488211005a26d4638810f131a01f46178b9f10562b5c2378a9f02e60e844678bb3155a0e5c56f817b15d62bd416188450a8a2c5c0c0817f194621fc46b83710f2a01140578a8b118e149c5d38229167e012417580ab00a6220205ac7d908a502be442810f072e221c4288add025a1bec3308155096e102a03dc889110a01540028007111e224c4488211005a26d4638898d00fa30bc5cf882b15ae11bc54f81730742233c5d98aad15be05ec5758af5058621142a28b170b62320c651887f120221ac0578889110a2244002805502fa001c4478893030200b4087817f10fe01f4480886b11ae1e54022839704222ad41b8817b110e214446c84dd0ed6116432389db0c4e264c0968133026a0f8c49b807b058219840c4879f084502be54588c70a4e2e9c1148b3f05d630140b040ab97e202ba016c07d185e2e7c4158ad708de221454f81730742001402a817d000e223c44988cf17662ab4448888904222b7c0bd8aeb15ea221c42882c3108a151458b818102fe21fc26e876b11062a2418884590c8e276c3fc862715ba149c5f8893705961b841518ba701762eec05586a105c6183425b802d11061fe422c876b023a073c1ab89d10e860aec211861b09ea1c7a016c02d169e214a016c891072e328c46b836d0f2a31c40228a39037600b43468a4b0dd22cdc05640ab91061fe432384590ed624044c983e30582108c234870e80fb0014448805502fa001c447889311120844442817b030221fc206807d0f5202ac3a8874b0e8a22040bd888709ba05f432b84b916f207c431984f10c2502ae444888511261e540228425081a0e5c0878ab51102221c42884dd0ed6195c25c8b79069a1f6427186fb0d360ad4092407d800e223c002805502fa224c0bd888710a221fc26e876b1106191c313893700fa1d4405f888080fb220c3fc84590ed6264c1f182c108460d344404007912600144488889042201f43db886b10fe22140be805502fe0604003815b18e226346178ad7140a20ac54f817315be05ec5758af5162e221c6518b9f1102286c38c82d104ba14cc05f80410a56271459f8a8b17e202ac024829d0f9101f643f800502fa0154442888911260604448821102f6221c46c84dd0ed6220c18886470c4e222c49b807d10d6099a03ec8830ff2191c22c889105f60e4c26e876b0d26117c31e827d060627442cd83571352082415d855d029e1ac43578423141a1d0c49e400791221dac0c2840d039e099409b8751111622441c882fd000e0ddc104891d11050016002889280671fe433a87b4800f09dc5264005800e0014019889105de01f444280b5111622240778880816b224443f83551112142c441407d91220bbc4358acd11160d5444180e715320c72019c88910fe001c002888d10d600cc3218891110a1acc1cb86ed0492090c03e86e5083a)))) (q (q (q (ReplayFast.packedGroup 6 0x186446889105de0c74034888d1122091c030888b0aee03ac4424069911a22443478061111609f413f826511090186002889103ae220c0048884808b10240fc83c68017002c4484017953e045c4418a8b002d00665758ad7006a074200bc885153e263406c400b9112090c00580170386103400280ed02f6011416782790cd20f7403c8929022a0fd4184830706ca0da447b8019135a049c2d78061110a046c132808500d606940d4816911a6010c12984a508410186002804501da002c206801702f624a418382790cd20f7438e819f0212099444240458016222c09b88848017002c445821f110900fe43d80c08017002c4424019800a077408f400b9112090c13c8005081a005c005839702f60f7403c8669022a24a41fa8309060e23dc0938371003207742d781f3081a005c0bd8929060e0c2413c866911120e5c0e180050d1601143ca8085031e069407f4019881a002c00b817b12520c24002830711ee02741ee888904f20b3c1f3806d007d005e2068887110a088c4458279032a22241048243072e005c44282231116103408e811b1136077c00c817d110e220432b81ce8033088c4458889081a2214121803707ba09e400282cf00f20a5c0ca81c312b604e452a8307013601a410780610032085200bc73d14f61bb455a888f111a0bd400b888315ba08940c18a0d0e7611f2111c885043f005c2398882813b2224004809c819b0e8406641c3800a005c44181c308e622120e8ca1b11022afc0e882e881df31cc44682a1057203bc05d404190d6010210dc10d084502661ee8920810b160c042841a80fb026403e4031891e00c2041cc050105084e199847e841b09bc1398281116a16ba105c887083e288c4af40bd83ae1eb43d789c112fd028e05e87188143028c05041b1911606c44484141800a05044464203980a25720b2ca4b09fe039209ac17b0d960dfc41a888a81cb320c447888d18e216c40b6409982f6272c0478bef07fe007404c40af93222cdc6068a3305b22d940c9887b02ca04d405d4083810602bc39480e483ff31cc446888f190a197c0b641fd97e2301404f41fb910e2bb445041f1929a065a0b0ca89110609c4293816083db260c33285f483cb22043ab878709721db405389090b961482038cb45031619b403841cf972e01920e1c88b00f20f7413c82cf0125065e58b8a948267065c12d40a792c613ec053410582f6226409d40e9944602fa060c0c1026604140b2829901d106ee5f880aa82db21cc0b64085800a026c042416d82da02ea0b0c94d02dd049e0ff81fb024d04160b0810481cf058407340bb82c202ea0a7c2d9029d014e02988828363070c00241af8f320d420ccc48d112504260848004832b06ec002418585f222520bbc1e5068d05860d7818482af2a7c442800b12dd053654f888500162b5c23d4139832a224a08fc40514dd019e04a80668227220452d8886821b220444384ad05ce17da049c11f052d019644084e70125015e44683d905de0194441811300ad042604d82ac80af001444181d700ad0286050818a81db0664002409d802e220a049c88711020d340d840879322058200bc0171109014e0eb810f0f4604e200bc893002e22341bc8888802f005c1218888802f021c00b88871126024c3a38109021a03b43a887530e7e103408780050cd6220438c82d10cae13dc0a6852b000a13dc449840d021e19ac447809d00a62e740ab856d06e20bd41cc892a829b222c0dd892904121ac417a8ab507320532043c017110e1c6404382431111021e0058093010e19fc00b8887112610343a381090ea21cfc087866b111e17a40ab8795084e05dc1cb888882ef2ad4358888108ea093c0f341579126103408781ed0dd9043620682bf0b0600dc4444109802e221c002824d02ae043204ec851149e0fe2043c893000a075c4458079059e09e404e81cf010e03b647681eb16a1024e00b8887000a002c0eb80930dca1b2c37187410e9e1b7c4458079059e220438c84750cae032c27c81cf013a222c449840d000a226c0ef808702fa0adc2ff865a810f224c44583dd00f210340eb8a55012a026c04340cb943e18cc1308a228127224c20680170126032c17d864d01d9032e049888f12fa22240028017110e224c44087190f0e032c32b8a8f09f21dec31940cb88ea011c428840d0016075c1218245072e032c350864d109e079a065c7610eda1d94445807912c209e41ee857f0dba042415e80cb11ed04261de8805084210b409440ed9126221c44087870cae12e43b08765111617e413c83dd02fa0422049c4e71101005e00b817b1125005e0028889048a220400b888f01da126200bc889048605dc00b888d01260faa0bbc005111209140bb401791260f7c2738787072e00141228243021e10341bc83dd11161b2c33f81fd002e2ad43b281f10b060dc41bb82f50f2a2b9c04d8085114612ec144843d099507f61cb8243021e036c55a853e831f026c0358583112505de00581d7112610340368a550f2a05da036c89300da0a0c04d8085031e067c2aa4093911a0bbc449408d812602340aa41f187be0f7445e830f0a6d07b61cb8888823f047c091416195ae05820f5c889112621ac00880150f2a1ea4442417589862a5201ec03d0de9058659b817502c1079e44388510b9a1d720e0c1c100e2221a061c0c303ea) (ReplayFast.packedGroup 6 0x46c4448397016603b40bd8027102e291c27483d9005e1db43ab844d064e02840024029805224cc44087870eaa2b6c1b940298156220c005803d1116122444882ef001a003c442811b11120e5c0598027102e291c274802f0eae113456d806911ad009e444889105de002c442811b001e00341cb80b3004e1b942298880804f2244177800d001e221408d83970166009c014802b0156220c048817d02f6221c05f88808123221401e8891072e222c076800500f20f640178091110a00f44488397000a222c0768079005e0bbc1ec80a503160c9c1b9409185260a5c04983290f56103c21080b101220552059c86b0e4102ae00280ed007a222c448888512c206fc4448817136900f60028885005e03b444882ef0156220c0878381039a1d943658889072e26d42268211017a00f2055c891110a0024444409b85de026a037cc0500dd027e56b888715da18ec0f8409d801622441bf832508a5026e17d80e4812b001400580ed03ae224409a8453110101be09f811112b9018e5b2887b02e602ea030c1a3013e0cc4247883f1529017e44885c910a61eda02bc24103d500b6435802c80a7220c416805280732ad447983da805f03b40178883111a2244177815d000a06fc0308057007203240d8888507122222017c891005e222c4448009110900be444802f11220024442402f805e139c440405180a22bb2017c02f123e018c0be817b110e017c435865b1101017e446889105de018c037806302fa05ec446889105de017c1ec8887135222041a684b9056e1e1c0178005123e01e40008205052a02542b788890422088418987150c1a03543b8406f80de2d4204ac891111e22241c8817f0302223417782110e420bb44588b5080df221435f888880c703b444683d91122017c002830100c201e440585550136002c076888d07b2224402f8b1710562b5c23781e1000a2e7c28b8301151209c41d08b5d0a8a15540ef813910d6018403c809510162fc46398c2f091e07f451c8063015a292c0ff8c05181a01bc60c8c1b0556199439a88fd06a6092c05d80cf1586320c49388870ada0514385870d1025026e5448271162e03b456b81fb03422bac54f816080c703b4446800506022a24030807907b202544058b9f162e00bc3238a0717e22b5c0ad806312ca026c5f88b9f003a2cdc5d9899081371e1451e8aeb157e286c3c7406387fe2cdc5d9899080bf002c372805f10d6114c440405f80be2224446889105de0214442405f84fe223444882ef000a03b403c806114ea256c4588889111a224417788d7110900be442805f111a2244017888d00c20014076807900be29d42bb86e51112224444682ef00161afc4358453110100be09c886b005e162c2c48a0d0016114c440402f81da01840028079111a202c44883d90aaa07d409c8403081221ac0c580db060221c43568a1f08ee221c0dc81bd033a22241cb80f9005e03b4030800500f22234405889107b215540fa81390812062c18d8123052a26bc0db809b14e500be0178005111a0b544d789a3016500be0178062813705a402188d280d3002c372886b08a6220202fcb17001603b40ab817d110a2e7c28b814d153e05ec57588870302223444882ef17e231cc56b8c2f11122ecc1088397136a0214544805f02f6221c0be886b017e220202fc6eb0d260e8c437820105da287c0828635180a0634034888f10c2219450e865316ba045c5bd8545155a253404382a302de30340fe80ad00d628e452587df00be03ba042c17f076a1afc2bb406995ae22e40ec8a3d13b205045444061911201840ed8085122e2214034817f0302223444882ef11ae04740828880812f2e7c0ad8bf100122222042c00503ae220c030817d02f6221c05f8880810302045f881ad03f902064488009111101a600281d700c205ec443888302fa21ac05f888080c3222400281d7110601844358069110201b6005809680d322040058c2f013601a44458bf117662e7c0028b1701da075c544806110d601b45ae8aad110e021459280ad149631cc446889113b22b5c23781e10a2e15140418a39180a303420481d503ba114c0408a9f1906027409e88d103f626440dd806f0f720d7204ec0ed000a22341ec8967066201ba04dc06917e22ecc002806110d62e7c07681d715122c5c56b809b013a002c00281d71106162c2c489971101027632584e71101026e4438085166e264413881fa810b002c0768005111a0f644b3889100c2102443581dd0109021e56b894d02de021a04bc4e708a603cc32586df11c1021610683ef06fe1122036c0ed15ae27642378271074101a600281d71122220c004888480c3002c076888d000a01a45f880611906223c6028b1703ae2a244ec8ad708de07845cf851711060f64617827107422d742a2809b010a324c64a80970fca1f8c1b089830cca1c1c0418b2512ba292c5d980af03f601b40ba409b973e0aa2042cbb300d22fc40308c83001600146028b9f03ae220c58b8c73185e01ac04281a3147221cc05d80cf1586292c4ae8b2505460ffc1fd870700d90216034888b111a001444882ef063a2c5c45a83d91832306c1558285052205ac03681ef152901b6446800511220bbc18e8069111609fc13e81d71512221435f817915d60722035c00b185e264445580ab02220642034c0051122075c44180091109)) (q (ReplayFast.packedGroup 6 0x3014081813304be068c0fb8211147201d41e0809b11a2033452540338f0e204c371872c8057240c12480f505360a942e24029801a195c00584e710d61ccc3bd8758804f224417d800911160f7444286bf0d922d441088200802700244458005001603b44b08891110a043c03c888109ce0f744448027000a003444084b90016195c44284e7111222441cb80ed03ae00244458961021e01e43c383dd000200bc428897d00261b9413f857708a6205c059842500720b440a182f50772288c2b680710bf9004e00688810972195c44284e7111208644488397000a002444583dd0026092407a829b02061872009c005001a220425c800b0cae139c4448009111603b403c83dd0dba00bc4be88510f0e00940118157173e145c3c18bb303ae258400f833107fe2fc4448800118e2053456b8c2f0b5a1d5c371813510d6015c1058aeb045a10940a48c05034628e404d8a4b12ba2c945568b5d074222e423880131669009e44782fb002e1b74013875710d600b436440279112223c10e889105f6003425c8657110a139c10c839704921dec342819b02ed005e442800b11220e5c004888b0dca09fc05984528027238406a400d82ae03b40a68979162e2d74280838d005e003444785b119062ecc0048c0517e200046388a9f15ae2e7c556806b03f6286c08b400d8012222c448888705f60fdc0bd809d1101002644488851122002444186cb001a1d9444084e70f0e017c447801305a21dec32b8851025a00a40138b9f1766002c0768ad7029a2214448800908e20e8454f8a8b14362dec441898d13fe085c5568157108a0e34017888109ce1d94365800d0f0e017c44785b1026e0e5c124804106e2320c00281d70e5230bc3458b17001e048400b83ff14ba26445f7807d180a064a014c34d0435004e0138b9f1766002c0768ad7029a2214448800908e20e8454f8a8b14362dec441898d13fe085c5568157108a0e340068137072e0924440804106e2139c3b286cb0f0e017c00281d70e5200046388c2f110e027c007899107fe004a013c027173e2ecc00580ed15ae05344428891001211c41d08a9f1516286c5bd8883131a27fc10b8aad02ae21141c6888109ce1d94365878700be00140eb8729000231c4617804704a611d45e38887013e2644009c08f0025009e5cf8bb3001603b456b814d110a2244004847107422a7c5458a1b16f6220c4c689ff042e2ab40ab8845071a003409b8397049222040208371070a0c7c27387650d961e1c02f800503ae1ca40008c71185e009c0238475110e2bb404f8163162e2cfc4c8807b0025009e005888109ce2214448800911061d94365800d0f0e017c4478137072e09240208371000a1354080800f0ce2221a009c07d04060592007c0ed03ae22140bd868b136620b2006c00b01ee2202000c0051112003401e889105de222c007886b0002004c0c0895a800300f4448800d111603b4007886b1136077c48b80ab11060bbc1ec8885005e0004372827d0aee021413281790d2603440758ac90492103c44780f10cf222044438657087e12e40f388430be6238406e81c0800300f4448800d1116003c435889b03be245c44283970156220c17783d9005e0ec40c286970d9e221c059881700020814181822102fa047414d888f035e220444383130972079c1a6860d0e2e03743b8400f801e139c440400f8156220c017800f0066009c0248880804f02ac44184590c8e055c5cf8b170a2e0034544803d11220bbc5f8888b001603b41ec814d153e221456b8c2f110e2bb44bc863b02f60bcc34886d901ae2d742bb8c05080610246418545022a08345d98aad01062c940a38a4b0aa2018c013827103f5009e0058885007a2244179800d11161b6464182ef0d2210242018c050156220c01787f9173e0e5c5f88207185e26440c981ed066201cc1ab8043004d003e58b80ed153e2b5c5038125005202ac441800f02fa02fc440400f801e003401e888b1122221408c8577001603b408e8a1f015601e444183d9005e278419489df0eae1a7c35080e9110100a64438aed03f603b4442803d11220bcc006888b0db2320c4478c05162e2b5c0a68a9f024a0e845ae8b9f17e2123c055888302ae145c2a2808105de1a4431d8881143600d455f8097001630bc0568a4b0aa202ac5448883007a2fc454f80ed15ae053c0318c1918360aac2b487350e5e10ec1e98212804f0474345400f8156220c442803d11220e5c44580ed00f200341ec800f004e002c01e8891001e0844055888b110610a43e08a1f0b16265c44040278aee205c0158b7700da2202007c885007a22441cb888b01da01e400680ab11060bbc1ec802f004e15dc0078015030205242048029111e01dc0158b77018a192c4f2837b135e2b6a015c89105de002c1ec802f06520c9c4ef844d0ead00a60058181084e02ac441889105de0f64442802f15ba25f430684930eae287c4ef832900b5009e01e888b01da01e40bf8a750156220c0368880801f00f4445800b00f20034055888307b200bc2bb841b05da081444789df15ba1d5c30680f311010036055888311220bbc0058885001a1094007811b11120e5c0138887016622040748231132d009e01e888b1122002c442888902360e5c013800d001e205c52384e90156220c177802f01661224014800b11220bbc006800f110a) (ReplayFast.packedGroup 6 0x760f484a2802b003432b800b01da139c12b80470026002444583dd11220004442804901d2032c43f827b03b627843ab888901322bf43b6839702460a5c053808900ce012c070811901160552008c00b1102139c3c3800d0972195c28e80470032059c38c8017002603b4004888b07ba2244442827d003a0024445827d11220c1c0088015001a0064440816709721e1c32b84e705a200bc00b8add10a20f7443583b114aa05f40868113069a1b8c506842311c21a1c09d8715105e1fe4015401d809203a412b80cb10fe09ec0ed882f0eae222404c876d104a277c07d8397014e019c063804d04bd006e448803311090066602800b185e0064155800917e22e7c001801b162e2a540768ad7029a2a7c50e811707422ec4247895d1496000463881570a2e15140188a39085632140a986e9176602ba00dc019055610ac00d8b9f190a000c0048bf1000231c40ab814d001630bc602801d02f62c5c5758a950a2e26845d8854500c2123c51c895d1496054c3748bb3015d0076004888b111e006444882fb013a055c5cf814d07ee2bac4d0884500062ec42a28c050556006c6428bf1162e2a54247878b001a002c0008c71005e30bc168833f004500665cf80091116002c076800500f2224444782fb190a005c0018013001a0f745f8800118e2055c0a68a9f110a2b5c617816b1102286c38c8787022e0e845d888450a8a301400f809d03be0fdc57580210ef60064006888f003e0024445888111220bec04e8c0502ae2e7c0768ad7029a2a7c50d8117074221140018bb10a8a00743c38657190a2fc40008c71005e1b9411f8b1701522a545d9802480331b2458b886b00522a54480806d0eda123c0408a070132062c0538a3912ca17c40988bb30b262a2400c808716761f4c220856900aa0a8401f40258f1601aa010c881001a195c004888b07ba1ccc0128064803f005c4478881180a055c5cf800b01da2b5c0a68a9f1436045c1d0884500062ec42a2800d0cae0b4438c801d190a00245f88891000231c4442802f185e05ec12b8b1715d621844328a95020e123c0408a3910e602ec0678ac3149602b44ae8889012e206401682fe803b139c4404017973e00d400b8883001603b400281d70012222c4b080791766000c56b814d08e20e845d88b9f155a055c280838d11122244442810f001a2fc40008c71185e0bec00e801f0cd621ac04a8b17152a0a8c4c881fd004e05f41d7803900422ecc4c8806e804328e452588890042139c440403991220bec4428397021e004c00680ed0012222c1ee842101721c040f181c51102034c0a584c503a500d60008c71001630bc004815701da2b5c0a684710742000c5d88501071a2fc401a848f03fa28e401c8bb3000603b456b814d08e20e845d88aad0076065c4c8403b80122fc44e5806e8073292c07240358006065a010c2ab004222140058891021e002444580ed12c20bec00f866b004e02140be840910d6075c0858079072e004c00683dd17e20004638802f185e00d414f82a70112301452c8189036a04bc642888103ca1a8405a40358012222c0058079001a0f740008c71005e27cc3ab86a111020b4405a833f190a05b2013c89108120df407681d70012222c03c801307ba2d1404c8067039610840e389af11d60a5a00fc00911162244108824706ce256a00ec00b11220bec44180ed03ae0024445896100f222141cb810f00260f74542805303321134108881700ce017413f881d13e604aa00bc00118e2002c617800902ae03b456b814d08e20e840018bb10a020e345d98b9f155a2fc400e8b2503fa28e4444888311220f445758005110a0e5c08780fd111625844c68a8b153e220450d8b7b032e2cfc4c88b37015a292c00f8017162e2afc3e98569004e00d46428062806b03c4006800911160f74448885106720adc2aa402780020392001c013001a002444583dd11222214580844b139a28f400280a30006220c029810f021600ec1be818711120e5c02c841704da02dc061804506fe0bec0c1888e804b1b9436440038016112c004802502ae053431d8aeb134214040138003180a32144e6802f0d7a21f441f866502be2fc40008c71185e2e7c2a281a3147221cc5d98aad164a25745258ac3019e039a001c003001a1b8c2258182800700bc4be802f001a2b7400984c30d0e214451e8003160613ac20f867b0c1a114423e883b128a1ad43b4871702b217b42f5886511dd00ce1cb88888057002444583dd0e5e0fa414b876d08f9009e00288910ff6004c4e68885005e1fe40294025829a18ec57589a1162e2d72011cbb30321007e04d889080272c5c0178023003e0d641ff8025001a00245f8888b000231c40ab814d153e002c0768ad7185e0cc4440801311062a245d98b9f0a2e1e0c01386e508a630140d18a39024a149c1d08b5d155a2c944ae8a4b01ca092c47a80bb15d6033c04381b2804f220427387870012222c0028079001a12e432b88851112086444883970026220c1ee80930dba00a4013888f0056002c44084e7000a003425c8657110a222410c8009111603b403c83dd0dba00bc3c38013110600a4013888f12fa2b74019809305ae00940118157173e145c3c187f911220e5c5d98a8913b2007c19883ff17e20004638814d153e2b5c6178a0d0e92109423e845111360824195829b00fe))) (q (q (ReplayFast.packedGroup 4 0x2202001c02f002e003400c8add0006002c076800911160f745f8800118e2055c0a68a9f15ae30bc6028a1b05a2045c1d08bb10a02004400a886b0042008c00680191102059c25c87870cae00bc00b8add0472007c1288a0d0039007e01780170ac600643ed800d0ada2244076800911160f74010885111020adc2aa801510d61b241e082f5086a0e6400f8019001a15b444084e70f0e12e432b851d008e214400b85ab073e05140d581a702a1007e2c388fd02ce12e432b84e70e32007c20085310dce21fc371807915fa23845a281db0b45007e017856310ca218400680ed0012222c1ee858711fa18243f8801e8047060c40c8a0d084a2d445d9838d0d92068c51c80e5149625745048b1715290086008800d003222040b3802f002e2b7442880ed0012222c1ee8891110a1b9413f81290036099411c85630ada1fe415b802111fa0e7c00e801e80430064006856d005e1f6c00b85631102139c3c384b90cae147402388510b0e05142d5868a803f0b345a280790009007644084e70f0e003425c86570a3a0b4438c800901da094420f8a2308ce245423584f3003900560058881002a1b942294015801a220432b801709ce1e1c25c851d0032059c004888b002a20bc0654015801a220432b801709ce00443c384b90a3a00640b380150e31) (ReplayFast.packedGroup 3 0x92401b837117a6003c0f9804f0f0a05c42078387011a005a003c00b0012222c00a86e5001a0014076845311ea223c009885110860ccc0018ad7083a281c50d800680332bac092894c802f038c06f4015800a002444580ed00f2000c54f802f15ae00543fc8017045608bc22880190012222c0768079001a0f74448817b0aaa06842218afd168a076c360401995d604944a64017800a002444580ed00f2000c009800d07ba224454f802f15ae04944a68aeb02f6248c2aa888f03be014456e8b45141a2a24293888113fe210c3834015800603b4004888b07ba224456b888308e22534575817b0aaa01445a2401189ce)) (q (ReplayFast.packedGroup 1 0x64440800b01da05ec44880091116005413f888504fa0994372801b000a0044009800d07ba000432b84b908a621ac47a888f1082222410c868b000e) (ReplayFast.packedGroup 0 0x1126000c0768a9f15ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008806000080040000000000000000000004010000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008806000080040000000000000000000004010000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008806000080040000000000000000000004010000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 76, 86, 174, 187, 205, 206, 215, 219, 234, 242] 0x4040008806000080040000000000000000000004010000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
