import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2e1748f5282bb26241fc8ad2829b2b440a6815d10f104fe56486e5027e1b8a183cad309460c1a16ec2dd15990c262e8859685ab2a0c16a42f78d761f7c389870a85532b2c25482a885e31c4c38b8ae685df3bec2318efc85db2b4443d8b9310f10ba67a781811ea10b9e35289e085cb0a6c52242dd94f60b56352876c857f237c15f42cd95a222cc508887c820f041c0b242c98a22144c56787c9058b1aec3db42bf91ba059215ec70316ee1c1215dc8b111662b9a159c2b315a10ac650a8a1d05622b5a15cc29b041d0ade5668a7b0ed90ad60c0850082b7056c3498ad68567214440c887a8563102c24242af95ae10cc21d804708be059a156ca65148d0aae56586a10e050aa60e38aca854f00245498a2914ea2aa2152c8a5171e22a214fcadb149a2e6c524429b933e26840b24297916a22bc0b442938c2e2b12148c61b15890a3e35089a10d010a36565870d16e61c1a145c1190236059a144c8a715a50a1e187831502cd0a0e7b78f7e840308046e442818402371a13ec2011b8909e61008dc284eb08046e0419d833a3372138c19d19b509be0ce8cd884db067466b426b833a33520dac1b5199d094e0da8ccc848f06d4665423f836a332211ec1b5198d07260e48cb084770724657422d839232b2115c1c9195508a60e48ca8844b002c650422383be312210ec1df188d086e0ef8c448433077c6214217817a309a0e6c1cd182d08560e68c1483b3076460441f783b2301a0d1cbf903ee068c5f5421383ee2f9a108c28d104e2b5a107ca7910722782106cacb0e1a2d74385420b868e058a104c69b0e15081e56984a305460c0a088c111158d08166ed8ddd040720ec1528ad2840336f40008dbe83ff070c56541e3983e30840edc5a915a9072e2de8acc839332940b78ca6836b330c66281a18d4e2b320cfccb3164632d20c9ccdf19c206260c4819315921afc565419d99a205cc66940c78bc6031c56741039922323c6318b1b18c903fe63c80ff18f5002e0058c8b18f231ec0cc800b038a077c64581031872312462d800b03be02f46458103191a31c46398c6318ca315c62381ff186d06666268b17189d040e63d8c79185e2c44618400b8402040c0ef8c4b038a30f40ed8c2d039a30740cf819d034206d40e4819900163df47bd8bac8017002c5dd419983322f220e4c1c917a506d60da8be0834306845f8419d833a30020cfc1cb181d040e0ef81c5017a07340ec8c5f18c231346278c49187230ec6178c311852305c60481030346067c5f48beb17ca2f640608bd682072fe45f98bf50206078a100c1df038a02f463a8c7718c631940fe8c5b189230ec0ffcc27183e2c2c61041fd98ca318c6268b15189d07de0fb8bd502d62f5a0fbc19f17b1078e3148ac683bf30fc0b88c40838b02f40ed8c2a817b077c0f181c50346067c5fd8bfd17ea2fa45f58be517b202f45eb41e383b2302a0efc1cd1831076e0ed81d9039630320edc1cd18350766601800318090736608816d1825072e0ce81c517fd06760d0819d17dd06860da81a117bd06d60e481b517a107260e481cb1ef63de45d541cb80162ee20e4c199178d07160ce81a317d906760d0819d17b906860da81a1179d06d60da81c51ef23ddc5d441c580162eda0dac1991789068e0ce819f17b506760d0819d179906860d081a31eee3dd45d341a380162ed20d0c1991785067e0ce8bcb033e06847b98f71174506860058bb0833f06645df419d833a067c7ba8f731749067e0058bb2833b2f040cccac11779002e55e8bae801300245a9800a830b00245a8800a830300245a7800a82ef00245a6800a82eb00245a3800a800f0024599800a800b001457b800682e7001457a800682e30014579800680070014578800680030004577800282df0004576800282db0004575800282d70004574800282d32b0c55f8ae282cf2b0455e8ae082cb2afc5618ade82c72af45608adc82bb212c003414d9092001a0a4c845000d051e4208006828b20440014143901e000a0a0c6b5000d04fe3588006827b1ab4003413b8d56001a09cc67d000504a633d8002824f1724003410b8b8e001a084c5c5000d041e2ca8002820b164c00141018b22000a077c58d000503ae2c4800681cb161c00340e18b0a001a06fc583000d03762c0800681b315fc00340d38afa001a068c5450005033e2a18002819b14f400140c98a76000a060c537000502f629a8002815f001c2998004814f001c2988004814b001c29680048147001c29580048143001c2948004813f000c2938000813b000c29280008137000c29180008133000c2908000812f000c28f8000812b000c28e8000811b002428c800a8117145c00440878a2a0022042c4ff0011020e27e800880ff13ec004407d897a002203cc4b9001101de25b800880eb0ffc004407385720012038c2b7000901be15a800480db0acc002406b85620012034c2ad0009019e155800480cb09d4000406384d60022030c1750009017e0b98004809305c4002404782de001201bc165000900c60518004805f0284002402d813e0012015c09d0009009e04c8004804b025c0024023812a0012010c0710009007e0368004803b01a4002401b80ce001200cc0630009005e002801d000d0056002801b000d004e0028019000d00460028017000d003e0028015000d00360028013000d) (ReplayFast.packedGroup 6 0x2b3a054c171015112263838aca890b1c3456544838eea2b32240c771159911f63b98acc88d71c2c5654001800220520c0c181151911964508ad288bf184c56244578c222b12229c615158911463da8ace889f1ec4567444d920e2b52153c97b054d09de00082768897024c56185be888f242456a444591062b4221ec88115a10a961528ad2887722ac569443991522b4a21ac8a515a510ce2198ad681f303e456240f181e22b12079c0f3158903de07b8ac485e70bcc568402982d600a2218c43b15ad10be2188ad6885b10dc56b442b886a2b5a214c43915ad06be0d78ac8884b06a456441a5834a2b22210c1ab159106b60d68ac8883f121456c427382de1a02003c00704e50bee17d8ad085f30be456842f585ea2b4220ec87915a1106e43d8ad0830b0614552441990fe2b42181c30315a510265248ada880f293456d440580122aa2201ca4515b510063db8ace87c7292c56d422d948e2b6a087c10f158d04360868ac6843705b42cb41d98c762b1a021c7af159d0106021804115a2157456440b3845a02cc64c8c9b1922323c081821b016632640818c8f1922326c3268ac718f631fc63481d9189a031c627421b958a048463c8c7f18d207640cccc4d0176313a059c3e3043631ec63c8199043631e420083e3016607646358c5104320eb40c9821503ee0f2c1098be315fa2f92200c21b18f20f8c5628c6518d202cc0ec419998c631a40cc81d8816731340598c4e87ff2b3c3d88b7b0f69069e0d38ac887f32b6c53d837c87eb345438c8d1687e7104c0b1411382262b1a104cacb0e2208221f6cad9168212121e5c3cb17ed086e10d8c82869b0d347a243e7869a3d0a1f1c21b1909064e0c98c22875b0eb461943e18306062c10543df8e0a2b2a1eec87d15a10f6e71883171c650f666b287831acd0f5e74089231d050f3638f81f502d200140b343a39b46067c6d043799c6222dc719435992562b9a131c76d1599097e3f487ae844b17b43d742178f861ec20fec4ab145e2b4a0f1c0590ade2b1a0efc297074605a20e4c19f0fc61f945658ac7095e015c0ff416182c22b343f18aca838b297452b8ae681eb2b1407c8afb01e906d652588cd15a9067e0cf81b504c61fb456541b58fe22b1a0cfcacf04be2b343fb8ac6833b16ec31b415b95961a941ac415982d6151a08bc15902b62b2207fc3791cd903f6566869d0efa1dc2065cac702222c3c08b40bd9c620c9c719400b833e0f340ce81b5039a33040e4821703c6002c05e81c503be32846478ca3189a07f407e8c4f189a32446478c1f1842032c2fd8ac481fb309c61d80ff189e31346488c8f185e30c407e861f158d03fe6248c37188e317463880ff190d078e0f18c57044a040c6364217844a040c10b8c711912002c65143cd831a33aa0cfccff19fa0f34676819f19dd0f360e68cbd04a609c411dc18d19d1073611d83cd043632240e6821718e50f3664f821b190631e463d8c9d19222c74647421b839a31bc63681fd03b3068c62941cd8346078c62c41a384360f341eb81cd03b20f2c0d143d7832630921e6c3ad18690f2e1e683cb158e2fcc2b78bf4879b2b4c1e683cb158e2fd42b68bf2879b2b2c5fa805d17e50f2e5f9805917e90f266d780071b610f0e6f480051bd50ee66fb83b91bee0b3c6fc43b995a20ee46fb82db1bf10ee656988571bf10ed61da8ac71d6e0ff475a43b59d6a057475b4375876a0dd456b8f19142e3c5a1dacad1076a0dd456b8f1714323c621dacac91e2e126c78c43759e2e0d6c78c434d869a3d041ba8f3e869b0d3456d42239ebe06147b0421d9ece00247b4421783c6317411183ad038a30e20f1c21d03c6064c10b41e3875a30da0c9cc1f03c62b140448c20831b337c0c68cdf03262b3c3628ce0831b2b24670818d15b10ece0408ad5129e2b121d8cacd0d4a1f8c3ba43af9aca08e46b343ad985e024c61843a9991e3244334866302d10ade7158e3f1c8238c47198e251686386a0e3cacd0d4a1f8c15b41c38a96184a01bcacb038600dc0e343a782d20e960b881668747207444143a18efe1df414b439f80020b1c13f8276871f3bec2358efc871b23542cf8596865b0cb445b8ad087172b541c58b9712150e2e4818ad482772b2c1ac813b0e0d0e26197832902cd0e1e7408e8312622b521c0c1f503490df656d8a45172e2932105c34304150dd626a836b86d62b5a1b7c6e5159106260c486c5159d0dae53184d915b50da652f8993149d0d9e3e682551591016e30c8ac480b3016c02c8aca86cb117c230816686c72304464816882132b1c31d81090c6d0d864828ad486bf3bec4fb8efc86bb24b4499816886b7124456c43598e062b2a02dc05b0ae22b4a1abc66b0cda2b9a1aac59f0c250d4e391872715cd0d465658ad3061e12a41548303038601a401b8166869f21640b2433f959e1f2419f434d9e7e3d045338ad4858b2b3c3e48a9d05890d2e56787e50f690d063e487b0867f2b3c35d85d30fd21ee2182c30515a50cf668d8d30822b0454563433b959e1aec3dc4339921a2b5216ecacd0fe616d416e43378d3e1db219ac47115c90cce344868082ef3cac0bb8f2c86633bec77e8a01140605a218dc117158d072e5398a770575024e04981cb158d0c5672a8e6886273b040ba8ec286173d2c18543118eee2b32187cad309520c12174c2e91ea9)) (q (ReplayFast.packedGroup 6 0x1e3c6b3435d9d020d7474141fb82ae10a2000c819000107e60fc81fb02c515c65698435171a0a222b7cd150e36345a22ecea90a2e3aaa108cdcb0422373222dc45d08b5037606e846a8a7b2d6421e4137959a1df429e41339922323c099813702cd1576139816482fb2b1c12e810c81d739e474740df81d6037c242405580aa05f22acc07915c9154e7718ef31e05116e22d8ae48aa3350c6ac441987ba2e2420c454b8a9e05922a4cacd0d321df424144e7958a25842ab8ac50b4e1f4422f436b89ce0daa2a3c8bd11762b9a188c311159915161088ad48a8707f425484648a832b4424a803f05e514fe0b2853102b114f634e8482884b2b242128b21035d14ee3658187008514e60218b7908a114de5658a2d02b514d6564849502ae14d40c581a68a6b2b2424a815704fe14bc0d345338a9a05621b3c367048a1142298c6c90d8e0592297c18302c514b636186c102c914ae2a78158816b2b1405a82588a530bd459b82f882df1b040b7441182d20a5c417843a83bf077c56843118b5e1dfc0edc31116ea11f20c8c19102fe2b240c483408353076c562403d9592074c01e81a887e710441f9417d806602dc0be80288a4f0a8413b452582a606b212ccac504a201ec0784249849209642284523959212640ab8521834a2ca40d3451f839e074c0b3451d84aa09141a5451b959200f40e9842082972b24128814b034d00d601a8195005114662f2821a8a2f258c56a42e185be0b840b14515933626740b2450f92a22b52108c21110462b42286ce911cea395c7304503959e1aec3e184008a032b3c36485f3008513fe11b821e89fb1234161841e89f73b7477844f99dba3bb213cced11d5a09e225fce871d3112f672e8e768977397473844b99c6e393225bc2051c4112ce7058e208773382c71343a387460ee2257cd6b1b0112b66b58d86865f0cbc6aa44ab9a7e3552250cd3f1ab509ae1358d30831b063468643cd99e634321e5c18d1a0d0f266798d0687870f0c25f8e9a878709d425e8e8884eb09d425d8e7284eb09d425c8e5e84eb08fc25b8e4e847f08541e48e38842b08141e18e22840b081410a823f04ea374a102c2051c1908561e58215096636621e5c3a7095e360a1d3c375095a35b21bac32f0956355a197c32f09423502197c26b079634ca135c23d04d6347211ec18d047a34220c6c229031a33d210bc191159e05fc0cb821715910ac61588ad886530cbc45c88bf06520e9a1a6c71b03da0f32141cacf0d921fa42f487ae84d32a842e14267953e288a129c26904cd068e0d1825283ef068c63f81f706ea325a114c1a304520a0c640417782ee0d32260c4c1069913de77c8f0889eb3bdc78444f39df23c1a278cef71e0d13be76b8ee889d73b5c77344e59d4a0a02271ce7f1d29138673e8e9489bf39fc74944db9cfa3a4a26cce551cd5135e7168e4289ab38bc72144d19c5a3912267ce2f1c8913361378e168403363410044cb9b1e0802264cd611aed131e6b18d78898b34e46a5400b801634a2138c00b1a4d094e63f82288347094c0d18c5484a73144635421d9eae087211dcf571eb502ce0598d10842702cc687400b8166002c68941cd842633da059c4c5047609c412980b3039a32fa262c21319f5130e1098cf8843b3d6410e42e99e9a0ba21a6cf3b06990f9e79b83e682ef3c540bb44c19e2605da1d6cf1107590ed678783ac85033acc140427d9d6209f2189ceaf06260ed475d431386263b1a25fce85097b39bc25dce5b0973392c25bce350793387c1e1c2051c1109be6ec826e84db375c13642479baa091a1dccdd1047d081613a83b90786373c1028dde87870f0c6f643b9877237ea100cd9f040108ae6ce822a8433366c10c43a39b2e085213ac4b304ea0f246ca83a31b490f261e48db2896735fc257cd69095b354c255cd3d094334bc1e5cd1904d7341411ec18d19e108a664a81f6831b0dd40c6826b047a32dc6498228831b0634671437598fa0a0e6288c6683272f940c9422397c6064a10ec283043a088c7b2421d843a3db2141c28306ea088c7b14375843a3daa0bbc1771e520dd478f417782ee3cca1d6c3ad1e4e0dd478e43ad82ee3cc2140c281076a3afa140c3131d9509f613e83b51d7909f61898ec884f309e41da8eb884f30c4c762426f84de09e41028de684f30f0c6fa426f8772380a136c26d04de08146f2426f878637ca136c3b91c01091e123826d040a378a136c3c31be1091e1dc8dfe847f08fc12382051bc1091e1e18dee847f0ee46fe4201840208fc1d18dac847f0f246dd422b850208ac1d18daa84570f246dc421984fa08641d18da884330f246db421584f208541d18da6842b0f246da4213842609bc0598cbb048d084e0c68ce683ef07dc136823f045632e20fbc18d19c9064e10c83ad032608540fb8213079512762ac80411589105620a899915ad0ff679081fd1e450e1e75583d31d5105760ae83fd158d06d626984e703690d667408e83070e0d6224dc16d0b36165a112cacf0fd208921c6cacf15320892199c16d071905be0b7833286d30da456d449382ea24a44c84355958a17641aa430982da0c221c2c51115b109960cf8264851f05bc147437f870a2c3c1bf4437958a18545b0829083572b5c0358073086d06a656481a9163e06aa004c7f9001228cc4c38aa885ef0bdc56544918f72) (ReplayFast.packedGroup 6 0xd462088ad2809f013c1a845df8c262b62280c25d0a0114962928ac88b7f09442df4053815a014a2ebc8510bbd162e2c58ada8b43175c56d45198b42146227ecadb14be264c52342d189fa2b6201ac2d10069106645c8389117e0ff2206c4750c090e7e20c8ad0854310341a182a1073d14e629c8ace8a5314a456843cd89860f32323ca6507c5191653e83e28c87087c320c157159118fe4108ad08c7b2b6c4668a790b1518ee750827c818f233456d40bb8176031c5624639958e044c5808114870f0e1c27546379c0e383a192c321064a2b922b6c23d04d60cf42be8d00806300c42b68aca8c6b2b1c0898b03063503d6562808101e918ce74586318bd63a7418943539a2a0d4c68b41e79a2a079c68b462d824a19345634629958a0a4c5aa805a8b0f1c542c34133802a004c6488c8f0266049456285c9158d189e3f28ac6864b38c41928e32864338cc718832106561896569837915a10b8e718837905c62b42196ce31168638ca192c32d064a2b4a25fc4bf04f1188e56383f700ae0452310cacf0d76187e3f1840088b72b6424a845a869f216c1a7445b883e170c3658aca886b2b4c4be856b08690b6e56787dd0f821142167c97d129e251a0d7cac9035e2bfc0d64221959e010c5b48400824304843318ac4826b0b6c1678ad310ae2b42098c45b026204d41b2402d844200b4113461d959a353c1ec8d591add13965628c6509c9186e2668d8909ae08ac18a826d09b6384c1c38e2909d638fc2788e53044639941748e790b5e3a3c1858ea107ce09f42a9c3b50bce154a2dec2b70b79074e01c81d303610b5616a8acc8b13236c2dc821a82c305840e44527891616220a4cd751a9e356206fc3dd0292037c0b4436994f20da220bc4170a4d18660fb857302d10cd66be82431af507ce77d8efd071e0cd20f7c1ef03e62b9230bc0ab015a058a302c47302ce280430246158bce3b8a309c4a909f91846068844e8c1f17cc2f881648c1b0434589810e8c171c641464341959e14b41a045ff813202543058ace860b015c18742a9959617fc027cad31596013c254830500420aa22d3c48f086506a63e285a708bd022604481a88c0f2b2424a86068287050c567460b8f8614b4227460980060e5c0b34607807e069a01dc03b01e5181600181688c07024c0e3460189522b4a2ffc05706a117f60c4841e86470c8c5724501959e067c29c420f945a083a083c107159d050e3f185008037007c00d8420820f1f8c28140258222009408640cf819e050c08345fb9c362b4c71d8e3d06f2381c25945f594f6100a0facac70232023c08941e39a2a345c0f681f502cd017608e811f15c900c602e81e315a500ae018802b043d0b9656d8a7b05c9139608182290b3631e2226c5e90d86159c29543fd82e605a219ccad5067211320e6c1171a062b2c5648cef0afa07346858d1e870f0e1c272427987fa0e1c13c4313870e0c4a261c11709850e8e10883a2840b045c1088193040a389a123c211048d09b6108826c899b08442664213822e084a262c117039906360c98117031902ce08b80b2842b045c1088193042912de0c98117042212da197c11703260cba1bac11703260dd213ac1930422045c13a423f8326045c108823f1c990f2e0c9811707950e9e0c98117074e3602135c117032609aa11ec117032608f2114c117032608a2081c1170326040a260c00b0989088e11184c082ef088c0bb43ad84460eb21dac223076913be1fe84ee89d70ff4275427d870e09f2140c3871d4e0a022f5c3fd1da5179e1fe8ed48bc717642ee816481f32b1408d803901f100760d3801d0359097e12f8ace8bbf20d400045db91a623540b245d794f6162e52f858a8ba32b1c058811280db0e4403681668b9f2b2401f82510a450ca671883291c650e666b282371acd0e461c8839915c9173656d8a7d0805172e5668a7b0d4a120a2e4cc910c9a323a0cccc4d189e06642eb8ac48b8f2b3c1a587e516f21eba2e2c193022e08f419e826b07ea340a07bc977128d03ce56280f3160e03da2e1cad9092a05fc20f45bf82ae00fc24c81b08b7b38745698e3f1c8216de1ed8e250b63381470745ad84463bd42c284f702ee0ed42c1c2e907ce0c2c2d7427190a221540b2400b822e09c42c18d0108ba16b400545838426002a22ec57d19d90ff656c8ecd082a3b3a08bccb3022e32d2111c3fd15b1064e22e8193093a088a22ecac908ba064c2c18ac50ab6088a22ecad1044601140c9421184222b521c3c38708ba2b422c8c591158916be7ae821c8b5b073405945a987ea33ba2d1cac90066123c2cec157034d14960e785248b3732440908c8e80a7014c2ccc03300510ce65b083388b2f2b4421e84450ab6164c0d343098b6a0c222cac83913d9164e50b835b15ad05261ee8149083516464b38ad4857b0af4565413d827a0f7a242cacb0e221a64242458f80be059a2c6cacb0e221a64106458b9326102229ec53d08890c7618e81668b13121c57245878e2205a22c2cf031e0a0bbc7758eee83cb34540f28d1683ef35943c58d6683470fd468183c88207068c08181f68b07088c02081928b03383c712457f9a2a1c8468b457d9a2a075c68b439d9d020e7474144259592059c28f8039084915ee76f8eee8af3024c13140dd9596056c35280dc8aef345438f8d168aeb34ec6a145739aca))) (q (q (ReplayFast.packedGroup 6 0x381c5688ad31c3a0f6c35f43e79c6238cc24b83e68ddb33bc5648acb1a0615f427745fb8d520cb42fd46279c4a1aba05cc0b90162189a05cc4110172010a1cdce811d060e4e1c9839b15c91a4e564803f0d251bae6c4822a8dd3150473383048dcf1f1422846e59a3e1562371cc63158a33bc564833d0ada15bc1d4434d869a345a357ce3b0d5116ae56d8a7b06f9126e2d5849a89df0f2419e4199820606641848c7a879f398473a41ef9d023a0c357839b072607ba125c6cd1df907561e283cf159213bc0ea824b035d1b8619e8d448dbf0cf425543fd9d023a0c1ce83fc8dbb384471243fd92660ff236bce7500fb38ec3548e6080ef01dc03e81ac8da718a400286188d5b345468b81e302e21ab234bcd450d2d1b4600283a88d2f353c30e8d590d2d08666c282188b0739e4271850d070e0be631d84f10c2a3bcc78183b50b0504be0978ae4853b0be45684277853a09da17cc2fb15fe0be2367c0bf01220432366c47308ea059a2c6cacb0fc61632244c489159502b67318e7500b2395a028c08f0c7100d602880ad00691a7612d8110896f1a7450189e2849b181412f4007849a001a13cc4b7042a09e4362c3db1c091afe259827883bf0f540ef42f395a20f4417946bd82822b5a306c60d158d1ae656d8a6504591ade24e80288a8f38c42a38e32886310c456b46b589b60e1a2d4cd010b522b2a359c94f08bd1ac62dc85e68b530f2c2d440d7875a160a06ac0d701a91abe1ce8167072f3a041cb8e828b530cf42d4856c81ab03540d346099d023a0c1ce860906b90c262cf83088d5b1c6c38f81688c5335941198d668ab705c40b4414182ae16ba09ec1410279016e314805b0ab6069a355c4b704f11a1674083931d0519364fd89ff15cd10ee569828916b610ea30dca0102d10f9e45c816886170f9c18545af86d6297c21944e59a5a1a120ccc19909c90c1618285ae8b8b1934182861a8adb34b40cc856c822f19340cc8d2d022d16b618285ac897334b40cc85c484f3193425c42059a5a066413c820489b3193426c43158c9a0c520c6c199031912de0cc8d2d096d0cbe0cc8d2d065d0dd60cc8d2d06e909d63268d2d033209e413a43cb83320f2a1d3c1991a5a0e9a11ec1990479040e0cc8102867b34b419e44c19a5a1302005cd2d001634e46a642e9860a0ba2185c30506151aa63268e508d4f34b469b45599a5a34d22a0c64d1ca5074612581d1035910b6216855900ff10cc03f842c847f2b441e88540842b34b43268199042a12e4347823e8b070c140bb85828d2f35c469d84aa84d734b40cc83cb067a11741354695845e2b92256c4ad04311a4e24c81a68d232b6c46886468d1f386c1968e1c860b2b347a38a851e9108de1828ad2846708dc1198166886310c4592842c8cf32b444b086788cdb3a2c336468d87a21a022a9ce8f0aa51a2e30a8ef28a5f217442f81648317062c29744af895e0e8a022c49d008a2b22344c82f05111a160cc83f51592078c099856c8d072d041e0468187e219fe05883c08cfb06645638c7b0b3608f233dc50b15b108a60cc822909c906666268c4f033202ec56345c9862638a22a9c63b0aa507ee56b848f03f508a611481030b9231ea33cc54d087919de02d82930c52011412a81a689df0f1427743fd872e24b41fe4019959200e400c81a48ceb010401f843c8ce72b3c3e283fe871338c41c48e328ce308646b78d848cdf38c420c8e328cdb18c476f45d5811e059a10cc2790431045e13c8116874709e41d1422b84f208aa265c2790995080613c8200842b09e410a44b784f212da11fc279047d0dee1db83bb06f50b3e2ea82ce87fb0ff40b34295852a09da014c0c300a200a230dc2791a920a046ae82010aea186a335cad908161996247841e8cc7155c564465f958a25842ab845e8b7b38ac2de42ad95b62344156465d95ae055423084288b5f398473d84e3070e13c411182e90b5e0c2c1f383b51e063bcc30a863b1d1e143432dc3d71cd915d66b9814907b215d232ccac700ae032a0efcad1052e077c2aa839e882b105456c45939a2a1c9468b44979c6222fc719440d892e164c568431d9df63bf4501840c817b38c471980bd063912262b187150911195e002816881f7020407d46558b662b321b1ce3106c638ca07acac5023203d2139c6a304e5194e1a484028927198424946518cbe199419842799b2609546c840b384f202cc3278d0a816702cc691464f9a2a345c6818b311a01193672483491c8d103677d840d1df914ce2ee85328c9703840b44649959e1f8c36580428c272b44246827f05e518162f285e902c917be569805707e20c0a0eac1d503a22b922f3c59f04350f4e67783cd1592347c690857d1a020f220f6c3d315a10546564815103da06b2275cacb0ad613aa143c5d30f75089e31880599d163a341eb8e6d09750126113802d00920a1a018c03100b22b1a277c3cf15c913ae56587f302b5131e6b282331acd114e3f280428787144456c4281898e353c6ae427d929a23444a3412788a6049c22f426f850209ba123c28109d5086610c82468427084c691427981663492137c5e709dd08462f38ee4832709f47438e9e822f09e41088193022e0f0a136c26d042209bc70c45eb84da3852189c26d1c2509f618985ea84af3a8c13e425584aa2b2412b87d51589104605d85ef158d) (ReplayFast.packedGroup 6 0x2b6478584a51656127c288847b0a0a3bac01e81d100ea35ec11083f906261f8c4c98e290dda3b6c03f842d02f6395c192868509b21ad427b417b959215f467783cd0dca350c6ac82b71c7e383c7188e33092e22e430c8d6f043212b46bd84ab02f61cbc12240758dd608ac6bd83351ade141c03a854089a3386c56984d709a238c471984971c5222e418986190b8b35bc115447f8f16195c11944778a162b6211fc23f0a162b6211fc385159a000c0a0860715922b6456d88d5078e0f94288823f158a0fe43e289a10536033c30843e595b22b6c2548ad307f2268413843c78a262b62195c4ab04521bb2127c8ef1d06395c26d86a70c9904ae6488c8f0256093a17dc3c50dd10a26081822918f61a8c63240038006142c56c424f82661c0409641d5895e1ccc38f40038c0e000c0dfc4a915b1000e70d8ad302822b6c4668e6d11a23a5c46a8acd03fa3cd40458ac90c0e15f46a78cef098a02cc56c8f0b094a2cac24f851108ee11fc23d85130a0a3bac6bd83f913260a6c56b8edb03aa181c56c84a515b60e14566814111a2144c1fc89931db62b5c46a829b134214446bd8eeb0a0a11ec23b8b2b1e16386c56988cd1cda3a5c4698f3501162b242be8d4f19de1314059800b06f2000c56983790c0e2b642528adb03fa2b340a088d10a260fe44c98edb15ae14446bd8eeb0a0a11ec23b849f16563c2c70d88cd1cda3a5c1a48f3501162b242be8d4f19de1314059824f0b9e38141288157084a07440d6842d037e0f1c1f28e571a061a0c68580b10dca2b1c21d85c480072b1463181a912c215340ab85e3045234ec0e883cd1a8e10b43728d5d05021a1472b85750dd609b426b831509b60e1c39a86ed09ee000c01e801d1c0a095439b85c483ab2b44703823f18c6055c114807f0a360f3437281d103aa10b41928e5705f61a1419585c51dfa0e944e1855f05111cde09383308e6b14c418844f789561a5c10c85eb1c5238fc3538e791d1e18ec30a85ad1de63b7c27b863104463a2c10e8e75061639841da86af1e0638941258e11073212ba21dcefd074a270c45a843a82832b34564871115b211dc28981408e2f0c4c38b4733875e04b20d4cac50bba06a20edc09303b62b32265ce751c22132a2ddc5bb08f91cc61e383e50d050a965698853159a0a92397c1bf0dd91cb656d8a990d2107f60fe8ad88cfb2b14632867c884b003c006801108490e161c28ace8e5338fc26c471f895e0f6414e432f853a0cbc38f472786f2381a38fc3d9095d091656482450e5118fe31f841a8c0f2b2c56687270fc628c438f8ad90c0e056c28585110a262b6c02183f911aa032414d460795b22b2c393871f0d921b1c2ed850b15b50b4e56482510c0d09de16982768e4f1c9c56c472b95a6386c1bc86be8e53055c0d647278a222b3a1a6c57307320d32392c0bd02e20d8a391cad112c21534176472195a638741ed86268d7b297c35e471f959a2b2456c871108ee144c0a0459d84a216722b0c3ef01621a0a299c5e30ce5050656d85a115ae29ec1fc83e3082a0502265ce2500f90e4e5638c7b099508ee54887c70801087611d821c849f093c56443518e3e0f7a069cad3116a15c4069843c849f3a04741839d072e0e4c1278525084904b60968c9085fb00fc17e43118ad214ca09ec13d09050a964be87e506222b4c14b83510ac20a9238ece8b04ad02b6056825683ef07dc1d4471b8bd638a2385c70b1595157656587e30d9215940ad44e58a621572265cd4f159a34ec6808cef18c608a41e48ac509962b2a1abcc9106ae323a265c4e50956132a385c53102ca15a43f1815a81572b1c055870a847f2b44165823e8d371a6c4f143618b3e0d8230ec61d043106a656289610a9a06a2265c4af03ee0e642658c91191e0ea409580050c511c6608183c88e2f38a4389ce3f0d4d1c462858ad88e1b38141e24227897a089a385c0910229160e38485828d6339ec74743c587721abc35483791c3a12ca14ecd3b1a9e0e8a03acad1078a0f0403a829c8d2b176435845419aca359c1d78694899733bc56484af074615cc1a6c34d1a2909b6265826c8403080413644cd89961332174c201099908ee174823a89b3150426c47098a82399a353c5411cc9084e10986a6816702cc353422b9b1608aa2accd210ab11c1e5428acc8b8b002c2e2405b80b62b12229c453159d1b9e2298ace849b093456746cf8d9e2b1a0e8c1d115911a8e3738ace8927256c249444d90aa11320b7c9970d4605ba056c0ad15a9154e73c85528e0b11b4237828a8e07253407b469d958e017434e8ae48ba32b1c02e85d085ab2b342dc87e305a9193673c82f8874f193477e4179851604420a5cac902f2052a1d1c3a707451c06237846d02cd092e1258efa85f30e1c74782f8835306a4562433d867a128237fc1ad15f210820e6c1cd0ab10f4e1e985588d5338f435446e78ba61f9437346fb833e100237cc28b0c711bde3f1822085fb0f4417e46f59596340c2be82148de732440958c8e88a7181422945198b6a1462097c81d115e10f2096cc8f025a04ba2f3c5e702c909a6134844a81c3299456d40d981c203641ef43a59df63bf4198847508e60e92378c3a904f119fe1f7867e8dc70844779466d860a39842868efb1dfa39d431d847514061854304866d0b5913966318cef0dc60cf400284e48ddf)) (q (ReplayFast.packedGroup 6 0x23341a385db019e1cc473683d501821a7420d808d03e6093a043c13506d6021c11b837706e20db40888e6d0e623a0412d81f305f101c656d8acd07f226844cf85e3158a183c19a850908f22b1c1f884111cae12347028ad10916121c2068e97078635ec785808b1db629ec02b8f3509520c340a0822f095e0f1403885db019e03041cf4071826a0dac0388efb1dfa11c423a831880e30c1477589d90156024c0e382630902067c0e481610cb211542248071063e0172055cac70c1a0454043819f04b601740988071090613a418f408387da10c4282833502f602ac048811b0106098423483ae863f08e415a4319958e0fc402b84870916142434e805d06320c7c2ea863884c32b1c3678261015508be11785408607142c1e3806b159908be18c822e845b1454116415f95b60a6c0af4085958e0444042828a846f047408f828b02aa10cc215846f0a4d021e563860d0c72096c08f811b05160554219842b0106149a042c303046d020e2378085010611b4145808702cd09ce14d8272875f119c145417d82fa11ea181c069060506860cf81a086e7020427f42878fca0a1a1a3c34911a21a0219ac34304ed0586563819f02c210ea191cad7078e142c0458acc845f35946b383af0c5208bc18f8322830b1f2c0c242fb8b0e1c3a130c26100b90ab62d08acc847f0cfc681423591ea23dc0ff406785ae019c28583c703ab10541fc8acc83832b6c54c82ac83332b6c532813482bf29e41be414991f22472043c081015101ae56d83f91342267c1e186050b8d019e03586c30a162b6c36085db03122de456683c701160b9456b85df15a208fc25483eb0a162b6c1e38acd00d60f0c36186c10bb60b940e08ac700ae019c63d818901162b5c2ef8e051af6353c09a8a651a76066426180b31a8e35741f28ced0346350c0a486eb0626130414082e90bfa108c77d8ad1090e0dac76d8a7b07f2142404386bb1a063c2c79a80b10b3606fc28085d90be2319474b815f0972395c77586970956086470785bd1c561a9c2678315060a0f14257823503a908fe5628961047d08d60f28628838317942e341b392c2155c176406b838231ec08184a9159a142c1e381b301162b5c56d83f907ca33b40d1813514ca34ec1b5899f134229ec56383f700ae019c6a78f35078635ec1938ac518ca166c05c84b90d2e12ac10c806b066a183c28085390d9e1f8c23b406b959a353c63d8103098602cc6a38d5d0aea0f0c6bd86eb0bd6002c140826d09522b5c1f28ced1e163b6c5638e971cae057c775806b095209fc16883470d1901ae702806b1c1e0c5471584ce80d72b346a78c7b0206130c0598d471aba15d46bd86eb0bd62b44702806b1c1e003c00984c70b7a092c25782fa80d72b346a78c7b0206130c0598d471aba15d46bd86eb1c0a0c4c5688ac70b360fdc02b8067051601ac11a8623033e1a944e2808f0442340c77e816718ca09ac0f2869709561c7c10c8e11078a16f43744347868e05ea0afc2a315ae2b1c1fb80570952276411a815f0cba118422c8487091613a4276805d0d3a188c1b98730864f1f242834235958e0fdc02b8067051601ac311819f0af107062858adb159a0f1c1fc89a1133e0f0c22941b38a162b6c56683c711aa29ec1e181b30f9213da0d9c5ab18f6040c2548acd0c0e142c56d83c711a20fac56383e519da068c6a784c3016635246ae857500160a041e18d7b0dd609b478588d507f20a6c4d0808b1db623347368e9706923cd42a28ac518ca02c42cd86810d1a1424282873109720f545688e051cae1a5c2a783130432383c2de8e2b0d4e133c73c831509c6185c775861100ca0c9c563859b016235ec02b8c7b07d605ec04886cf046a067c0d981c10b06100468a8d03078a1f0c14e4327870a107c176841d084608dc77d832711920ff42eb461195a218442f7461795a2015c1f584a90546081c308c14104e207fa2d5c50b15b6235456683c70a22171c2f4829b0b550a1e3e482868c0f142c1e3808b15ad175e74b838709e2088c10e830b076a3c0c77986150c763a3c73c86a71cad14f656d8644859f14bc16745078bc6113a0eec1dd02cd06164af818489ef2b6c227837d0bba0a6a268cadb0c8d12b631886d71d150be670785bd1c561a9c2678e7909b2138c17c449782fe19aa1b4cadb119a0da20c2ca9114b60612023c047043d11ee37d810c88ef05ec0df43358a8a019413f8ad1129a0cd221dc617037d0f960bf866483030604573417b832a05ea1c2c40d083d0cd65688303061a214c45b81ff8a7a2b420d0c1a10dfa07fa11acefb1dfa0e3c2388334846308d41188166866b2b1c02e8ae504b618d2192c1a308ba1b9215bc7dd0801091678583b481e309543e480f083470f3437281a30ab106763f2819c847f155c1aa41bf958e00dc0bc406b958e05e4033c06700d60c320bdc18f02c5050602b83f10bde22dc186407f8f8601fa09cc99f0bad04d61f18ba1045901fe2278b6b080101d621d8ad28007181c0df8acd0282000c23b83c700fe01d456b808b95b6264c1fc407f95b603442ed813907f101d65668607070a000c0a0847715b60f1c46a83e51c0e353c67784c5016608fc69d8d471aba2b242be8ad10b9e318c11483cd0dca15d46a18d5900160a0426684d1158a12640ab8e1b15a6233473683491e6a24fc74b81350116) (q (ReplayFast.packedGroup 6 0xaa63f18acc8217120c0858262836706cc568404f8a9e013a152c36b09a62b544688134839f02541a783c282b3280c34d415385522b4a09bc5b312422472086cacd054a1f9409b40f18afe156c098405d8e0a017201bcadb11a600da025c04b019503360e78153036100061388000808b23644bb885f07a6011456c8513128d011649c8044816b052c1944045819a0f4c05a8ad9107225dc4c9851115ae01140188567021a2b32066c8d90cf6173456640b595b202d42888ace816b0c94568885f15b21b0c56484950d922b2c0bf88d9019a20e44bb85430a160fb420a85cd159901161928ad107a6217c0ac8045159e2b64165850f107225dc0b5848d0c2614a417c8ad5145a253c5658ac5016a00a421c80f1107225dc53c88d91242195448e40f188320ecc5668acf089e067405880f0821b29e446c8043158e19ec29e83bf076e043448e88f515a90be65688465115a056418b82f887a717cc567851115b10c961928acf0a222b62192c85f153217cc1928ad487871b0c29543c1857a07f420f43af8ca2069a093c437024e192a1d3c02915910aae565856b145a0aaa0fac97d03e90b4656d85db0d71081e1688206853f08a414f43a3897215b4564406b95ae197459b806a874315cc56641b589a606d456d439582ca159429f42138426345405984c519de33b45978d1686b72b5c1ad8a2081772b1c05d85f6870b07fc2cb4273812e09ca0eec1dd159d0c9e1938ace86ef14cc56740d381a62b42117c22f15b1047e3e2811e82231f240884085869202121b8c4a5092d0db61f28ad880ff01fc567406b80d62b5a0cec19d158d0c463648310847708ec567436583fa12c216cca4915b50a3e363828e849f093c56c410d833e04320c2ca1b0309015616c8054868f1e3c23f413991a604e219ac8cf0d290cb62858ad88527004400681308297005c0098130816b2b14564814b016a058a02dc29304aa016a181c429060606b2192c8cb0e050c8e2908ac8863f1c34568425780b2095a14fc5a9053d0c662cf8340826b04d456d40d79dfe3cd406b430d90e60a5c4368126860b29842034303803a163a17cc04505e90b4616b8ad2856b2b4c16b82b4810f0e8404342b5895217ba158cac707e2015c01241ed83da0f4a157cadb1532236429e8b9f0b990ab656d8a7b0811081e56983eb040d0a9e56785d30ce50a8e0c386cb159d0a7e6808acb159233b41fa84ee83ef0cbc0fb84ae85332b6c53d829e84ef2b5c0b38285055d09ae03384af073204c2130ce8d0c61096e1a08ac4849f12a416185c284731b2c20f423782fe14ec565422f89520f92116c7e7054d08965678531044907d6429827c83db130c5658d031a160c920f2cd43159a357c2ba41e39592123c0ab851f02fe039a0efc96303d9077629886f683ab0d2405883d10109072626e81fa838b144c285837c80a32b1c08c8050837f35441d141a7874e3bea073c6ff1591038e07180e7034d068e20a840f081106865638c7b0b360f2a0c0cac512c20d520becad708160d940fd4161894a0ac20a2ce050e5501c656285a500e105061ea85908263345468b81e315920fd456581e503b90436049862f0219047e12a87c90c85047656d85f482232b2412a8157034d03fe2ce8ac881fb2b2412885a281572b4c41c898308c902362478ad8810f07140c0408591a20fbc341406798ca2b145638c7b0b360a72014c2d70051013e5688a150c7d00a61e3850b03aa142c56d80290f860f1c0cc88d311aa14b4042850b15b600a41e3819911a20fac033834904ee2354469852d0f860c8c25484110782144403f8401158e067c02b86cf004a05f40bd8acd012606841fc8a7b020e03f44d084f70902177c20f804f019e2b143bf840d03bd0216288844e810714b403f4071958a25842ab845680d70554230842a806f2b6c52f822c8053142c56d8323078e12a4038806b00522de40c486c30d761b042ed85050a1207542fe82d1081a121c568808300ce0f1c191850b03aa0cd456d8ac70a020fc402b86cf095200dc058860d010a06fc566865901260174156813505ca1374236821b085623ec47e814f05da1adc0b14083958a197c2ab89610b3e14b440c841b028a020a014c071078e021c1e3850b15b601c40358ac70a020fc402b86cf1a76130463d8103098602cc6a382811e6a0c8c03384a90a0a02c42cd860d03ea2b346a786590126357408e811f0236092c53d808b07f2071c76d84151342267c68183351e160f0c685817b1af614e41938509064a0b4402781bf07da068463285751c0a0cb414c84870a4e120413584cd0dd6150426e846d04720e5434b84ab062610ac15a8219095e135472b814f09d203fc707831502c63bac2de8029093a2b4470284a9070a05041e285831d2e214c1cf4087958a1f24288844e81070fe4566406b8a160f1c0358acc80e3142c1e381d506062b1c1f880570a162b6c19183c700ce12a4566808b07f226844cf85e3158a020c2858adb078e2b341fc83c31af634ec1818c7b0206130c0598d471a9e3574254832307ca33b40d185750dd626844cf85e318ca2b1c562859b09721a5c10c85eb09820a0413684ab0c1e3a5c785808b1db60fc402b84111e6a019c206848d090e122c7028e0f0b7a38ac26784d91cae1424353807105460a6477580871d2e2b1c1f880570692) (ReplayFast.packedGroup 6 0x39b473c84e1070e395c3368ad4858f353c5668e1b15a6058c3578449065d09fe163827e85e7386c569871b0a2906660cc8ad484ff00fc24c827f05e506661a283490331146656380b10a4111de46a851882c7384471284768123058c04885d08b7b1c9c35542b78f7a0ada2ddc0a10d7d11166b384451ac9005e00b80150179028605080a306c502be05380af06c50036006800f0179145638987270af1121e28a84868b6f2b64252840b062116ce56d8a7b060916ae32b81308b53381418f83b9098516960a284ba8b471b8412d83cb19de340c3e186208acb15942ad459d88de39822cbcd0b09d5164612d845d0dc1163e1e3851108a1163622486ae8b0f1abc26140f78bc22a6407b415395a60b5c0a9453b8e3614ea2c1c57f075115e670785068aeb1b8419e410f958e023c316810e8a0f1204283456d95b6176c0cc456591aa06622adc29b07f115667038ad118f6031456385070e26383c224850384b61872182cadb13260c12091cac7011e048c1f4810e81ef236407b40b586e212bc7038ad10d7e02d410a41c3812e02640e1437586ea022a153c2a70fd231942818cef045115061ba837c82d7142c0b5453f8ca20cc433381a68a771c4c2db84d8855334ec276405980b218c20cdca5507c5065623b831e82d72b6c56a88d1033606545678acb153206240b582a9008617c41728acc8a670f5c7368e748a5f180c08a452b882234ec0f243cd9c1e0f32294c25102ae123c293c17f03a5148656383ef0df10f9e35d858c85cf0f2436f84af1c362b4c35f8449042903de4aa80f6854738441dc419794f60b9a02cc05915a9011e0308046831306240cb8ac905462b2a19dc33b159d0e26564848f003900f6564817f092a00f21b1c36307ce2b441ed8ad2817b02f41c486248a271ca427f84aa887708a421d8cee89833404260450f81e21b7a283c71309b213fe3478e2486c32b5446a836087032b24247838089ef026c04e832680972b1c08d804a82231f24564848f022108be20a8993045d0cb656a850b0a2612a41968ad7062210541fc8acc865b022c56642638a222b620acc9e302b2186a077c0ef04c508a611486e50ab2193c1e442b193260cb456d4153958e0fc45638ad315960ac40a944ef895e04c436f44ed867a137410c44eb8dca117406244e98dbe11741b8404f809e2b4219dc7c906750e9e56c824f074d070e2f187c90385138e1e486de89bb353c36f4263959a1f8c13143dd95a2155c4aa83dc88572b3c2f6834a885310a459b842a818b031437285590c9e1c62260c4d31a16156421d8cef0e3111e612d86e119de0fd423c8cec8873130421c44d580160e8c140841109a90636269818c89b3390435344c39c821c22255ce4109b1128671f8708883f17ac20f44818bd638aa189c313083d0f361898e2a845735c411542199ae20862109c2131a8d02ce0598d46874702cc6a4400b8166002a1cac3a309410dc61d184aa84b70e8c6a2422984520f32081c2290985031608183cc813f031412d4001813e000218bc605072907be0f78ace841f268410742f9891a0be2188c48115b10c2618b8ad8860b0c1456d4037813a00da0e7c097039d0b6646a830885130dc456c420190aa0c4207bc85301ed07be2ee85fe83db35ec6818213159a353c0f78289040207b416c42ad8bb60ab221cc281087113563758200887310e410042d985b21baa269c103098510465668d4f07b20eca139c09b0d821a1c13942d99a9235742ba41ef9a9e2b3400584c905020f6469d8d4683d70dac26982d883d307bc0f481eb07350dd62858ad885572b2c3638acb0fd20aaa12dcacf0162104412d41bf86ea06fa0a2c14515a1133e28883c70441118e2318594841f1a8410744b983fa28b42408aca837f1c7c0df44b38a162b6217ccad1081a123c33182ec83ff07fc17c44b189220c0a02cc4bd00b112765658a2d0e15125e09c8164892301bc219448b8a160f1c0cc441988322b2a243cadb119a29f416c41f58bda2a640fa42438486104424842fb814a02843f186a505f51206247817f07d911fe5698ad106f2386c70283131c5238fc26c8e6d1c1e389435783c70b0511ee56785d30b8d11e62be8aca88ef1c842fd86ae862f129418b44718d960fb2237c6af0d521a3c2594461895e116614985930da5115e567833f00522b2a0e0cadb03822e84396445585362b6a224cc91191e04cc090866e888f2b1c1f78112888b1e2c566438b95b62334268422f845e2b5a187ca7d0b750ad656a838b088e151435e41198a222b3a07dc11901f501a656982b505ae0fc402b8069061d0dfe1c1837f01261c1c131443b959634041fa83d48873079437543d3958a17841e9442795b22d2c127442394be0c8c56b429f853e12aa20fc4cf09aa1a3c714441d95a615ac51686c70a622b4c4be88350a5e119220cca2d09d50f2611483c8825f04bc56844078846109c07343e595b2125420f43d59a161b921e9c6b315890f0e35d86cb0cd62b220f8c5130a22010a036c1f100d90ece6ae8d72869f1bcc369432595a6386c1bc862685f71aec17d42878a5a0a1a078c59301e10c8e56481570d250a561b584d3026909ee33b805b15a1076613d829482130594138831081cb04240ec80e502d1020e0418ace862f102c1f6419d958e260c0ce42f9959219d4222840d0645))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc052c1f7014a12ca0d9cad1104228540d940d79e06035a08ec9930239002653b8008868b3b841a240b5842a15bc05a40a182c61abc25780a1015e18621cfc34504220e7a26ace1b15a616f410a43a987520dc20cbc835053628b40cb441188220b1a264c6bb0fc6133a15ccacd0d4a28b415c43518de618a216acacb0ac60d4215cc2d5057112ce69d84af069e06fa250cd4f1ab22b34338834d09d910ee081843a865f2b6c53e88cd07c5035e19780d68107395c041449794f6150223fcac707de014223bc163042d0ebe7028e6d15a6085c707844d0a26143418583ae872b088c1ca43d587aa08a2226c4a1089a13fa22ec7290a2611361bc86368857137c35883af848e0eba1cfc223073d0e561ca821c87ab11741ea44299cea028403e418d818a11740c6420f95b201fc56683c70a16083c56a44258aa60b1a20dc4f5065e0bbc77544118c660ed476f8584865b3b7c19644019c362b4c26b872706250f9e1858e75070e0b441d7c4f10c76088c345839f843a3c0c1cac3b5058d064e745819286b313e47804211842213ca1a2c2111de90cbe30a84f2865b185477a43259cf63a42185ce7909c10b4673c8e908017002c264428180160a02111cf35044505de79a8176858f3cd418542b795322b6a086c10d159d0a9e2ad8ada85330cbc56c4001813a0002139c3e71595070e0e18ac484bf10a456b424984920e5201bc099006d073e2f981ce84b714ec17942498452096a0c6c18d0dc9050618a84de809f05041e8804e842f2b447028558841f2b6c53e838a83df17b43f2853883db386c5698e0715a20b9c2bf80b483b7083c0844199875e198429f407f80fe144456c416195ae055c1528432824b2b1c047812502250436298825e810f0754245407f80fe2b52041ce0515a22b4c70d83790e2d01fe0ed8acd0a322b641e3850b010e11dc2e3807f010617a4360899f05a1021e0438ad90a320b1c56381d50915021e1e38acd06ea2b340ed8ad915a214640cc81db15b200a45698ad106f20f1c566810703da386c26b8e051af607bc67684c518f603141d184110dd6172439482c7158e166c0868ad708163b6c28c81850a163cd453287c3094a39b45a08087081a28440b085fd1e16085c15b84010fce04d41ac88d111a6136c74b83871cae1c4c73c8e8f0c7618542d68edf0c623a2c73a82731cc2178c1928c650a06383a043cac7058e02c40ed8ad900522b4c56883c7159a043428c81850a161f0c53d848b0aca0fe404286c30a9e21544e38517056e100420d839f059a1f9c47788b1010d07be56c8ad7091e04340bf830883b72b3456c81db15ae0f1c28585b283b72b242db810c833309cc23b802915a6113424b410d959a146456c83c70a16066408682730b8e17a42b68ad4821b0b1c08683c715b2142c56685b30b9e2b5a086cacd078e066428c8ad90a16043413985c70bd215b456a410d95aa35ec56683d91a9e0f1c0cc86a318ca040c00584c91c0a0ba428c82a707461044375831315b22b240bf857d19de04345a08e9715a2142c2d98edb15ae3cd453d8eeb058e122c0e285651e16234c20a89a1045e17a414186e706da092468180d103fa10941e480750dc2187423f410d95b214645668a7b03322b4408683c70a1610ac0ed84150eb60a620edc519159a0f1c56c850b033210ac3f2838d16f22b242d9831115ad04360fe84a9021906661e38acd15b2146428582c7158e076c259819883b735ec63d84d3159a0f1c19681071a06342c27583a308221bac0f682c7158e166c56c85190a1616cc76d8ad71e6a3bac702831303b60f1c566851915b2142c53d869115a9076e74b81db1e162b54014856508fe07bc1a2861c896729ec3488ad4868b31940d08590865b0f1c5668ad90a1616cc56b82c70b9e0cb20ccc2cb068a0662196cd7b18f6134c67780c50746104437584d5159215f41638ac70b360f1c5668ad90a32142c2d98edb15ae3cd453d8eeb1c0a0c4c1968519159a29ec1e38ad90a161a4456a432d9d2e076c56a848b038a3c2c19688d3134211fc30e85a30966178c632451995b2142c56d450f98ca068218ec50f095d076e56383ef016201445668efb1dfa092c18e847308ea012c3bf8519033e076a2acce0f064909263f28248854f0a9c0e644e7837e058a259c0c504b61b8463287190ce6340a1bbc19f0fce0aec0a9432f891a0c22163cacd078e2b641638ad70a1616ca163c3c70bae2b1416385dd09662b542b28acc858f0b1c5628ad906ee2b4419784e715a90dde24683c703220c22197c2c70b6e2b22163c3c715aa2b143e282c70ba60d2c56642c7858e2b5c1ba8acc858f175c56282c703de2b3433d8564858f35ec2f08e0718c6040c0058cef04520e8c14082e9159215f463d8ac70bae16ac56c85df05963bac74b8ac5159a104453d83750dd61504785867b1db60c4c4d0899f045e3cd41bb8ad31c36340c2e483c91cae1b8418a85590c3a0cbc7078e25058d178656a8acd0352175c38885648bbf177c56645c384e2170a2efcad515a2175c0d48711078e15922ebcad90a162b6a2e1c5c315a516ae2d581c115a916ae2858ad88b2715fc2c985aa8a1b39b428684ff1cf1175673684e11cf2395c2bc44ff894213fc26145d1992219a46474521895e14822e1c2970d1205a2290c5470d7d0d161e8867e865f) (ReplayFast.packedGroup 6 0x3be5698001159203bc56c802915a903be1318ace8003000456d850b15b103667368eeb1db6036456b400181de2b140008acb159a066e1e38ad90506142c56a82d9054d03be2888ad881b31434730863b01b20f9a000c00115b101de0358276805f02cc1404001805e2b4456b800115962b14161848d033601dc20584a30472047c56640778a0a142456a8ac7000206b41fb8e6d1dd6318c0818d3b016610ec0f28281005e381c26685111af61bac189819b078e2b4456b848d0586142c63d83db1db62b2c5628acd1a9e01dc3f183f9023e0b247078f0b082a267c4d081890d9208e45648cef0726120428985e30bb60a54001815706ce0ee42ea83ff050a05cc72b801d06061abc26c862903d200ac2868247015a03bc3778e9706020efc29741ad958a2b2c0cd8ad502b22b320cdc511159d00be56c802f0a162b6a077cedb15ae340456580eb0c761a2c27a80ef04463b7c10e8633058e39d41da8e611e06065477d8efd071e04ac50084730d5a08120b9c2550f9206b20acc50b078e047c19a86c902bd047e3f184ce82133b6c56b86b1097a18ec319868b1dbe03be27a85850729036673a805b8d163bec77e84f508ea280c111860908220872017c109159e0f1c56b800115962b1456687e3058a2b641108ac903120b5c0cd8109159e2b2c56687e3158a0f1c11086c915b2142c01782dd054e2b52017c109159e0f1c5668acb158a2b6428587e304421b2436381c7035e39b43528a7b02160ec477585050a12000416b8c63020634ec059843b03ca35ec3758439058a048420f8ad71592123c0ab81891e163b6c563839307e23844240851315aa25842ed83f9054e0a5409a84150bb203bc2d7823903f611441b3805b00de07f41c483030466036408f833102b2395c017817304063a5c1dd837e835f0afc2dc82e48337128c335417395923844283830b07ce0e1c73084f1063e088c0d7821d03d2109200fc01f0349053670780eb1c4a18ec35783cf033502f663d80bd158d04262888ad88137026c17240779a76318c21d8d431a9e356403b8acc817b029469d8c63158a1afc05e80af02e6131c3784077843201dc08440bd9a761afc00b800d017a18a40a641099a020424565419b89be18cc1c3839e829b04cc10a40b59a760e741cb80b509dd048669d843b1a8634045658ac919de0f2425040dd8e52144c1ed85b0814b34ec63183c90dbe029456240b5888a131c304400180022b6c2858ad880ef34ec631843b1a86353c6ac8d0115960d8c56240099c362b4c37585c90a2a1c4c33884450651000656c850b158a2b2c5698449159a01dc568800915aa0cd410080b5000101c626e822a80032b4c03b8ac515961124566800915aa0cd43f1807115a601dc5688ac515961124566800915aa2b64000407195922b2c568820105360532000cad7091e0cd401b840b14fa23344b08201041200040f5869f03f628b423140378402065c0ed400995b2142c5698449159a00245648ad500ee00dc56287c915a225842ab835504e62b2c35d82010fc61a9409c82a70536083427287ad024e1b6440e82ec806f11245658acd0fc6002456486bb158a1f245698ad500ee090c56889610aae0d541398201067e2b1c1f78a2d0d4a14dc06e81390536083401884e50a5e1b64176881d02d204840384009958a2b545658449159a1f8c56c8511078e00dc565844915a62b1403b8ad104022b5456c8acd0fc6133c36385db0d960f1c288896115ae055c14785d305b20434004834b05b60d9c13888190f9e0e1415d81cb03350a3e56c8ad7158a2b54224807715a62b2c5688201159a1f8c26786c70bb62d041e382f108160a3c1e142f180ee38145698ad106f2386c63181031a7602cc21d81e50502133426b8ac508922b5456c85111af61bac2e487291596350c6808acd099233bc1e484a10baa3b6c10b8e0f0a1a091c1e38f0b072605140568e5680ef2b3403b8a7d15962b1456a8449066a1f8c56c84cf038a1b2414d40b594be121a03bcad90a162b545668077078e0dd203bcacb15a628b45628ad508922b3403b82d90aba0f1c153407795962b645628449159a01dc2648ac880ef2b642888ac515aa112456b81571a9e31ec5638edb159a29ec7368ad915a60b2c56587e31e16386c69d8c630876350c08180b303ca34046bd84390dd610041e384c90a0a142426781c519de0e4c36586c70d9210544cf83c907ca176c2f184a100060a3c14a8e570b1e0d9c38d845d05e638440b1828503f604441c480770616143431482eb0256091c05a80ac82132b2467683f509c500060848833000102b67368e611cea3bac76d8ad7015a12ec34584f50446087416383b51e06161477d8efd1dbe11d4501860903250ad628883c7064d0a3e56b8443052a07ea104c8cd082a26844cf829b0bc605962cf8333122a0ad20a6cad10aae06144b08acb0402233435d8a2d14f2082409c815f091210240b28a9514aa1a84147846b0b2a0bdc36c82f1029a0aec4b9849302d100de01b84fd04422354298447788ee398215ecacb145a1a9415e42cf91a20b3a224c44915b10e7e76f839e86c70d8c25044498a222b3a1b1c3cb0ce20d3e2e8834e85cf386c1738ad2816b381c70d8ad31a0202d456542e782c61abc22481be83ef318c1e48d4f1a761b7c5668e1b158a0b9c222857306c6)) (q (ReplayFast.packedGroup 6 0x2b1c56a8069074e318c0818d3b0166023467782290a2235ec21c81e50dd6100418a817f05960f9424f8ad702ae12640e884a70a0a027c1cd8e6d09b615f46a18c7b01a608f415482f301d6091c70d871b078e19ec1f780a51e16008c09c8ac503ba0a9c681854d037e00ac56383ef15aa05fc56b849902ae2b141df8161050a0bac0888421086e147c0db8124805738440b1802a81a72b5c09581c9025902965628961093217642cf88d5026a09ec35e828505d610840dd851f036e043a04fcac500d2008c07b8e9714f200040028ac700de2b541eb8e57074e318c0818d3b0166023467782290a2235ec21c81e50dd6100418a850502fe0b2c1f284a7093e386c56b867b1e1612e46a1849902ae146c09c8eeb12c20f1c2be8c7b1db6027c0ed815f1a0621541e482a905e6034c2af83a50856029473040d398c6040c059822903ca1bac72b82f310720f5c466843908020c5470d8ac50a8615c44c08913116a22cc43583a5067210ac52d8a551cc20d5c27340a7866a2b32052c163053a04ac0da81fa813f23342ec8164811b2b141e3806900462b5409c85570f920604296867b0a22113c2ee82a7159901be56c8ac9004601a433d83c7158a1f242ab851115aa060409c852d089e17741538acc80d3046456c403798c601a200dc30f1599001656c800500022b5c2db8ad1006e2b540008ac9158a155c4b087c906aa2b5c0028acd078e01bc1e38037159a008c5688ad515922b142ab89610f920d5456b840d056614b400d85dd0a160a9a037c3090322177428582a680d3030c0998d3b18c633b41148d43159213b403480a70b2501a669d8c6319da08a46a18ac9158a030c2c184ec806f046456c4005800a2b32013cac50ba61f2432f8318800b2b64785803702322b5456280050ba62b6c3f2858f04aa0f1c288847b0002064456b8ac902ae0e2463181031a7600bc7028d7b05d202cc06e81e50dd60c4c2be8cef1a863bac56880231db607d409c82d902120fe40138e97021a0a9c70d84151a0621542e484b9079201d427683ae806f142c56c400595b200142858ada800b001456c4027919a29e441c8ad7011a055c56883f9054e14f40da82db082a215452d8a55097207ec21984b70a8a19e414b82bb130204da00dcac512c2103417c813f06de2074093400595a2008c56a8139158a0f1c5638001023231ec1bc8e051db62b5c63181031a7600bc5668d4f14f601a426681091c3600dc26b8e6d013e2b2467781570afa02340bf802703a21724394850b06fa10547858311093e129c28885051af60e6c00284db1c1e085c2868247014a3b6c01b8e6d00462b441bc8e0518c6040c69d802f0002353c03484cd15ae2b1c08c83c715aa2b340848e1b09ae027c67780270b921ca45648a7b0a160df420a8311094e055c0bf808d03a2127c282839b09b614446bd80051c1e085c2868247089a000c56281391342178c78583ef18f623541998295012607ec037812b06e2395c06c80ad1d2e05141df84af0c72006c31440a583ba340c0528145015a395a04fcad100462b5409c8119159a0f1c56287c912c2155c1aa852d0a160a9c04b82b4806f2b5c0008119078e2b54566810914f62b145688961004620e40da833501a62b145668ad10046000408c8ad5066a00dc1e3850b013d034e5648157011a05fc28582a706fa0cbc42a85dd0a9a105435e812f097207ec2a2806f01a612dc33c872302d20c340b882550605027e5688139158a0cd4563809f0a5a06143e4855712c20a9c19788550bba070c52a88fd087a06443dd87dd06ed042653d802905ae2b24285822f06f901a663d8ac718c6040c69d80b3158a07941d98069031a111436840ef95b205ec14c402380022b5c01185b704c62b140778ac9159a0f1c23d40f184b60532077c00115a62b1c02b8023040e2b6206ecc6302062b1411483d5047e33ba02dcedb06160e1c56b8e7507ce0c9431d805a818734ec67682291a862b24124823d0ce20e6469d84ed0ce20e842c9402380462b6c2858ad880472b541e38ad300022b64285802305ae08bc1fc8acc80472b645628ad500462b4c564851108ad02fe3578195002e02bc078829c817b39d4006807c80d3040c69d80b303ca0ecc1a8818c804f34ec63d80c51a86353c6ac8acd18c6040c05981e5158e2b142e2822b069e0dc2002cd3b18f603146a18d59158e318c01386710432001431486f306e1008e0118adb0a162b62013c0c51a86318c5628d590ce2086422283a8804b39840134023959a0004077802315a60f1c1278427082a0fe456a4023800203bc011817f15b1008e0d781ad078e2b1401185dd0bb20a9c56a402381de2b5c56c848f1e1606bc05f8e0515a2000456981ad078e15f40ab8a7b158e015c63d8e1d1db6318c0818d3b005e02cc56283f7004a067c12e850108a20d9c6bd8d4f19de05cc17480c50372350c0f28d030dd60f2405280bd062617242768e11078a16a473180dd00d20e7426f86b1048e008c15281b515aa395c015406980022b1c56c80690a3d00965698ad7078e055c5638057004a2b642478ac704c6054c03483ff0a3e05ca015ce9701b1008e01580230229009e76d84df070e3bac56b842b021216ec1d24023804e008c10f40bf81de2b1c569800115ae2b6425480bf01860fcc18841af8a162b620d6c263159d) (ReplayFast.packedGroup 6 0x2b3c1078acb15a628b45668ad115b22b540b68adb14ca021c0e38ac70b6a0aac2ae829b055905b62858ad882a703bc0a98169878e0872051c5811cda028a0b2c6dd02c70364362807c82c300c430540eb8126111a05ec51115b1028e0b080a31cda395c56a80eb05a202f41fe41619cae15e42c08e5715aa03ac168842906b904fe56b848f02ae12c40fd412f834e05d40f9407f8d6214cc1924045808a0a6a037cad500de04bc03f8001159a0f1c1ba406f95aa2b2c5668161027e2b6456283c7023e0dd4037800082c32b3c2888ad8825f2b642888ace8207395c0978ad481af0cb406b810282b32b6c2ed85a0802f02d400b84ac81ef15e4069838709e203bc10e82c7021203dc345411180fa005e00b80af001a0c72086c07d001a12ba081c10309ea0444086821c829b1b8c27a80ef029a08720a9c109058d0536163812d8212043c096857a821b0b1c0868eff025a0d6209fc50b15b104de3388459024904ce31d868b021104be07582d1016a132a096c35f1db504962ba84dd0431003600b800d0c5103de31d80eb05a202d409240ad9c362b4c36e80ac81af3bac07b82ef01ad0366151859c817f02fc32d80d88257386c23b412785de3bac2bd41258546167473a40ad8b0e1c9c056409f80fa1c9c2ce40718b8a0d34038409d9a76027c061409b812e026a04cc099013a065a08ec4c109a6165a088cf0502ed043e7828244821b3c141d641099e060912081cee11ddd03de76f84fa81e3384424040ef9e16088a06ec72906150366255830a81a70c5418540bf8956137a056c46f0985009e01386f4815709e426a406f8d9201ba04fc09f094100160ff8004807b027c01e40a783de2b3a052c4e9053d028613f8ad0813f016c23c408d8dd610e420040698bc6179a013c0270429016e0c6843a807b0aa42be80c2806f2b6c01b8402800b001456c402b823a2b6a002c3c700b62b44015803d000a2b340348ac515aa06a408f806f8d8e15b2034c02b007a016c0028ad515b62b2c03f88cd14f20f1c268405b80562b3456a8adb132629ec0e2403d95b214445674037973e0f8a013c0270d7d00be3f185488057142c56c4027802e1ab2012c5310e1d008e0148cee801333b45648e0515a209e435f814b0afe1c92001cd3b19da353c1b88acd1592118414e4001800219ec56d40018002000c56b80090b6e2b22004c009004a2b141e3847b159900262888ad880072b341e3802515aa008c56282d91dd6000c703800500022b5c63181031a7600bc0598ad91e1619ec24682cb0056055c2be817f00de174c3f28109054e0fe428e8e1b012e02642b38415059e0a1c046836d0972142428284cf03363a5c67781d10a4a148c72b8d7b01ba034468182e91a86079405583c90dd639b419e82a9062617240048e0f08ba016c71280271cc100ae56c83c7004a2b14564851108f5009e357832105c610b2012c02515aa2b341e384150cf60fe2012cad7005600042db8acd0056001472b8c63020634ec01780031c0e2b5c0008ac50046009c56a808d1af60ba40598c7b158e2b642828311093e129c069818d03ca1bac1898315049e386c2e48d4302fe19ec78580251cda0f1c24c857d02ae3b6c1fc899f1342178c16d803719de00f40e8823d073613b426d8e0f0af23894075824700d200dc6778ac700562b6456b80010a0a0c4424f84a701a631ec69d8c631a9e0dc2034c0a101b202b474b822d11a22b5456b849902ae0a5409a843314b6295414286290a4100de56b8001000a2b14011802700562b5404683c70cf60fe44cf89a10bc60b6c72b8c63020634ec01780031c0e35ec17480b318f62b1c56c85050622127c25380d3031a07943758313062a350c1278e1b1e160094736857d1db61f243108341064e14e418c8d0311aa1b543f3845f05220f2c09a83d312ca23d40cc84ed14aa3a5c2a38e8301e10096015800115ae16dc0018e0718c634ec01b8cef0452350c015800515aa00045638ac50046009c72b8ad7078e15f463d8ad91e160c44127867b011a029c01e849f094e35ec28280d3047a13b45668e1b1c1e38946318103016608a40f286eb0af200bc2668313062a0f5c56282a702b201146818e97037e0b9c0124037804e023404f402b804e00040158ac5000a2b5c15083c7159a2b6433d829901de2b540c8816d0bba0a9a015cad91592009c00080a515aa00a472b83c7159a001433d8f0b18c6040c69d80b319da08a40f280691af61bac0018e071c36172401784cd06260c54562802715921f2463d8ac700463b6c31083f91a06267c4d083c90bc600dc1a084511c1e175446a849b066638943b3802b1a9e359c2868247015a07dc0f681330b2502960348ac9004e027e56283c715aa2b344668a79066a19ec1be82e5133e26843618326811b144456c40698a222b62015cced159231ec563858d017d009e08c8ad880072b640158ac500461444000800500d201bc56a8139078e009c5668ad715b205fc03785d3059619ec3f283f90696088420a811108b60bac001406f95b214445674069958a2b241e3802b15b2144423d8acc80572b64000800500de2b5c165828915aa0f1c56b802b082a103c1fc8acc805701bc002808d00022b1c56a817f05960f1c56b815700d22b1433d83e507de029401585dd054e2b32015cacd1db601bc0028e570002))) (q (q (ReplayFast.packedGroup 6 0x2f41264115868605ea089c0bd04762b6a083c163025504160b2812a820702f408340fd817a010a072c50b15b1002e0058acc81bb158c17d40db93a6056a04ecd0115960f2c04e40cd819a05a206bcd03159605cc69d8212810f021c09340cd80920b1a007c00f15b502de53d8ada8037006c56d409981322b6a05ac2b915b502b62978ada81530d8456d40a785b22b6a050c1d515b502160428ada812304e456d40898bb62b6a03cc5cb15b501b60e38ada80d70b7456d4067933e2b6a031c8d515b501864698ada80bf264c56d4057933a2b6a02ac9a115b5013656d88d50269012e25e822700fe1c740a6832d1dd6106c1778152806b0b2c1e88035041619fa008c16f02b1003e008800f158e02c40c640498a162b62023c19f0fca2b1c1f880b100ae05e2022cacb159a1a6409e40418c660f5c05a403b80022b24128813e80572b3c3f18042800f2b34003850b0232060456a4007808a14441dd80051a9e2b245638119005a00ec1e380b10a02012c2cd850b008200ac28580411cda05cc69d800519da13140598c7b018a07946bd86eb0872353c2a88ac9158e0464016803b078e14e43f18d030e3204dc20f87dd0fce02c4280804b08fe0fbc56b850514f60b2c56a848d006a2344014837d0a120f8c70d841506d6295452d871b0a8e001c0ec8285086610c40a7846708da0242003ce1b15ae092c76d81731a7618a409881670dbe055403584af04be3bac05686dd1cae040c234805d00be018405f807d048e39d427880ef02d20b1c084868b0e3a001c1cd402b80562b52022c3c7005a001456485110b8d00ae6bd81731a7633b463d80c50aa22b2429c87e31a061c6409b84c5016607943758e05079a2b4442983791cda10e420f87dd0fce3b6c56b8a7b11a200a413e894d030a0f8c70d808312e229542c08ae706a60aec2c382cd14220f7411a855518ca019c7418e5701461b4c10a82750b3a045c12384bd0056064c06b4041805a00ec1e38a7b11b225dc2e6853d15aa20e402285b90292162201dc50b15b500b6566802d14f6142c56d4033823600ea016c50b005a25144a0840315b617c42f9829a805b1444567402b897a095a002c0050a222b3a002c50b15b62a64023800500562b32002c0550082021c5688495077a0f4401f82f5005a142c56d80051596013456387e915ae00cc0ab80a102ea055c1288a990bda08dc1c682a50b7e07e402440418a162b6c54c806315ae01540028acb009a2b1c2f6806d1342267c03c809510b601040c38649159901e656d82dd053501b62858adb1532011c0c88acc80c7011c2858adb153200ac566402d809a2b1c01680630b6a2b32031c0051596013456387e90bda2b4c031850b15b62a640368063009a2b1c0028acb15a615ac3f4841d027501b6036885d0a220892036cac715a615ac4be843508ca051c072406395a600145168aca809b01342858ada809b142c56a804d15ae0604566404d8a22142c54c8047000a2b2c56687e314f6100c0a1804d046e17c414d404d800a2b2c54c8511159a011c2858a7b0806050c1f1836b15aa060420a81fb0a0a142424783bb00aa00b41de804d0b72057a026ca99159a29ec20184151596050c1f6807900ba07f412883e30d7a1f8c1db80b101260134220843f06f50136352809b054e16d408981150062018c02682ff07820f7c1c1840702a201b2031c079159a2b2c3f18a9915a602641b284b50c1e094c29c826500c6101a023c047005a04144a080051596238429881f10fc62b32023c50b15b500b60028acb0a16071c56d4005800a142c56d4005959a2b540028ac7005a14440bb402d800a2b1c0b98a7b15322344285803715ae055c1f1836b0322105402a825102fe04fc211802d15a207d456982d7014d001653d8a9911a2142c01b8ad7032210541f1805504a205fc00285ed0a22171c2118ad1062207d4300400587de015405888d11532142c0c8841514f60f8c1b5803715ae123c0b98157086615140bf825103a607ec029847f02ce147c0f180cd008e16fc014809b133e022406d8ad115a6183c31c894d10a609f404980051112086c0e782a680ab0154285800100de0abc56640558a222b3a029cad7091e055c24881fa80672b5c247815704a20b5c0b5805300aa00cc07e80b7158e2b2c0d886bb0b321fa40b040179a76005a02dcac718f6166c02d408395a22b4c1bc8e1b1c0a39b42e480dd010501060ca8317008203fa047c51115b102065638d171a2a07840f3814b052604c4145805107f6020456380510722023c1f480a904622b920cac54b062d064656d8a7b08050636145804d0a5d02360f2808c83032b6c53d88d1153200da053ca99045e2b2412080a682f70b7c20b4177959e2a64053400b80160a041ec8d3b016503ee05880fa81e700a4680401f9592094401c801f01e505d635d86cb05a503fe564848f01fd043e01f8259021d02d6736863304c202d42d24001824e00020b9c0bd041e2b3a093cad500de2b641e3850b15b629e41c5410f9592094401f8534815f0424093810e804f1afc057802682db096c3478712810f2b54043834909162b62043cad102da0f4404382c10d022b1c05e8acf159a083c565817315b60b741e38283054e2b520b9c50b15b105b605e8acf02da070456a417182121a2c31d80a282db142c56c4087817a) (ReplayFast.packedGroup 6 0x4140254011959a0f1c072400795aa2b3c0038173009a01b4565400795aa2b6456680b7038a001c00880630271004604b8095002d001e56683c700222b340038acb159e2b6435d87e303e2040409e401181362b5456680b7159e2b6400380110389005e0038acf15aa2b6456680b7038a0046033849c801301bc0588085014202245688855009d001e0378ad915aa2b3c0668ac701622b3405b800700122b4400b8011027e21540278084802f01bc0668ac7016211fc0378edb159a02dc5678005019a2b1c56a8ad9000e002456883791cae00a470d8e050b0201f46a78c7b09a6002c6bd82e909ae02442db8eeb02ae123c12885271a7602cc74b824b00660154081852b0dd60bcc00b403395b22b3405b81c515a9005e05e807e801301bc0bf848f02ae09441e882cb014200fc2df813f01f6147c14282fd00e606ac217836b0345001e0378acf159a002468187e315aa34ec56c80291af6033463d84d3016633b4062808d1cae14ac37582f3017a386c0028ac70162166c74b80b71a9e1a9409e80dd0216024c1988007159e2b343f182c915b1001e632867d06e2001c1e880a1006604fc3698edb095e0e1c09586dd013e18ec057804900ee3baa003c06f159e2b545668d3b15b200a46bd80cd18f6134c059808d1cae14ac37582f3017a386c563859b000a3a5c6a78e05007a003431d826f00de386c7028581159e001456380b11d2e35ec1f7863902360ff436984af028a016400380af028239b2004cad9019a31ec67680c50e3200245a08acf15aa2b3469d8ad9005235ec0668c7b09a602cc0468e570a561bac17980bd1c362b1c0028e97016e353c0848edb070e00d45688e0501221604088800d0c7602bc0208e751cda0f1c06383350a5a0472004c06f159e2b5456680171dd634ec56c80291af6033463d84d3016633b4062808d1cae14ac37582f3017a386c0028ac70162166c74b80b718ca000c09586dd013e18ec137810d0092089c77d8efd07de014400486cd07a200ca01ac06f159e00142828ac7016202dc050848d078e00d40938509038a0a5404d84130d8617f403381190bc601a424f805d0a0203aa093c06f014202dc1e381c500ce047200bcced019a31ec38c80c5024e01bc56c84a508162b3c56a80291c36395c0668ac7159a35ec6a78017022216047038e0501220b2c050848d078e17f408e4017959a02dc56780cd158e2b5456c81091a7600a46bd8c7b09a602cc0468e570a561bac17980bd1c36001474b8d4f001a18ec13780af044e005c03784a5081600142468035031e0fb200bcad11c0a05140488581002e39b406383350a5a0f1c08e412780de2b5469d8acf15b200a46bd80cd18f6134c0598ced018a023472b852b0dd60bcc05e8005158e166c74b8acd18ca000c095800d0c7609bc03b80af078e022a08ec09b064d0426037813f014206ca03bc06f0816001456380b11d2e089c1f78051028a0f441e380a1091a00cc14a808b00ed0126278804902121a2c76d82b10389016e0378c7b159e016c08e8c651a061f24310410380de31ec567805b023a31940818d02820f170c56940cd95aa2b3c56683c70b8e17a42f28150805b2b5c0ab85a6800f041c02c84bb042212fc0668048800b2b340038acb000a1aec09a8ad9005a144401540059592001456c4007824e2b640038ad300522b52003c06f000e2b62093cad9000a2b22087c06f021e2b2204fc09f01e205b400641038fc6040a088cd3b02220412036c13315b200a435d8acd00da1f8c15e8569024d054e0998126802304cc008401b8266006a007c133001d02160998084812304cc048404b8266012a02ac13300a900be099802e816f04cc05b40f7826603da01bc133006d026e099809a813304cc04c40b5826602d2056c1330159054609982a6829f04cc182414d826608bc56d40a9826602a2053c133014d052e099838a829304cc0c840a1826602820a3c13309a1022e099808a822704cc08941438266194a0a0c1330c7902260998088827f04cc2c54079826601e209ec13300d904ee099837c80d704cc03540678266019a09cc13308a9018e0998062818f04cc06340618266018202fc13300bd015e0998056826b04cc15b40a382660f8a037c06f01462b5205fc0bf15a904b62878ac481e72b1c2cd8c7b047a06840798cee821b1b8c27a812d0091011e69d8551008e04946b28d67052615dc1a340238982008c06240cd868a042203fc0cd001b01fc56a40099a9e000c7028d3b0d7e0034004403d9a76029401e8581021a0412099c50b15b1049e56c83c703e204041534119806a053c209825e8207178c19d40e182ea1aec32040af9db62b5c196841b015e012206eca2d01b9006e56687e50035034e2bc8140817b034c32d8140810f2b242db8ad6800300042948ad6809b2b642858ad315aa0f1c56680e1017a2b3c0268087012205cc081849715b5040e02a849c805f02f4567817315962b3405b802e81cb05cc0818aca811f05cc30f8aca808f19c40478d7a808700ac56580470085028e00080e5078e0da2041ce1b1c0a020c05180cd870e13c406640ef898a02cc0f286eb1c0a386c2e4808d18f2067438c8083024a0e1c2c084f10b0e05c402440cd82660126066804901dd00260048144803f007c562409d866e2b32019c033158900f601e809c822f)) (q (ReplayFast.packedGroup 6 0x15440438eeb1db6001474b80b7001201bc0008acd159e000c5648007159605cc1288ad902fe2b5c1918ad1001a2b4c1bc848f02ae039c07180d503a2001428280871dd634ec2be81cd1a063b6c6778e971af602dc0ae8ad50276024420a8055062212e42f18509036e06ec202845105b61f3c09780cb014e0fbc0a8856701dd002600486831ace11f424181430ce2024c4e285810c723bf42c3801b010500365668003000e2b2c56c8ac9016e0b5c1e3814d02762b52003c001159a2b64567800700061f8c1f58079001a0624267400d95b200260378ad71592123c00280b704a2055c07f80d501da1a0c1a483c70292028c14a84150eae0dcc01d400780de2b5c0018ac9159a2b642478acf0fc602dc5698157000e00242b586a5145a0aac20c806b021601140c480e101ce2b4416a8106801301bc56b8001159a2b64004840b159e2b1c058800315920944569848f016e00345678acd0fc62b4c0008ad9000e000c56481890a6e00c40378005158e02c41f783e1015a03a42b0400d864603fc1f68ad101da110c10081fb08620dac2a28ad512c20214054813903d500265678c7b00022b3456c87e300120624267400980de2b3c56687e3016e1a940858ad3145a3bac70d80031592013469d8cef098a02cc062852b1a9e1544006871900e235ec023871b011a001c56b815704a2000456c848f1db6001474b832301ce2b4470282d506f208042c08331016a161c041400780de000c5648ad702ae2b4c0008acd15b2123c567808702fe026406a80e301ce04f40eb81b9037a024c004831a80032b340008ad9000e003405b805f038a2b52006c06f15a634040018ac9159a2b3c56c817f1a062b5c043848f02ae0264073813d03ae06e40de809300122b1c1f7860c801328b456686a50fc615ac0358024800f00046808003159a2b641e38ad505ae2b2405b814d027500061e38ad5159a022c0378acd016e2b3c09d8ad900062b241288ad7091e055c00880b900ce01542298ac7000201bc0038d3b18ca000c67783c91a9e2b3405b8acf0276001456c80110172395c02a806708a62b1c2cd8c7b014a2b5c2828edb1af6131411483a30a561bac005826d002e107c56482511d2e004c00a839d073203d41358e0501b215e406983870096051401386f5042a010c70e813d0102040424e40018012000400f801902362b2c1d580ac801301bc56680b7159e04ec0028003000e2b6420a80110172395c004805500ce114c5638eeb1db62b5c6bd8cef098a319411483a30a561bac6a7800b04da0f2400b841f1d2e092c00681b5052a39b40508e0501ed00360378ad7000e34ec632800319de0f246a78ac70b3631ec0528acf000a2b6472b8edb1af6131411483a30a561bac005826d002e107c5648e97005a014c007862904d604c470280f101b20a8c10a8579001a02fc02c863b070e0432008ce5718ca000c67783c9000e005c56c80091dd601bc6a7800319de13140058d7b04520e8c29586eb04da2b241288ad703120c8c7028313159e2b34002848f016e04ec20a83ed02ae007476d8d3b1d2e15e405e8387002201bc0028ac915ae123c20a818907da07f412883231c0a2b440ab80e7003a015403385051db63a5c03180c7011214c473680d1159603dc0e881bb0952129c0db824b03e601d40914011852a014c01d8629073a0dcc1d88acb065612a425780d90021005e69d800319de08a45648d7b024215f40924011828a012a004c00315922b5c56c848f159e021c2058acb00121b1c3648471088607ec14a808915a9002656a8acf159a000c0438acb005600242f2828302a1003e03783d1021d00260378acf159a02e4001808715961f8c56b8ad91592055c2478251158e002407c8039003a0e0400c807b034a060c170818b0042045403283070d4a0832004c06f159a02dc56780031592001c56c8ad5027601540438acb00561f8c56b815704a20024051836b02fa0dcc03c40098112032406d400795b22b545678acd02e62b2c3f180b700122b3c0028acd02e62b2c3f180b7078e07140a3814b00c6018429880fd000e003c04b809d025202ec08582690bf1003e0378acf02e62b2c56680b7028e01843f180630a6203f400380b1010a077c0508acf159a05cc56587e3016e051c03180610a6203f404480c90182033c089814b005e000c1d886a5027a053c0ad877f01be112c51385c104ce0d6a004cac70012018c0308531078e0714047811702521d342414009816e0f1c0a34007959a1f8c05b86050c560272001c00315b22b540668c7b158e2b3c5668d7b016e353c1e381c501ca016c20a8d3b0aa219c409b800715a6003c0048011016e2b3c56383c7038a001c569800f18f6005c03780b7159e0f1c0e2800901ca166c6bd811f18ca030c00080dd0da5005e681812d0f9213dc22785dd0271004635d86c10d86340c0448719014633b41b5800100a618a2004c03700ae0022007cacb1a021aec08f812c800f01bc01480f31596319435d811e80072b54566800315ae0f1c045400380de2b3c0668ac715b2001c5698d7b18f6134c56a8023074614ac3758acd00522b2c6a7800b04da107c72b8e1d04b602f40088d3b0d761f8c1fa8d01000a0fc42cd8e97027a003c1e3811f03e2054c045862118ca032476d8485051a0e1c38a86db06ba1b4c67680030156) (q (ReplayFast.packedGroup 2 0x2b5c000848f02ae038c06a80b7078e00143f28ad500de067c564817f15ae123c0ab80e70276105418881bb019500160378d7b000e035c00181cd0a561bac5648acb02e609445668acf15b205fc56b83231c0a003470d85c915a22b4c1bc8d4f19de1314005826d0626000407f80ed091e055c07180d51a76) (ReplayFast.packedGroup 1 0x56c8511159a00041e380b700be04ec56a400180de001c0018ac915962b345678ad902fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000000000000400000000000008000000089000000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000000000000400000000000008000000089000000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000000000000400000000000008000000089000000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 84, 87, 91, 123, 178, 231, 234] 0x48000000000000400000000000008000000089000000060000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
