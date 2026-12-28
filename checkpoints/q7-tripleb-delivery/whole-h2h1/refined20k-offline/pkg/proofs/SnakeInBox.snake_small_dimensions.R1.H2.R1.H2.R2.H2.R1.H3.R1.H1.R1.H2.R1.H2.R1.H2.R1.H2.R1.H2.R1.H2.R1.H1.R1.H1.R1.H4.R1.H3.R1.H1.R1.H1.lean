import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b435865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da3ac728e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xcf597242)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x6b056)) (.fork (leaf 0x1622bc4782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc05792f0)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x102a03) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e478881)) (.fork (leaf 0x1da2c45688d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11b806)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xde19c27847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd65a5348)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc758730c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d639c718c3)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe35bf24e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb355f2bc)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd2d9e33a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3b4758cb)) (.fork (leaf 0x111195) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043c861) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe05b924c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x1622bc558a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f821) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12581a)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcb58f240)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239471865)) (.fork (leaf 0x13623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xe5dc4250)) (leaf 0x1c234448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd159b244)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c436869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11e88c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdedb624c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x85)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16228448889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb956b236)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b899)) (.fork (leaf 0xe618c29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45a839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x144858))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe45c124e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb5563234)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd4da2246)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d639471863)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12789e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625c49883) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1662ac51883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb035e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcd593242)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1822fc5789f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b472865)) (.fork (leaf 0x11218d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x122894)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c437851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x17e2bc5582f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb8569236)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x124898)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc8589310)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d639c71863)) (.fork (leaf 0x19224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (.fork (leaf 0x1722d454839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe3dc024e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c69893)) (.fork (leaf 0xda1942682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb4561234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x123896)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe0dba24c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x5a034)) (.fork (leaf 0x1622bc5388f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x16625449883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdb5af24a)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0x121812)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1822fc5b8af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xe65c5388)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb255d2b8)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd1d9c336)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0xee1d439833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc357f23c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043f879) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdf5b736c)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x87)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a22c448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xba56d236)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xca58d240)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x128820)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224447889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb6565234)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd5da4246)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc6d8623e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe24e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6704e)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625c49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbf57723a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b1360)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xce595242)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239452865)) (.fork (leaf 0x10e18d) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc728e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x122814)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10413f) (leaf 0x73066)) (.fork (leaf 0x1de2c45782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc0d7a2f2)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x104a07) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb7d68236)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1dd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x124818)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d639c718a3)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe35bf37c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45582d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11a804)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x123816)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc29833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x114195) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc4581300)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043c841) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x143856))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe05b9370)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578ab) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13625449883) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x17e2dc59897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12589a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da39471865)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x10e1bd) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe65c5250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb1d5c2b6)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd1d9c244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc2d7e23c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdf5b724c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a228448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb9d6c236)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x20238440861)) (.fork (leaf 0x17e2e45b897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x420740c815)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1922a444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c1380)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b45282d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5d64234)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd55a3246)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc658523e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82502))) (.fork (.fork (leaf 0x107169) (leaf 0xe25bd24e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6604c)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16625c49883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d88a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdc5b124a)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcdd94242)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe75c7250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x112a23)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da39462865)) (.fork (leaf 0x13e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x131832))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd0d9a244)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11e80c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12689c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b23544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb8d6a236)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10c177) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd7da8248)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x120810)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722d44c839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe3dc037e)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb4d62234)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd45a1246)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12781e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x1de2c4578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x1a625449883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc59837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xdbdb024a)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x121892)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xe6dc6250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb2d5e2ba)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10c175) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc51833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd259d338)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1101e9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc357f2fc)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043e879) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdfdb824c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbbd702de)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcad8e240)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0x13623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1288a0)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023f478881)) (.fork (leaf 0x17a2c45682d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d239c63867)) (.fork (leaf 0x16224447889) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb6d66234)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd5da4346)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc758723e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe2dbe37a)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10616f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1de2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16626c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbfd782ee)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xced96242)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc2a68a3e82fb213c0be885486cf075c34685c30b790d9609d83b086c72914346835193a6270219ec1d70b86181c2de432d94821d14427432b84162a54102432990ae2bb442a4325939a263450b43238dd61bb4528431f91ce23a40d7431d947212fc0df816d04010c6e24c846e863322944568a50862f12745028a368623217c1884315912a223c528431385fe20e4188c86303890c3e51b849900f60752184c5df11d216f2183c65f15a61962182c49909361b2a181c0f501ee06c2180c9e513a611da0efc7f50ff206ba0edca3703be2a0c0ed42ff947e20d40c0883885d328bc1a9806f01790b7e517835300e602f216ec30d061606b216cc2ed05e606c216bceed1df909461288d2a85ab094469442d384a2349a168c2511a490b3e1288d2281b3036461d42cb81b230e2164c0d9186d0b1e06c8c34858b0364619420f841e30b2161c20f18550b061078c28857f083c61342bb841e3092109c213181d0aa61098c0c8547084c60542a18426302214cc213180d0a461248bac851f09245d5428d84922ea2145c249174d0a2610e8b8a846f08dc5bd4287846e2de2120c24116d909361208b6a842b2d741268215169d0a161268b4a850728b43a842819452153a13eca290a01048e5138122810328ac040407f945601fa13aca2f007a02f2139c5d90cb9099e33085c90c55097e00386eb0dc61c2212dc5a90b562942032c065035909660e685491002151212bc0eb1461095669f8d4104a71d3452042519a3e0004690424b8da61b5436b86d9038a1f9c3f58a50848701bc034422591d623b40d7421f946618b431587a3055600f4517403194760ab401882b48437159c52042139806075c602420f9842308c09ec5e50bce28dc09e8a4283fb30f461f81f98c0a28ca06ccc2f03c630c2065cbd701962f62005c00b17d22f5c5ec81f90016091c1248be901b22e745d68bbf00162fac5e38bd083f32ec453c8bb281b32f645eb8b9314e22e52005c25101b209245d782471742090c5c882371702083c0fe82130436087c0fc800b1df63be4588400b80162c7a0fcc1f91659087e10f8b368437086c5a2421384262d520fec1fd16c9083e1128b7281b30924123821d046e09045e18bc517622ecc5d68b9d173e2e4c5ca8b8d16f62db406c8215041e2d345a78b49167a046459d40d996ba2d5c5ac80d9049509465e38bd4849b093459c81cb167509361078b3c8497162c5184249974607845d24247843a090c5c7421d848e092410e8215041e2d7c5b08b59169a2d3c5a48b3d022a2cea124c24116dd091e11b8b7c8487090c120822516e1090e11b8b7e84832d9c0018b68846f2dd40e68b76844b07f410e8b6283fb084c0fe8b528427086c1098b428437087c10d8b34843f087c1128ef91dee2c3a112c00b1639087e0fc8b2a843b07f410a8b5083fb084c0fe8b408427086c1098b328437086c10e8ef71dea2c3210ec00b1635086e0fc8b28842b07f41078b3e83fb084c0fe8b308427084c10a8ef51de62c2a10ac00b1631084e0fc8b26841f07f4597820f04263bc47778b068427002c58a420f83f22c8a0fec1fd041e3bcc7788b08841f002c58b41fd964a07e65158b208017289c589400980122ae400541f780122adc00541f180122ad400541ef80122acc00541e780122aac005400780122a640054005800a298400341e3800a297c00341e1800a29740034003800a296c00340018002296400141d78002295c00141cd8002295400141cb8002294c00141c5945a28a452641b19456289c52541af945228b452441ad944e28ac52341ab9432002a0d4ca150015069e506800a834b282c005419d9412002a0cdc9af001506664d6800a832f231c0054195918a002a0c9c8c30015063e3b3800683131d9400341878ec6001a0c1c761000d06063af800682ff1d6c003417d8eb2001a0bdc757000d05e63aa800682ef1c2c00141758e0e002a0b9c5fb000d05c62fc800682c317dc003415f8bea001a0aec5f1000d056e2f7800682b317b400341578bd6001a0aac5bb0005054e2be800682a315ec003414f8aee001a0a6c575000d052e2b88006829314d400141478a66000a0a2c52b000d050e29480068283149c003413f8a4a001a094c523000d049629080068243147c003411f8a3a001a08ec51b000d04662778002822b13b40014113800e13ac0024111800e13a4002410f800e139c00240f3800e139400240e9800e138c00240e5800e138400240e38006137400040e18006136c00040dd8006136400040db8006135c00040d38006135400040d1895e0022067c4ab0011031e2218008813b0d8c004409b8512001204cc2870009025e12d8000812b0964000409384aa0002048c2530001023e1258008811b091c004408b829e0012044c14b0009019e0a3800480cb0454000406382260002030c1110001017604d800480b702540024059811e001202bc08d00090156045800480a70224002405180ce000201dc065000100e60318000806f0184000403380ba0012018c057000900b602a8004804f014c002402580a20012011c027000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f451740bf817e28ba061c0c3145d0ab61568a3a8b1f072c01442ab855628ea1d9c3b314850eee1dd8a4287730ee452143b7876e290a02fc00300bd162e0eb85bc83b3076451b424f800e093a0eec1dd146d0b8e1718a3c856b0ad451d42b3856628ea157c2af147516263148a328b0f188c519457d8c5628ca2bdc625146515e63d38a3a8aef07dc50b45758f5228ea175c2eb14790b861708a3c8ae721545204571909e29022b7c9c5148915b60048a1a8ad726fc52245698d3e28d22b3c9c7148915464e18a448a9f270452240e781ce28c2238c471148915361038a388413082451c432b865628e22a2c59b14610ca61948a408a8707342a245418b3e28c229fc595146114f62cb8a308a67166451844cb8012132a1e4c3c9079e293a1deca370daa0ef227fca330c06260c31442a383ae1a3c0db85bd0bba28da146c9870966243201ec03d147613fc519424185460a345fb8bf917de2fb45e38a2f01fa28c45eb8bdd179609045d8858517650a361468bd70a6628bc5e38bcb04822ec40528bb2889737a42258dea8a770a7414f81ac82bb28cc25a815d0d060c4229cc88115e2221a266cc710cd231ca1d2c009097a132a012c033004a0e92076c0ed146109ce3308272860f0c1c2668665038914de43a887914a1142e2858b5a851b0a345f044f189e23b0229ac4f11d7d14ce1468be289db13b45c344e789ce2e5a298ca3f0e4e227c41a452d9d363a742968439148514b674d899d1d390bd66ca82f51b2d14ae66286db198d14a66f488651bd5026e51d82ad01360aba293c0050361149668282311a05148e6698cd5198a331c65c8a97196114863628a3685630ac451d451f912e224c51d82950559147609d83b88a3728ec15a8a650561146651b81dd03aa0ee402b81a88a2b218442e8a508a271fdc3fd831b86362912288c54d0a1b28bc0628a650181140e3bb84f589f61e9a1dac6070c1206ba11cca110a0508c651c8231047228dc3808a3085cf07040df81ac851f15942ca42898bc61952124c34510ca28fa123c2e7147908761da8a428427072c27a420f8c1a182c0d740d9946a1a9c56786a2819720043fe81ae8193365417e8d968163221457c88808017143428880d9041e08dc60f8213051e0a24005821d048e09245ff8bed18022ec45e380c917622fb45c180b1145d03265c58b9f01962ecc5d88bef17da2e4c5ca80c90b0e28c2065cbad17362eac5e08bd101962f92144c28917762f1c5e7428f978e0a3c5e88be700163002288c1fd1891143662d8c4a855307f46234237855214341468be7046e0a3c5e9450d97fa0a345f08bd717b22fec5f78a7b17d90a3611b8bc7179d090610a8bb6846f08541448bbc842b0a342868511046e090428582148a2313b45c4450d89ce2e62285c50b14622d6428b8b568a172d5c0278b588a0b34440038d128a0335340028d4e89f3356c3c38d5c889b388c2268e2089e728cc748898b1d2513c675e84b31d7513be76e81f71dbd0a4677280091dcd0a3e1448bc10522139c1238b9c85130a3c27784ed051113be2738b9a89db2e0c51a8b85070e28ba12aca3d1a8234fc12a827f148507560ea8a3689d728d44e884e98b9e1a7a273cb9300fa2e52272ca4513a21a244e244e38e4a20f2270c5d90cb5137e0bf81791215137625989b308f1136e51a85cf146a274437786a489b31a9451a44d78b9e1a9226ac97f12d9134e73883cd1ce513464888ae71225052e518814b02a2165a267c69d1469133632a81570cb113266628cc70dd228d2263c96915b625c223ac4751489130e46a88d7035d12d63138a328967278c51a44b187fa101c52741a987860f140d84175832a05d40d48a50895f029c05481ac895b0e141c181ac89571f943f781c4895328fc41c8ae71075129616c82ae893b20d451f449b9ce224dc739448f90ee21ec0e2448d92fa1dc44b4448787762a041da404f809e28f20f6ccc503da331a22acdbd103a36fa1cfc815073d113e3b781ae889b22c4520444b90e621b40e2402b805628ba224c8531481111e47188e1035d0b961728a3c888b31dc64640ef81de28c2221c83d147d10161b68404887f216456388568407080c51c443d8b8a16f221acea503de3a9a218ca91040510b651c822b07b510ae1b9847881e308ec078442581e228c2211c1c50e4220f220fca41115e0ca2075ca3114de03aa10dc60312d901f603e821b146110766dc8dce883738bc0f38e30881f3b1c2074419946208cc0754417955211da20ac6cf146d104e1b9847083e307c4768440f83e23b3a19ac335147d102e4608a4088131dcc3d34405890a11e21ffc92714850fee2cd8abd0b39070e51b81c3146a1b54367415d9466189c0ae8624866f172c0e24335866a2a7c19b43a9829e0ea21fbc6630cb90fae331866714a10fa673883c71ce50f9e4378a5083e33b2c0f88ecc87bb109c521431f863e26fa1edca39036e08021ecc60312e50ef651b86cf15c21b1a129c25314850ebe0a881c4875b28cc3128ad70c450eae4f389ef14a10ea60c081c4874f290442b8afd10a1079666281e5198d0e9609d842903210e8e39389cf121908161028a3886270c4c51f4201840228e21cfc813035d0e763b9896a80fb01f451b85691481082e1058a38873711cc522407f946e29042b4807e87130a5c14981ac870f) (ReplayFast.packedGroup 6 0x28fa085c10d0216293a36fc15102a6179a36ec4fb04250e064778a450702239452146cf855e2a741594325947e15244f08324806300c44c58a32864b28fc39383248503245448987230b9a07120c1c91303062432039ca3f00e60a02366c71b0bb51b2e4998935038908f64e8854e80e701cc5174227844e08f4527440584c21682031c40514890186031806108dd1b2613285a08d8f04d42cc46c586fe0df40d646c3890a11ea243c48714851b06017816b0b1d0d661ac889f147d1ae646d88dd035d1ace3c2888086ab1acc44b8355147d1ace44d8a3a864b28fc449849c83ef22640fb86ed06491ab651780c514da02fa355c071018113b673a84ec8d4f393c73346a59c9e398a169ce431c2e0b4a351cdef1c051a861608dde8c57370c6ef46299b863762313cd9b1b61189612a8d848c4735bc6c245059ade362a27cc50509f118866658ce08c3f332c673461d89e232d230dcc9f1969186664f8cba858b0b1464641fd83fa31a230bcc5118d118560fe8c628a4b314463144e789ce14943158e4489cf139c72845258a4a0b4c3148e188a4b14043138e048a030b3c3128df0859f0b043118dda85830b043108dc485830a2c30f8db285170a2c2928d9c851709542808d8684ab095414582c1059e34d212ac2551ae10a2e30a828b0c3a33e230ac6130c36338a309c4f30c323332279c4f10c2e32da278c4f10c2a3282278c2c50c26323a162c2bb058a31e215dc1fd05763192121c1cd00260b7412141fd853207f46294029801e00340e58049071200a2034c1cd014e01bc0da806889df1bb40fb889d131a277c50b44c193561cd2220ca13129d0a16508872e848b28444514087848a021a095c4410255049e2608126842b08545ee828509e62fd214cc215053213bc5ef4435886a13c2318c63109e118ee21a863a8d3f18c431d469d9cde3a0234dce6d1d011a4e7378e7e8d1f39b473f46839c963972340ce4b1cb519f6706844c8cef379c6fe46759bca37f2339cde71bf519c66f28dfa8cdf36e46e8466d9b22369a335cd931b51196e1688d7a84a333b4128465799de094232accc319ad19166608cd68c83330c66c42cb992a32aa005c00b19090856165821517710b2e5da8bcc85233b5414842c39da60a42154ced51db10a1e7698ed8846f08dc636400b846e002c6374241850e315211bc64105520b2c1618241046e3072320c28718b118f61438c5685233b5c14841f19d9207c2278ceb909e118ee75b84f08a6b3ad429a46339d6614d221ace8f086918c674684348a173a2c285462f9d12142a276ce8709d918b674284ec89cf18ac720444d9c3e139a16ace1d05a9106e70d841b089a38a220dc41b1c6d18ae314862b1c2a1134712462b883638ca314ce010c4f37b4312cdd70c473704310cdaf0c3f3664292cd830a0309546b642d19a7a0b42164cd3b05910b1e69b82c689f334cc1604255859e13e42808d3104aa350a280c5011aa113e627c8d5e84a3340412842bf99fe0afa150ccfb0541141667b828a859f1874167850519ea149468345058a0a345230eccdf0c37332430cccb30c2f327430acc8b0c2731d4162cc61057707f4627429997e60a120fec4f303fa0b1415d8c1517e20a620fec1fd188113ce5ed84ef976a2f22126cb4904990b5e5a3824c85230b5c14884ef1dc50a461488eea85af0b5c27984ef1dc113ce1488ee8886b10d475184f31d3110d621a8eac8a17142c75084f31d2d142e21a8eaa89db13b474f84f31d2913b621a8ea889cf139c2268e2c89cf106c71d42d585aa113471542d5883638e2169c2d3089a389a169c41b1c690b4616882d304aa352a169c5011ab10b4627c8d6685930b2416882551a910b462808d56859313e46b242c7858e0b2412a8d46859314046aa42c789f2358a160c2c1058e09546a242c78a02354a160c4f91ac1094612882c10a4a343a160c5051a390afe16a82bf0a4a343215fc5051a350a8616982a10a4a342a150c5051a310a2e168828b0a4a3422145c5051a2d0a1e14382c904823064160428783fa3112142c285058e0afc1508c16850b07f4621424d8516139c2768287049a0a1428545d18ba228d2308c03d145d181646e85c70d1a162a205ce131c22102c70883551c25102e44b8a3e86c3102c51883611479138633084e08bfb25bc21c8a3c8bf7073404f807b00d110ae5228485085510f60eb843c84bb0004131836f04b9045e0eb8163026e045a004c009143517e64f88a4313ea27dc1b28a36838706dc0e1426784ce28ca184c1d7061111e64418ac91115081e51c82031512081a239ca350d4e2b0c35240ef948a11e454a847281d703ac077417d82fa290223bc477148911be2378a448bef11e452243b18762290a2fac6cd146d17ce3648a368be31a8c51a45ef8d4228d22f6c6a7146917ae3658a368bd31b1c51b45e7800e1c222f2c62d14650cc61988a3e8bb7000438a45d5924a290a2dec92b148516ee4918a428b7324a452144c583ee1312060c0c1145d15fe0f0857e8b6f20ec51f45b590ae29022d9c851148116ae41b8a3e810301f404045a1800209722cfc839147d14be001852e83cf079c464459d8f5a28ea2cdc7ab147516660eb8116865f0cbc51f4333866628fa19cc339147d0da60f383688b2f078c2fe4595839a01a205dc0bb145d03160628a2e817b))) (q (ReplayFast.packedGroup 6 0x173c4c5857a8c6328cc2e7897f0af5104e522848508250c7e52289f3063d09fe13f8a3c8533085414c87c317ad18561aa836111150b160f181c4849b1dac62f8a2f049a2f1c30a84450faa0b12296c52d0e6d139e29686308817102c3f3876b0ece1d5c2738e628cfb102c33e42d38fce102c16944ed8a5a13b2316c52d0c5921863b587e708161d9c3ab84e71ccd106e205841a8c7b1dac31e44f98eae13e212ac76b0eae1d9c12a8d8a858f1d5c16346138ed61d9c3098ce685931d5c164465b8eae196a120c76b048107f63b3876b03f908de3b5823685831d9c3ab876b05823762312c7670ed61d5c312461d8ed61d9c30e44f38ed61d9c27942cf8ece1d5c3b582ce85171d9c3b58757051636c242cc7670ed6185242bc7670ed6184c67048558ed61d9c16242bb8ed61d9c15d42998ed61d9c14c42158ed61d9c10a44f18ed61d9c2788cba8597002c16546a18ed61d5c3b386a08d3f14b434f44358a5a10d231dc52d0c75142e296850a8c5f14b431746838fce1a0a340c7e70d010b5620582d4889b102c707844c90a71f9c72348518fce3922427c1390b3121362c08815110121260b1816503591da63b48a40908b04ec0ee484382da05bc0d6483d8a463264651483b8dce1b940e248398ff60da452748378b562b8c2cf4835947600bc367483394760bcc01a82b28bfb17f44b788239336290a1c3c38714691fae35c87eb035d206651c816704560822408ce710f9e39ca402ca39045a028c2a648038ece1dac15d84cd08891ff646985668ff70bbc1788a4e8f130b6413b82ea8a0f224c44144f78f122902109c50709ee084a3fccd81147a368c6d287f585ea36246b48d728fe3367c6d082f51ad2188a3f2c1f10c66103c3f245218bd22b74290468b8d1628d23f7c93707ae290a3f5c9cf0fbf1c74486400b8ed6312c3ef800a8fcf38f41c08e3e8ed730442e88c128a5b14b451e4767849a28ba3abc7570ed628ea205ca2f08161d9c51d47e59db60a423efc241046d1f762c0855f0a851d063a0860314651f6e02a805301811f6621383f88faf160c28786dc8fab133462647d3884e0ec2020c21905ae15a2015c0410056163a0bcc18102f216d23e8cd811b111f3e4a5894903890d361a68357149d1f360b3816912d11f2e4f988df13911f260d7820f0f891f1e4578a408f8b160c2878212887710ec21489708f872fbc07e8bec8f83012c51e47bf94761c8c2ce818912150a8e0d785c7041e28d40d784c305451ef638d890c8f77051c08c81ae8f7302ac44147b794621ed62c08583035d1c8651f872114751d2651986650c061d22059c0b701660cc23d9c8d313911ec64fa8a050bed050e51981af076a170c09f41218242050c29e418f8232045429f411f8a8a047c29f417f82fe063a140ca3b038a0a0439181890b3900fe015803f0b1d1ebe4c183d8875b28cc4c385cf07591eb613285a48f5728cc30187a68b8306bc10785d30b81169613c85a082f7061c0bd84488b4716942d18a508b37166c2ce42f785ee06c23d4c49908f51e9e51986610b92099c55d85e480d701dc035427b947208ac13d47a58cc207123d1ca4113ea15942b8479b83421d8a3cbce651ced1e5651a86d70a9617ba2f8c48b098917be51a85ef159617c210acbc704291d861cb83b885af1d8451a424d85ae00f412647939b3e1e466b98d888f1f39c44a58e72804f030401380bc89b728cc4bf8a33146a234c26d85cf0dae060c09f81c48b8308942e0478d9486087455083b88f13218c2ad85728f03394c732477f936a25a23bec7430b111d0610c87408ef7326c65143bd877a28da3bcc2330409123e6f4848f1bd505360a9814d0b3d05662f581590a411276221814f09390ef62eb83bc836b0864519898304cd06ce0d981b503591db651a86d50ebd1dae69687291a5d1da64f884a114851d9e70883591c2505161e081448ecb33143728cc68ec7085c1088a4e8db300f405f45bf8b7e162a369c6d30db11c86390859d030e110a2cdcabb0b351d862e78a3289af28cc10c84d714691d7e51a821909b21724519475d97de2fb4081810903611d6e2c581ae82bf057c26c40e781ce28c22e0c1af0b82162a073c23301cd1b6636c8a508eb337846fb406b80d616523abcd2d021a34ba3aaca39046609ee0b38200825309ec2d0411d8252047429e470f94661d0c3878a388ea30c442b9474f845a0f6a09fc57b027e15f23a6c979130229423a5c3b512d11d2627f8743959612d23a0ca3309fa260c33284b48e7b395c7348e7a8e7709240d847378d3e18bc0f88633050e103c1614735934215b20a2c3bf149d049609281450a791cce0db8a370e122b1c374472f8dae0712210c42114851cae4c1871f8c06266c4b547158bfe18040d747139466260c2e7871b076a1622388cca319711c3e2c38589043207e4195418f831e16d21d7ca41146215942b9817d075e1512386c54b107d10861df842107711c2e486815f12291c2651b85d70daa17d22a0c17302b617d2299c541158a14ca383ca3b12fa1c1639384238af205042ce4313947e0c4c188854b08451ba60db86e9146d1c062b085428dff180c51946f394720844111832a851b1c9c2e7828c8de328e410882210a991ba62eb81c28dc328dc2f1856513fe1482298c569029a1362138ca3f13c214c2086c72b04e2) (q (ReplayFast.packedGroup 6 0x290c519833d027a0ec44bf82ea931728d45188a41115e28f435989a90d1608940d78a35148628cc19e813d07620bac4cc45fd8f0a267a275c773112611e212cc69104b10bae21385fc828f28f41758a69048d024604b8465061628fc22f846d146a024c4d18a37147a29044068091000228e41168a2f0fda22f437f86ef1466051c2758a3d146628d40698785110618c44c5803d07ca147a275c9a70d221524275497792ee264c4b9414794661bbc51a89ab14661bbc51a8691028e13aa4d5c9a7023218c24d3ca35148608940d7868d134d26a63468691035d269e19e813d0762109c4bf85fc9347290440689f5134628d434487b2895736542558d968b2f172436a86610b2d269651e8437009a0b824d1c30b147e274c51a45078ee6141a3e5c6890f9526764ce8a42933f160c3a5499d886e0d924ccc97f1465265e51989e10081214667986ef19e108de4288237132a319a11bc23718fd26566388c73151e317a3adc6b90eb516b62e7872712162bfc48645a78b4e16b40e249918aca047a1b2ca4309320d924c7c7731196266c4be8972921f243c5728912931b29042b88af70b650876009800f14861b1424c8139043925c64b88ad912cd262e469865486eb0b9c1ba8598886328e421882048b3f28fc44b859e931327cc34489d10f651d3e3a78a38863f000407182e70366291418f8a36873f02941cf888092f708c411585ea901f2904407832c87cf21a41f34517946619842e5857c809f145c0278a3092f3290c2f1899b0b750a2637d828892db39dc285474b901222bc44042099472080c53b82088cab25fc3a546418caa19046628cc7197a32c454b8cae92bf12fc256846e92b70dd424280ee92b3274448649538f0a25a23f6c1b71009069648681a512211a0e522854f15c2159a33ecd951b2e0bd43f68a3a89b71bbc26d45198a32290a226c67d0d050b1e226868285430a841634851846e3202341c8510d050b464288e5885930b243ab82d11af924a61648d788f6f0b246bb44398872266c52144a1948228142508a36887310e451e46ef94661bbc51a40ab947202ac10282330f6d249e2618928802b005449348ff81c623fa399c1b90e651a2e3f985490d151ca63fb87288013268400447d78c021f5a3fec7fd1489086610c82d70af9254610c82d70af50dbe1b787ac8d830a6c36045038a0628ea28eca4309321472121c00d04850dee14e837a918f0df4463494f90161a2a444c813111122d67388e7309a622d245ec8bd147120de41b8a3e8aaf1a1c2a385570a851b3e3678a3a8e5b0434514872c8c2f18f430b494b84620caa355c6ab145d20b63b98a3b081a20b24a2c231045a14862908a3692871a44346893d8f0a1e0c0d7493b93e2159a151c2a314691036208840d149d24e64e781828b4312b42d0443f887e29022d2c72714750dee1bd85a485ab382416a4363948a23b41b1493782ca24ae025858e925306bc10785dd0d0a2492493c6c50b49174e3fb85d2924b171c2c548e593be15da057c9ff015e290a2e9c2250e5116fe2e985be8f5306dc3d4472993a60dde344872886eb0dd41bb81ac8ad328d44728568808328d437785cf11ca0102304ca3311ce18c430484c2815f28144fa80ef06da2912056c0ad015e06b2052c0a5145d248e26184c68d0319f4340491f8936290a48dc8fd1206293a482c905148214a451f40ed946203b4534842490a737cc20dc8531c0e106a484c9411ce51066518804d08311e9633287a4905b28ec3c382b50ff628f23e0c3610f8222bc20c482b905620b4486490782e20712482cde9069637aa481cd9505f6365a480c353065d23fe261871d0bb523f66cb8d9505f228f217dc2fb14791a8e35182d291f7220447cc80d1481113e3ba844e91e717ac56885f291df290c1e281330f1923a646481af0f062202473c5cf12fe2432472cadd099d04060a28101020e06a2471ca37195e14ac470ccb9199d0a665178bc705311cf631788510e7907b611287830bb50026381800883cb07b40f28a4e91571fec4554099876202641dc48d98b962432466ca37023e05641d748c9900e202c0d748c78616231613082930b49230e51780a301aa1ab2460c16f001a0a6c01788b8879300bc15640f981f203ec1e48302816f02d405b809b0605148e66a8523195e32e245ec20914ea080245dc809115e14e21fdc3fb1461141e3ff8506917306b4257858e916b0f4c527431f8d120c7a13fccc51076331a129c27f04a50abe51d82b115360aba252ca3b08061292459cdf71cf6382473482d51163214472b48ab87fa12c4433834f06ba0da2454c1390f1910a6521842907710f561ea89371485229e51f826d0665229603e85708e5327d44e4410d821a1ca451d4333947e0ce4536833281d7010c0754387870e28ba451c7cf000606c244fc90f159a245244ec035094b28ec14a84a49137000c0e2412f948604bc2cc808904391d163a285da87bb1d141ee8a3c9113236c36647478e8a1d1a43fca3703ba29bc0ec487b809a28c2366c76f0d991d1e3a383b090eb0d4c43a487993361ebe3b987ae90ef1d143a383ba8f7b06bc35c87bc8e031dbc2ed4585919a27c44e440a5814a161451844238b3a108c0c381c48d17160438041b98d1606e451b4875947609bc20182ac90cf03e407d8a4e8fcf04bc2cc47379466) (ReplayFast.packedGroup 6 0x293a075ca3101ee03aa002cbef17da00143ae485790ae13e23f2ceb10fc9296e0ea805703b9268e52d89a28c27374c6ee452d9ba614b2150c61305412a1e4be872712192a1644988af110d176624282dd0bb12a062ef86048e331dc438c81ae888b111430c4897912e0d4c2544a19821e286253fcc9910ad29f64498773111529ee45787b5110d103e317840e94f315841fd4a77946e27fc2b286fb0bc6148250bcda1142d296e4bc8cce9167054c41f47938f2622ca2f5c72f0bd514d65f78bed14b61d72207c4350c5a07c429a82a9081e0a42539c7850f06249a538c1e3019125e62958cb08c43188427c4005800a169a293ca39117a0cac05482e683d3331466381e912f107ae6628cc704fe07ac0f4852694df331466381eb03d20b62536c2d11cd118863f486208bc31a142f04a6b9ad628ec51e8d8105ea287a534cd8914b90416082810094cf078c0d84a6599d20afa531ce71103239ca530cc7b1425259e4b58b0112cd297e2a48a5894bb367c50b4507814a141a52dc1e30b4d296634387dc8a5b1a3c6f0852c94af111465245bb84a616ea3f4c4450c3519f66ca8d970cfa1fa45284a558c5a294e29a840e949b35d46c44a4b8c36276a524cd9f1167285c6e347f18fe2285a296c8b30a5928a64588eb11451291e4e789c8945b33941504a2b888a329465c4289809e0a245184a299cd239ec3f2c62f0fc90d4652289a906a1289e3c98a16924b1c9c4e7849c8d8339c45078e728cc319842e585888bc317844924047808e028436042298452095a512c5c908e51f2e4e987ca944700bc0144627943e18a2312c6250516189c510c2f51ad1287e31186268e331c643a245778dda15da50ec21706b6131250dc6850d0e06ba50cc0e514820c442ad841e8db7218c41b44ed8e4a245a274ca3513c213a2100ccc50db6331a046c201011a080a205c40b081e13b429a458b8bba162a4fbca330c0625fc28b430784e60714284830693d708c445e4569946a27842e7856893d3075c49e47939b0228f451d8d6b05ea1e4a4efc60b0bba26aa0a4c149035d271e28587e492f31b6c0d847f19b0228f46ba8d890fe121467298850911b1c944ef47698ed212642b348519cca25b23b5c8af1119053617f814d03891d9e31286268eaf25e452145f7948a11f424885f68bcb290c72f8e650bc918ce319840e8a03291423e849308ed0a664e3829885a727ac4e389e910a20b4c3ab87670ed61404701424d938e27a4126480393d2271c401452d93ee14b2205c9eb138e27a4428840a90c327ac4f489c710a22182313c9eb0c4d09564f489c710a20952309c9c713d2184a337c9eb0cdd10764f5841c83fb271c0fe42c193d6271c4f48851058118964e389e90c4918764e389e90c3913ce4e389e909e50b3e4f589e9138e21441674859938e216242bc9c713d2215a42ac9c713d2215210ac9c7042911164f4844489e327a44e384f0859727a4165400b93d2002c64a8cac8d4327ac4f489c710a21a820f8c9f703e1103e4fb840e942f27ac6da4a1593d2324a509c9e9192128464f58db68bb329142fb8a9308e10ffe52185d9126a0ffa397c6d50e5d25e64ff8978851727a44f589c71b020a2a3f2c9f70c761f92507c81903c21f3a003c007149d283640c83b29417171c4ac4a098c36187e30f82a0940f25fc4b74a0592fa234c4b449fb811606c24fcc4fd038926fe39389be93ef29044fb8a431d86280476249f79d86128476249eb9b5623e46d64523997e148a490c13d094224843c6415f82e6057a36dc6db03d628da4f4cc870372322241eca37196232f441e49c1948a2704237435986b228ea4d9ce651be626ca4f2c2f3028d278e4588e688c23184415643c986a60f2210dc9830435277e499891493ab0d4c4ea49db8c4213e2252ca3b036200d425249d784de0ad24eac035056d22de31486a28e6b33140f48cc68b631fdc52045af97de2fb42d885af14a116ce45b87348577271c5188bd90f860aea224ca4108922bec2d945db835e23242ed49cd8532271e5d880a51765268e6528cb9134506e60dc8a38938b032c23c49c38fe629023bbc7b71b191c0640387008ee31dc43bb81ae93832ab423a49bf947e224c22147d78eea1f5a08bc6c5022d0ffe1ff8aed0b711b8651b86fb0dc126de2e88568936b0a846678ce49367106c72949b1936215aa496c5e31259016e198805b06710a8642882a089f3214427c42bf90a20afa32bc8510cad094642882508c4b2144312428b90a20a2a4d8cadf0acd26be51c822b040109ee51c84bf04f526b62508a41101227221a8ca450ffe0d42073ca31009a039a4d5c8d71249269e2948dd48ef7334c291852b0ef520661ea87ef036109ee51c881914ea09ea3b2c7651469268e6688c990c35228e3f788a2920f04fc483857c8bab290c2dd8aff0ba9179624d8e76819336546cb80c905ed0c262f28abb0af9025e18480970b15267e33186670631228e1ea88a280cf019c1dd498b8a2a079a406c0a3146108264a882088fa7143c14445bd8d961cfc2de4097948604f43e94093947205a4216407980f203b2048ca41012227c446f845f08da1194406830b147e025c000899b146a024c3c2860d12e625fc5194093860226a44e4409188be2904406830b147e024c04b8001012228c437f8a3513161ed434688ed147a)))) (q (q (ReplayFast.packedGroup 6 0x23cc51b41bd861a06f212ec29304b91a5640a86948beb28dc54d85f4822f003c08b41ed902607b2082c1051bd113765548a3289ab24ec52240bd94862b5428e40958c061352032c03d0179008e04a802300c90c5e18b84dc950706e418b89bb08dd078e0f1844a82ab10e44b7414982aa05224e3ce771d5e271a39dca4307762a0c1db45bd821a0cc2082cdeb120a1cea080c11101e6290c4cd85bc81ff040408280ff03511aae07a86aa960b2c1452147e18fc225aa4d2c97f14650b8e51e8437009a0b8c4d24b098b9e27440c145a18b4206b20dec06f037900c64c38030960f173c4e8891293af28ec20189d684bb09e412e4b0584ee267257fcde30cee1a04347869f03e218cc3178e7b1cd222c416a86131bf113a62748a3495f325f42634af794c21334519406780ce0ec257ac42504ae290403e836113ea20242b84af39bd637a437586ed15e321ac4388a509153290c24c88a895bb232c56e4aef862e27d423747458e361d1234ac6950fb90bf618180f905f92bb625f8a3895d715242f74ae99336237c3d74ae785821a8c16989cf8a5236fa223ca43088e06c24dfca2f006a03dc05f4925934628b2211ca3f1476224c4e78987137e24942114429948606c40d48428914b22942124ae59bea106a562c10d04ca0984562890c95c706c416c8277028d25662e7895895c3274435c89c8954f112c3514aa393a217964048584881f397c72a8e650bca39f4207415f8a62057c0e2439b87362912171caa305c5102651d897d08111f8658289688da71e1449e84c3154d092e36987e104952b764cd896e938b24f44e2492b909224aa3bdcca3107a32fc3bd4a0783f2281a36ec1af0f6a1b724d1c9cd0c7a319c5308ca509e2268c51a4adb92fe25a256ccbc709f10a8627982a095af32c442b485994622f643e1885895ab0e041b68a86864b28fc400832495a728d42a485688c3f2904457861e95a31334519487590ea28ea566ca41146222bc565ca3114820c5c24c8a370aca0eba53fc25307611f8e3b888ff035d166e2cd8a7f1cf1056652081590ea11b4e36987e304952b2651d89870af10bde07a830305ee09dc171439b89320e6a223c1a905fb09dc1dd42f785fa0bda0efc1df088d1dae3f9876a958f28c418181b100ea03b22c7c17d0e5d0c5e18b8a40814302842c74ac5930e28ea19bc13f066d172e4bf88cb0b952b0e20e867085e30ff4178851a875f047c1d7454182e62a6c2a04ac1804e283a274c54909d1172e2e5893509a12afe09681ae957728d42b485cf13c2152c2688183120d2ae602881d4956f19942c448d993a60c4a211ca3b0e4e273c2bc842309f61ae446c47058e0a28ea2d6c9e10b592ad638e88e691bb09dc0d8488d8aca28da0b0ca350b9215f40b084728e8f04f43a343378d96244c44683368eeb241c48943a3930e173c1d145ad930e16b227ac9870b8a23741d142e5808a0b9226fc97f11a624321e9c4df120d0f361e983cd149d04b651d877509e9004e08d812d00251e5e3f9870c86530d8419445b78cd206422cdca431cc20fa43cb42fb86260c442db42f98b3628ea114ca31009a0bec17c8228956704c41db4429826210a2484c9091ce112c624a84910961216e2b283110e7e27fc42d4ab1823a04842c447d18a06130a15ec2bd1b2a1f422f4c5cb0bd2242a556c213035d17a60ad81730bd12aae51b849902760752422ca3709322112470cca311c228b2554c617099a2982553c5c5121901e651880f500f12a965218131078a1e32161cc9919460b0c51a4a9f999e0afa138c62f1b8e39ec6ee8270857728bc5e382ba94d3368c3374a4b93b614ac51a45a5946a187429589da8af316942bc49798192078425546fd9946238a30fc5650ae515b651e8d8105ea29a22acc8ad13fa1bf42b64415995e292c51b42918ab210520f8c1f105210a8630f897905411b6e2a586da893b1274211844294e324a46c645fb94e212aa0dec1bd0bf51c36431870c953b05840e24a9b958e10522e3c5c712190b0e30c89a2850f0a1c1614a9991c628b254bcbef0b4e2fb2549c54b0aba15fa548caaf08e12a3e10a8524951b368c5094a539ba618a2085cbef02162fb2525ca35193214ac525462d9caa399473e862f086a07c41488a530c5a39dc73c83e914ff39343524a119ad22842138cdf31cd2106c16840c5818a02fc356838704e1175612985d494bf010c02f4a239bc637da3e8c7d114b928462828a171b02188a460c1bd118116de56185b69367218c2da48c1946e08ec18746e3936639da264ccc5198e132437183188cb739c44518e728cb327d43d942e9918e0ba40d643758a12196200bcc990515004e00b801306e9045e0df8013022d07b606e80e303d9195e008800f11810b2632b82c884a3094416442a984a2196a0f8c1f105510a1e0f882868cdf28443374a1594223732509ca111b9508de11b8a14857f33ac15f49df98fa284a455c407115517662ec8a4492b7256c522495f92be291218fc0dd063d1f2649e87c88b8326a42e046618cc228ca492c925147d0f261e48a3a90f728f41b088af10f60b923f6c7ed147123fe06e88fe802b004400a48d19002297a2f0c8d10bc11c6634289de8e07028451145b38e0616ca2dfc5ff0b7d048e2e881228507094c14144f994fe13e2223c4470e3108a651888670452) (q (ReplayFast.packedGroup 6 0x2914588800b1932329c3208a3514721f1c0df81d7145e02940518bd71462290c05380a90d8a29d45e38e611d62337451e8883154209dc20b8a4103fe12fc2b288af051e3a0c6c083fb0a1e23a446488d1110214e421f8dbf0f0e28ec6b582f5055219b420e80c7147628bc521848502360be4137803502720d2c223413991a2296451f83871201031e72680c719461dec53287b71b1a368c10e8a2d0586238c454884f01121d744018c4a825f28dc24c8885027228f445481ff03f607740ea85990116015c040808502560e5c09140c7939a13746254067918a28f466e80c7145a28d45228a390f8e06fc51780a51486029c05486c514ea028c1e7841703fe291451886fb146a28e40df8a430d8a28bc097806712b6290447c8565115e221c440853907f61e1c17c8a33134a00f430185cf049a18c2033ccdd148a28bc5e38a430d8a2f5c64c8b11194e28d4295806714ca24a40058641059228e425f8e8303ae39847588e4d1b02363433587f90cde0874520488394621bec2508499116629021e7ca3114821594441424d8cc216241d7866713da27f40ba421d94621bec6ff8565115e0a3c08f850f11d2232446885570a7236fc4088a271401019e4e6863d0ef6334c57b8cbd18ce019c6578b0518bd031e51c87c7147a326451a89cd122229140df89cd0c7a28bc0518bd71486029c05486c50932221410e8139133a07fc25b84bb0762317c09780c718ce2bdc161824d0eba0f3c085491191c6328c26e8c4a8b2f175c2cb48c5948a28e451780a31486029c05486c5146e22143e3821d037e12640fd813903ba075402b81ff025e1664040808502560e5c09147c7947228bc05280a31462290c52280a701521b1416e84af0f8e28e451784af0152029405180a71486291436282dd146228f44628a3b148222bc147850f148228d438c88c90a711f1e51b81b70932257c51e88c514761f1c3b98af911ae28c429c8a4111921f5c5194067939a18f45218c6703fa317c3ae843700cd220e24c84a1146222bc147850f0df6148438c8882916722bc2b2828f0a42143c441c5d71192220a442ca45036e049a147ca310df60a3a441ca310df62b322dcca431196266c2dc486786a628fc1aa87ff110d212e4cd892c8fcf043415944d589aa2912003cde91bd60d040038af08fc71594457817c8f1329fc2da4127948a126420b4083824e020a3b8c1af089e2b52172ca3d05b210dc172878882e70bb40b946a9932625d44b7458b922a2b3c4884533910a2bec4414507827e1b2a281c533146101d603a8a4480771b1401d8aaa89132bc46f543ed8e6a00121a3c4030fb1046e08d87e685f328bc51d83530d9e0b6405dc10300e202ea13fc403085e0fe2136ca3f09120d1c1974269894227d423b420d946e04ec28c41df930e242a07cc0f907960f4443341ab8ee628120d3c7150b15066e10b820c832f276c0c4c20104fd05ce13482b2828f007c0108a3d052a0b6413b8427028d056e51d8b1502b61a4434687710312094c52089d10b9e2c5451d872711a6245c0ad86910d1a1a2451b86030ee228e454384eb14fa141c13688931462212c27e84fb0e1a2b6c11687fd03be1f3c576817307b506263f184fb04d905ce521836b07da1cea0adca3b0ee628ec44989d1162a28ec0cd87270b9e234c48b870705f2140c0c4815b02e607142a588b282b7274439385cf11a6245c0c48b15032e152c0e2854902b60cf43f18a7d0f66212c520419b91a627240d583d8832f066c41f86a9034e065c1914b158fee2902564c4fb159109fe295827f146e000c39a81b09627232c47349f9946627e43be49eb93d61482370c1b9036e1b82549c72f06222a4c0e24b11846e273431e4745815200bc3a24b0f948a125c52284bb036e11da23dc2e708f50d463c1878506a12c3642682249617180c4cd896e8dfb06dc51a8c990df9131610b84c480eb234c03a477d9466180c3d2877c9603112c00181048eeb28cc2e7897f15520ed43ba4aff8fe629f257ec231040916562ca8a4495bf12844fa841695ab23242a04a09946e32bc2958a089577291417384128b2b1ae403ac9d10a9d01b603680750b2915e652282e7124909b651d88930af109261368249065d2aa62e7897f03052a6e522848506da0e6a548ca2f0182030c01e895083b301f42b281d894a7290c24c836d11dd1e263c481b0948f25fc10c4a03933609ca446ca39109210b229fca31046208ac446853e89ab27c426a8adf0ad528065098dc715fd268e20d8a531be924ee2b2818e89cb291446984e4925727d44794925948a2a4423a48f38fee234c52345558c062b7211dc23b009a06422a3c5470aaa150a401c8031465228621c842712e112862508a431402290243fc59f021a0ab2087ca3f01ca043c18887f70b55184651d82950c21215611b82411895208e51f8a2f14760d4c45044a3948628dc50184a284fb28bc01e827c866f0cdc51942f785ee28f236ec44f0db90a861508a3490272aec51942fb85f628fa3e8c85513451d16008892a8db7290c51b813310fe022c3c6465990aa24920b0c161146518b658087d08adf202432c421b86e60e041b6882304351506467874485e3056c2a04013852a0bc2007c00f002511be36d8a3e881f18b420741bb86fe06ec4274417948a105c237454f948a15bc57e854e8527) (ReplayFast.packedGroup 6 0xc222e3cc990fd1032e4f088010196130c2e34339947e09bc2428338866328fc137848506612a2e1aa888a8127024c51b492988f6272220dc41b1ca51fd654687f512512a1e65c88a48e9313f43a44a4f892a12445274a7f86c203aa265ca43084e132a46cc8d9147d29e610e8c9b0ef522ce6b988b281830e1c060419b896e066a530c1c11085292e56884f8945b35d42824a2185ce22f244cc1bd10850ece52183b3155e0eda0b9c173147515de4c389dd113215da3bcca3901461de250bca1f10e617ea44fc4b3113d08f611e8a44942b28e41058a8b0a99284e73889471ce512ae2558a3b05ea28f2064c0c9147903c6078866e941b185c4628c4c929b317c4a64a0b925203c66c08d88813f28c403d804d0606027c07849df852e06b22bfca3b05da15fa158ca3b0ff60ac24cac6ef04050fe625f837307f1247648e8a0c8c2f185c53089df132a1492452cc99146a26d4452852b19621fa235bc6b7031e286a23ac4b313a211d2504c4f7060d125e24984970ff528160b0853109db071436584ec94030b6401a86ce8837106c5808df293e7312c10a49cd9486109c39d49b38dde0b5c26749b19482156c4d94187959228ea0c0c181030e15d229bc5370f4926be401883c934b291425f8884933313ec1d649898a4a1fa22cec727112616724b9c80b1101257e03e85610ac628c451b822d036e07524abc7ff14f9085610a8a6113be2654547494d8bba319c4ef88c5189a2a3a49dc4fb0985137616584dc8ecb1f8c4018641043a1d92496c7e31006190441e876485fb0bf4521420d841a290a494cda5142524666d28a148cdf369433749159b462852335c9290cd523a64948d8e8f6f1edc33548b38f6e363a15fccd1057d22966688a2c90ab2154653485790aa32a2005c855001508de11b8ca6900708dc65447e3846e002a30cc8030c31186e401861a8fa3200c6524617939a185a31ec9cd0c79085610a86168edf261c3b742f985f206ba1f1c3e31471069e50d81a68b8b17144874249849228fa150c7d1054110ce2198a408e8b1f8c52046ab8d5628ba29fc2330a7d0a5e14b87448f9726c4522440f8aba103a178c2f1146d004e0098a3a801f058c00747c79482217c39c843e8f3b13f43d0879d05f513c65188bd90f8613c23b7c5cf0d961c9c4f089168a831dbc40385408f8b0c04189479f98ce2b44530469d8f3e131a26ec6410d390a662b48c4b053213722b4c8e919ba15a4654825114ca32643bd476594ca094234ec8b304a11a5630186779306188e3b989688bbb085431e421d946e32bc295821c8b7709e4123457f84d6146a2b4c00b195219022afc87b15fd136e4e6863d046e002c66e82a90c823264653401d803e008400e84a113fe111a265ca4306d609da24ec93d12e511ee3fb8a4086b313cc23d4309861228ca060ca2f0a1a0d6406041298252095c1b088a488f7292c56b4103820603d447140799462028c116807888db258c1a844679462028c0754461807a15ea22bc9e10f8d10ce2b288af0ae1105627e84b487db276c42b876507d9103e2a586d710c615fa126c24d146d101651a854b0ad10ef6385849c834f06bc2e181a68587285c6c0862283fb07f451b81b714710b061af8433099507f651c846708da1184235845703fa1dcc160847b03962452160c1fd146a11b43c38a3b05860b0452042c39486005412e810d0f0a24f411285dd0c0a255c50542c19012262451a41fd8586205451a846d038206fc0fe81ad08d606e43c382c11486231c51f892b14810b0e3b98a3a858327cc2f188df0f96266c51f88c70b7610120feca35036e28bc2368457037202a40fe86950abe234437d8387147e0ef43b98a3b005e0d4c4e882df066228cc137860309b507f65208a35037206dc6578bc7139a18f411b800b0a56191464c8ca7197a334c5ec8a2f14621f0c0fe8af706e20b246258803058624a43358a33099a00440e08dff123205bc4248cdd1d06317c20a87730fe228ec6b58a6b1b021f1450a82f51b9219bc6f186a10cee37e416a82c71ba60b046fa841b05a22b9c72a8e6b0d3a103c5518e60923328bc3818773147524563c182a29223290c13c899c920328c4457828e913f274449245c58b8a227c38d81ae91d308dc4e6863c84ff0a540b3827e91c729e451848cf8dde15320ccc0f301ca03a40ce89190332228c4a6449f821a18421d2c22d084e0d7c24f83a48f8b36043e247f99b0228f4335866d14421eda3e2c9291b1a1fe2306c60d0f0a1f12462cc5f099a0f22459c77b14c9220e64c877a87c721244d741e38f0e26641f184c6820b078c0824489891237a213bca4304ee0f0c39d466b8cd636046c64757802a04a45218a4111961d5a427cc990ef514964e685248da327b436846fd8e4624cc2c545b19472337437e8a2c8793319c530437194ca0afc37e8cda858728d464c82c3145a28240db8cda853716c43b4411b86e2046a0e4ca3b05360f220e3c1c9038e06423d4c36d0f510886110822f149d1f1e46787de888728fc3f984428e2f29cc49145db8ee624f451e8a3b03ae231c0d64347852a0d1a1e7c0dd14621bec3e488af12750be639c87170bb5093637d85650a41087665e8cd28273130c56d412f8a66221c405893c818f1dcc57c4067948a28e43e381bf145e028c52180a701521b14097806704a6))) (q (ReplayFast.packedGroup 6 0x1b4379809311f20c2c22c830d0cf61064076836106ba01f40a284870772094c16681370b6a2b5c16e88b9147600ac01e8773130624440c081e10ef9024e51f8a3914860db42428dd31b7e33745ec8a31189608542ee88030466028c036832b19321dec53284dd194600fc54a8a9b153219ac20e84bb096e28f437980ef0922024c6b48aaf0cea35cc48d8a370a5632bc6ff83e91cc23a0c3e18d811b1229746e38ddd0fc60b54163868f0d3e07c42e4862f1cf629b45728629143e276c5e3861a81271bbc21b8a31009a28fc2428a330466028c1a9826f04ba1fec0598ad7083204dc08b835d0c0606442e8840d0cd2087a036ca3d147e28e4521836d090a374c01f8dff096e12ec54a83e91cc23a0c6df8bd90bba28c462582151006190451987c319ba2c440b18165147635a416e877313060aa42e38a9b01de1f345328a3709221edc20e8d81178e1f4454c8aaf1ae619d40498a43086e28c411980a31b1229746ca8d97003e006c11482bd05721b24424806d158e06a455940939b8e37743f182d511e20b1c347869f03e217243178e7b14da214c6f48deb10da21cc2cb89f8807f290458a8a311472028c51d80931462290c51c80a3147e06ac51e823f086e01341198b15146628ec4c1877306da3a0c6c0803f1b0228fc51c8a4306da12146e98dbf17b228c462582150ad233742ee8803014632643bd8a65162a35a43db841d1946221454c8aaf0cea35cc65781ab147a14ac1f48e611d061f0c0b1816505ba15e41328dff066622344ed8bc70c3500fe3bc86f3117a085c0df8dff057623e422e82dd154a0bf43e0841906ba05142438253059a10fc050803f007a24440c081e10ef90aee6b48cdd17b228c462582151472028c64c8ca3147e290c1b68885153235cc6c48dd31b7e15a42ee88030ef629943db841d155e19d4657823f035614ac1f48e610bee246c52e8dc71bba1f8c16a82c70d1e1a7c14385c90c5e39ec53688531bd2223456889db05761fa2446cd69147628446e38ddd0fc60b54163868f0d3e0a1c2e4862f1cf629b44298ae51bd6241450b86288357121451c8a3711821ea4185888c812706ac1488092962b28c451c8233148628f4510ca3f147200344638b1114410086625813f178e186c4ed80211b8e37743f182d5089a1a3c34f82870b9218bc73d8a6d10a6145c22546bf8d1e252220dce61148639ec73e8e711ce61e3c73283d708351af635e86bf0ae1027e04f88aa9453289c514485190a2172256bc00d147e0b7456b4b1182c6003451f88c705ba2b544244aed8b9207c2514cdc70695200634f88008f5b1724143429d853a1eb21a5c6751bba1a043f1834a866328fc1a983309427003c4ef48a79bba03a4524434b8d1e0b545144131876e04c44534335947e01c41a58334914f06c41a288a692931a7c73d880190020a1a39ec69f05aa1cf414348018c5e172239ec73d0b911a96729894887a328cc22583d110011a4e3528e7885a30b443494a0585a239aa458c8b10d2525264588e6a8fc7378c6fc46759bc219d2322cde11bf1002e005864485970b2c32246418fc6190248ec00b0c8118ee757863a8c673abc319469f9d621a7a30cceb10c75172675886328a870e1c2a1415982b22902140c2811475122e268848a8adf128448e406180c2291202dc05b147d0f3e2e48a3485231a242b740db852228da069c0d301b60f3a1a3c36b068d056e4bf815a880312e420042978fa21862006c00d052d1fd63fa8a3c8fa3185c3e84227948604ec3c683c1086e108417782f3044e0832488ca43086e2bb233dca4301f210dc17e81310f1919e620e86728b9b290c1be891087a3112c33c867a87971c944a4890a82c304fc298816103890bc62e682f112150b061e883cb0eb908fe24a823f05810ade51f835304de0adc4c2c2d90ff601c4136429f9122222a0b5c04d02d60a7c05048c1946e04ec46048ab94861b1448881ac8e1728cc11c8245104626142bd813f04f916f61a088aa891716f448941c9947609bc0e4442f827e2812200c40109160d5c26243f982ce10bc14f83f8896712cc2f743d18eba0f4408543bd9212284c12d870a800b39c4739878f07ae0012065ca3b064a28fc39389e1112625f426180cb07792c166578620921f2f1c2d2448d91aa12323b0c111003e243a23dc0f3152d0e2e1c587608193276c010cd750ad9007e010801f019103a607280e90955044608881130955006e00c801b0191056651b847b13ea05622cec59d14752c066b48a110a0a2462427c803109e0dc2487c5350c351c2e7388e73121220444a385a285231b5c14840bb817628ba329c8c713bd0fb65e38525145e1fa41f646478c8e194c4b7452d9d6214b2382c38111a6105a140c9e10e4e1c2c44987f30e0a1c3414046e5921e060c0af45c98dca1724267406180c2045a57dc2c31b8d2a1e6588a86953f055c0e242bf857e14ac54f42bf94ae0afa57cca5d1231236651f87f711b12bde14e836e8b7b162c25985bc95e325f4261896895db2a9422345c799321dea15fccb11972171c15f467b8cf6112a2b7c9d10add016e137848500b52b5e4ef8ad5947e0d4c03783308feb29c43fa4acf9bd20d246f54acd95a22292564c1e913b52abe6b98aa0950f295c543444594ae111233dc67b0911189e31386a2954323a450548018b92) (q (ReplayFast.packedGroup 6 0x28e451b88c1036e17341f141358a56003c52085291ba628c451e8a43047e0bd451c8cdd17b2312c10a85dd100632643bd8a6509ba39840438a330466028c3e181351c9a25fc5e38297136a19ac6c08a7114d219c40a988bd0a9a233c0b4821704222b4c4098951116a130c6ff84fb0d02289c48a852c82a728f417a8a39148628c462587c317b233740db81bf0382028432989151bfe36f40a4c6811b8e01fa09ac52b001e29042948dd3146228f4521823f1472003466e8bd9189608542ee880319321dec53284dd194610dc73080870466028c3e1836d07d237fc09488bd0a9a058c10b821101f605145e38dbd0a3a32bc54c861b0cd6276c20e8d750ce223a4505875905aa0b1c347869f050e17243178e7b14da214c6ee8dc70ad904a6521836d146208fc51c800d086e021c026823301460b9c094827904ba03dc179803508ba017c24383b103420f040c28763065504a6521836d146208fc51c800d086e021c11980a305ce09e412e845d08a6244424383b101ea0f041df80ed0ec6015c1958185049e05142068a1c81f7121416e892481df290c09d84990a3a02644fd40939466173c4f084e9012502e651985cf13c2232c4bf842e81671b54512409394660ed44bf8160808f01fc4298e4d14da0fa435f400f948228e451882330146003c0b38047097e0f6c1488a36808f011c52040879462028c1ae80fb0831011e0078a39097e059c51e8a3101461d540e08233063a14ec1ed8a37147e011c0078a39097e059c51880a30eaa08cc04381b906560f6c51b89ff1466178c04985630be61d0436b88cb13fe1cbc365873f1095011e51d804713be098416e84ad0ead024e2a083b5130e25442f084fb0ee1021e51e8a3312fe180c6e98dbf17b228c462582150bba200c51c800f02ce12fc44180a30eaa0dc42b485b10cd6107451f8233063a070452186531ad22abc33a8d730de60cac10b823f01260f6c51b852b195e32643e18cdd010e374c5208a39014612fc3aa81c104660c746ff853b009a28cc2e78a431cc2059c19586ef12a204fc133803d089605ac45c875905ba0dbc46382d51c9a284416389e31162371c73d8ddd0c32214c42881f0801f28fc5188a33147208cc051800f0b9e25fc05c89d111a6137c489810d01660a4452040b3946e06dc07786f3065610b40cd84bb08c6116c2328451016604d451e8a41083203b42f289f106c201f43468691101e04a209aca371462290c09d8a3d0f1a10641ae83cc817302e44658a3312fe2c2a094c93d0ca903be0de88d3146625fc51c81690f9a21244a98783148228f44d48aa30b99033e34787590e7902e605c8a43027628c4519897f147208cc05180cf065628f402684370322180c3348218819f02e45188a3f037a28e40b18165115628f205cc0b9119628cc4bf8b0a817328c46e98a4119ba2f642ee8c4b042a200c10e8a65146e14ac3b28caf001e39346df87c3178e1f4454c866b083a32645e38dff1cc23a0c6df8a3118961f0c5ec8cdd0c36276c6ba88e9141619d434080b919ba2f645188c4b178e1f0c30d89db0fe102e66e38ddd0fc60b544f1869b08361f92049ca31014639c445a80f906ba1062043c9db178e186a03fcdd3148239846ee87e305aa278c34d841b100100fe519897f0b9e1bbc0f98951027e227c27d8041007e1c6c3918a1b0e5e135a01fc97f0b9e239c485838111ae2354261814915de23242b1817d02bd003e520803f147e28c45198a390466028c03f880913e2237c51e8087036e06f404986f3065610b40cd84bb08c61194007803f14662ba403f400f94760d4c19880cf0172003c064899b0d9e1e1c4b840cf9462013451f84850466028c137838915ae02cc0944093807e28c4519807f1472021c51f81bd11be05a4424800112fe254c4d48aa2810f01fc1488a3680ff28cc301803f00fe28cc51d89830ee61f8203fc03f147e12145188a33147208cc051835304de28f4026800d01261bcc195807f085a06f403c84bb010e23e418582dd08b2284c0eb813505b2033c3c38773127a20cc367895f036202e405a82490652095a067ca33007e266c4658970810f28c451f81bd042e0034026826f06a6121411980a306620ce44ad80b30172033c24b825706ba20b420682ab13061c7a03fca39146208cc05180930656085c3798a3d00da00340268a3f04de0d4c01f848500fe0c2c18682e7142622f425d80c9010e1e1c3b988330d9e02e405a832f04ae109402c835d03620d0c4164087946625fc46584c680ff28fc1378353090a28c4051833915aa016c4ad80b3019e095c212835f010e01fa064ca3f04de0d4c4c240878946021c2534093947200fc519816912fe2b72036c04d147e28cc51c8233014610dc58888c706562b5c3778137022e180c0c885d10cd225fc2be403f948228e401f84b70976290c1b68a310466028c036845b01261bcc51e804d086e19ec20c835d028a121c28e825315ea28da060cde91bd60d041a48762814308546518a37195e2a64295861b0191024e01f806d08b6202451c84b70976290c1b68a3f146228cc11980a302d207d451e867b162210640768a3b06c201f43b989830cee2a2c445877f137226f435687db018215cc0be803d122217bc387800302a62a72036ca39007e12dc25d8a4306da28fc5188a330466028c51e804d086e) (ReplayFast.packedGroup 6 0x3a0c0b28a41001e22bc0748a3902ce29040db8a371bfe32646258241046e08742958caf0596337453282c9147a290c0e0884904f205943628e83037e10dc6e9800f0ca628fc6de85290c2e16c4335841d0ce203c451f88af15fd03c66b58d73155e1d6416a82c701e211740c583b081e329041488a4304ba393403f8dc70ad903a651d8aff017b28e40db8c991896090411b821d146e14ac65782cb19ba29941648d690f6e28ec30b85b11ae623a40788a41052237fc0008e611ba636fc55786751b02362405e81bf147e0b7451d8a3312fe29040db8a37052207040dc895b04ca121425083330c3e1d1443986fb0e1227e205ece4d0d0201fc6e38a5d003603a405e8a3312fe29040db8a370aca22bc739878f02fe02844fc85810aad0896730807f05aa371c4f18a110d361a7c4ed82870c3617245f7862f077a39ea10fc7f114ba1d844ed42119c9a1e020acc159146d06ae51988e7127618220d0c94b05e1066e4b6816a830b0c5c05c41598d1205620c0c0fd119a2ac430387b482fb142c73b86930f1e2a9a0bdca410aca1d142f540b98e8a187c51985cf130629042b28631027e15f427d872f017217cc0a78a9e82d718643d6415b94860db42358e4d00fd054e52087f315be207430f40479cc2290c6e987f50eb20b541638dc71bba011a0a1c14304fa15ea09ac387065d04a6090811d0b0d03f62c7897a81eb14c43ba40e78bfa089206cc38115b503463da8aac819f17f42e940bd820a033a05cca41129e0364261872f05f21d14357843c81431f5c15140219472058c0df88bc801f28e400784bf004228cc4bf88cb1615027e44a86ed11c9003e0078a41004228cc3f9809f1476224c3b98a3b13c2232c39387070e1a1dba04fc00f148228f43f98a391462028c1198021001a027c519897f0141027e19583db117a1bbc51b81b9063e027a050ca3902d2059c56e8020813f28cc56983b50171014e5218a37118222aa010ca33004228ec4c18a3900a612fc3b984c71472014c25b8a43147a12ec51880a3001e008451d8a4115fe0d8420c80f901fa039c03e87f30ee6224c5198983086e01341c0867b0a3a128451b840f0b3a1c1c0bd82c505ed014e0078a41146228cc0108a3b130628e451e8233014605ac3b984ef013e008451d8a3d0ee6003c4498a311472028c0b58a3313061f3402985cf13c21c9c0c3870711aa1efc3168a1b0e5e2baa04fc32b117a1bbc0dc8aff115a28ec2e7859d049611ca029c00f148228f43f980211476224c2948dd317b217745188c4b042a200c66e8c9909ba1dec5328d690f6e328c51c816502c6027c54c8d7311d203c43388caf02ce3a0c52183e9014605ac2958a331cc21f0c4f0815b0e4e2f1c30d89db160228443ac84090e1a00f46c08dff05aa0b1c347869f050e17243178e7b14da214c6ee8dc71b9236f450f80fb0bf607cc07a80c4804328e451e800d148610dc0438a31009a08cc0518021152a12ec25b80d1147200846ff84bf1d0612dc25d800f148214a46e98a3d05ea28c466e8bd9189608542ee880319321dec53284dd148610dc7308087146608cc05187c30a5604a472685cf13c225fc1488bc71b021fe414b89b514e229a43388681017a28e46ff8a3d05ea2f642ee8a31189608544018cdd09ba1dec53287f91b0229c453486710d022f1c25f8e83096e12ec7308a430f86058c0fa80530d1e1a7c0f885c90c5e39ec4f182d50eb21fd448a8dbd014206f432940bd8de60cac45a86ef132e1a3c202869f03e217243178e7b13c60b543ac87f5122a36f40508a27106201e405e88a31215034651b88c1108a04ec03c85cd09321b1407788490cf61e34179803500be0cac068879a80a710dc518804d0466028c7388e7301f20f5c076850d006e014c4ef838905b216ea094ca4307d20db42958a39004237fc25f8e83096e12ec0078a410a52374c51e82f5146233745ec8c4b042a17744018c990ef6299426e84371cc2021c11980a30f860a445e38297136a19ac6c08a7114d219c409486f3065605144cb851d195e028430d891513b61d6416a82c70d1e1a7c0f885c90c5e39ec53688531bba371c6e48dbd14d6209c57f836101ce1064171807d0cf6094c25084488253003c2948a3d05ea33745ec8a31189608542ee88030ef6299426e87c3178e0a5c4da866b1b0229c4534867114860fa451c8dff097e3a0c00684371cc2028c0b181f5013e32bc050861b122a276c3ac82d5058e1a3c34f81f10b9218bc73d8a6d10a637746e38dc91b7a29ac17482a5054e157a04fca4306da10dc13b8a53013d00865208a39147a28c4051816b052204a466e8bd91462312c10a85dd100632643bd8a6509ba28e40518a3d02d614ac3e1800f146600845e38297136a19ac520829112fe27842e78e4d0a52374c0068a43010e08cc0dc81b7037e07041738caf0ca61b141c4800104f2186c6de89db083a35d433888e902a63a0c0b387d90de60cac25886ef090e0f2c04941298eaa3a0c09a4021946228e40518a3d02d6290c11f800f05ea003466e8bd9086e021c11987c306da04a413f8dff117a15344678e8302d2058c10b8211028a147452085291ba6312c10a85dd100632643bd8a6509ba328c54c866b1b0229c45348671195e290c1f4852b1cc228cc2e7897f05222f1c07d80a11b7a2454010416b9486))))) (q (q (q (ReplayFast.packedGroup 6 0xa4464c8ca3153219ac20e80ab1ad62abc33a86811ae628ec519897f0b9e227c118800f0aca22bc377812901721a1c0208adf06f23a0c03f8dc70ad90106020897f148215944f5861f0e8a10cc0a781c50bd2055c0bb83b5148d018610180a5014e12bc29f86c503ae018456f8acb13d610cc46685e902ae05dc34383b5035e04542c440e98a1605aa062ca33076a25fc2e786ef12a2063c50d84c301e902ae519807312fe290c008889f147200fc45e8233045608c4520800f0aca28fc45780c5146625fc2e78a39046608c43778129015602e2062c203014a02a405388870d8a2b7c4f583af119a17a40ab86870f321c4a039ca39002200fc45e8223046a08ac520800f0aca28fc4578a3d148610dc1b684850d862b7c238849113d6202434487a3027a03f41298003076604c41df834c807f290400785651bfe36fc51f8011115e290c51e8cdd1472059c0b48163151228cc62580c51c9a227c2e7897f193201cc40380e9147228fc52180111482003c51e80c5052205a4457803f00ce081a074ca3b1ad6231c1a98653095e090c01b8207119e254409f84610186033407484990e0a122c0c186b702bd03a626d8241046e185c3bd8a650f6e10746518a4105223a0c6e98a991ae62abc33a868100fe371c2b64073947e290c0088a391482003c51e80c5146625fc2e7889f1512058c0b48565115e01cc51c8a43002229040078a3d018a05a4457803f040e029429c40739476231c1a98653095e07341218037040e233c0208a4712a204fc23080c3019a01cc25087050916060c486817102be0ea42d386850d6a10fc2a281770f7501ce519897f0c3e1d140a78073120e154c489890b0982235439640c5947228cc0b381651512058c0b48a3f115e288407d8a3b0bfa1dcc4c18b0d0c4502e651c8a3309ae03f439784a10e0a2aa2055c6870d0a06ac38d83b5035e018e27d8950802329040788011001e28ec4578afe809728ec4c188930ee60a04393862c802328fc51c81bf00220b740e5830b095e23e407480f1147625f451e81c1036e28dc0dc8a41001e28cc05c85cf13fa012c29d8937007a1bec30184ff12a218e4055858100c5012e66e8a39036e32646258241046e08745328a37148228fc008830b11f202e44fe89ed037e290c51e81c101d203c451d8a330aee173c16e804b095e37fc22e846912fa36fc6b4800f0c061c6430b85b11ae62abc062860307d6190c44880a112dd031652384ff0612149c01e86eb046a063445c80c50cfa1e341148e4d071e03fc1ab85f0815728ec3b98a41001e22bc47d40a191aa29ea031c4c3147615dc3b98a370bea0cf412580ab05f21c6c39784fd0ae9004651c8a41036e28dc1488a3f00ce018c00080f1147628e4520800f1466004440580a08023018c51f81811d0600420c0c00f148228f40788a3b1472290c0748a330b9e0df413c800112fa06dc51b8565037222bc21b829d06f604340c081850dde1de4102894b02b62ac425083170f620eec0ef8321064e2b020c2ca330b9e1dcc5208a370aca22bc0c2810d14662b140ef853112ca05fc48341818c0e02f63da85388023003c0788063002202f20adc233046228cc5208a370aca22bc0c04063947203c451d8a41001e28cc031880b100e0282031ccdd147206dc51b852b01e235a4625800f148228ec52187730c2e16c46b98dbf1ba6326465782cb0552090411b821d14ca1edc20e8aaf0cea37fc51f8291017212840318e4d0d0206841bc8e8302b6371c1c08a33047e06e40db8a370aca1bec0e180db095629746c48d80847f193c04a41a19ba636fc51c81b7146e14ac64c8caf059633740788d690552312c1208237043a29943db841d001e290451e8a3b148603a43b98bc70c2e16c455786751bfe28fc14880b90942018c726868113fa27b46b98a330aee0b9c379897d0aca22bc73083170f62120c23f823f046208cc11a8bd7123606846df8228834324dc015803d0216186c4ed8a111b8e37743f182d513c61a6c20d816b0a1607bc09281a1023d08fe51c81b7146e337464c8c4b048208dc10e8a6501e235a430b85b1155e35cc51e80e9147628cc2e782e70372149c377876d0a6212ac1148937007a0eb20f7c6c1020a1b8a085c10b03de16ba114cdd3036e28dc2958c99195e0b2c6b482a91896090411b821d14ca1edc20e86750d02290414881c1037e14ec741807f1b8e29746c48d80817328cc51c80e901e228ec4be87731482003c0db8a370aca06e445780b9046208cc07e88cd09fa04940d040b9946e28cc3b985270dde180c05c41a1824216043898574826328fc5218a4106da12143d884330c3e094c19a81a9026103c65208a39148606fc0e08a3d0ca628fc0db800f037200344ef8a3711a209e400086c5071222bc21b8a33076a03c405281a108ba0ec409e89ab127a02c2078ca331472290c0df81c1147a194c51f81b9036e28dc074800f11a2277c00083b5001a290413c86c5071222bc21b80f108ba0ec409e89ab0f6a24f405840f18002097400a810d01e1068652088af12fe278412e8015021a1b4c05840f193c228dc4688a410fe615944578a33076a25fc2e7879511ce1b4c48588d702fe241c06886ef03420712074ca39038221240008a43146606fc51e8a41001e03a43f9880b147e194c0508a3a81d328e40b381c11092) (q (ReplayFast.packedGroup 6 0x1044fe83bd01421a3c3ac82d513c639ec0b5850b1cee399472988531bba371c64c8bd7042a02aa020ca410aca1fcc457861f00820eba023ca39018a081a020c8170bd10076521836d007e003c5208bc71bfe28e40088061117a08cc5eb85dd045632bc11182350a5614a451e84371ba63374625821510061d9410e8a650082128400e8adf04d22a943ae8dbd090211f464c87d11236186c54c89db0cd635d420e8aa10ce21d6416a82c71b7a37fc521804714821fcc4578a7c808f28ec6b583470a0a3a0c52e807e8083337451c801100c222f4115823317ae17746258215100608745328765148600fc0078a41178e37fc11885650fe614a44578a3d086e374c4f5898d0c3e04f412983b307860f143ae87d1153219ac02080a5150a221c08f8a3b1ad611540ac83471ae636042b6841d1d0619c4023404199ba28e40088061117a08ac1198bd70bba312c10a8803043a29943b2803f001e29045e38a430aca27ac09e8a3d086e22bc4c6825307660f141e1875d0fa22a64335836d076212443f9861f1bfe32bc11182350a5614a46e98207132a326410b861b1236276c6ba88e914d219c40208a410fe622bc53e4041947635ac00683470a0a3a0c52e89150eb20b54163807f1b7a01044138825136e166203fca4307d229042948e611ba6371c6ee885314da0b4473d862f052205aa039c8d50fbd018601f800f14821fcc00888af147a290c21b8a3902d2058c544816500fe28e45198a8902c600fc00788d114821fcc00888af147a290c21b836d00c2173424c8365095e0c0412988cf086610fc35886bb08e617bc2e1881b127a11e2030ca41007e14a46e9800f1486004451c816302ca059c0208dbd19ba312c120807313ea326411b821d14ca185c3b28ca3153219ac20e86711bfe0fa47418e6100c235ac557875905aa0b1c347869f050e17243178e7b14da214c6ee8dc7144d01fe03f84a10172029c25786c504f2062c1d840b9946625fc2e789e11482159451c8207119e204c4cb840511aa235c53d881b105216d41e9890a80ff28cc4bf89e111a229043f988af09ee187c3a2807f014a221c40b86d3016101fe51c8207119e01fa030ca41115e0182039c00f1486004401f8a3902c605940b380411b7a0fa462582411d0629042948a3d1cc2374c66e80b91bfe01cc51d8d6b0c2e0bd426d8803043a29943db841d0ce20304257809101421d6416a82c70d1e1a7c14385c90c5e39ec53688531bba371c64c80aa8183290451c816915121fcc30f8745115e13dc10388cf00fd02e60078a41007e290c0088a3902c605940b380411b7a312c1208e830a52374c66e80b9148200fc3f9800f0e8a187c45784f71472290c0088a8902d2028c10388cf1466227c4cb85cf12fe206c40f890702c2245c34288d514f502e65eb821510061d9410e8a651bfe01cc6b587b7083a32643388ca31b022a645138291008d02ae6518a99144d02861208803043a299454687771b0101fe51989e1132e173c4bf81611036207c48386850142245a039c8af00c31fcc53e404186da2344520815301f6174c2c187850ed500fe0088a43147a28e451f80610082393466e8a39002228fc01f830d0616212445e822b04662f5c2ee8c4b042a200c10e8a650eca28cc65782350a5637fc6df8a43147a374c520800f052201cc4f689fd15be0dfc1bc84af0ca63a0c1038a3b1ad2326410b85770f6e328c20e8a99178e35cc55786750d0201fc1128dc70eb228446f48deb13b60d24085861a80e7010452082911c9a337451c8011147e00fc186830b109222f4115823317ae17746258215100608745328765195e003c2958dff1b7e290c51e8dd300e60dfc1bc86531d0635a464c87b71946107454c8d81178e35cc5578d890cea087c0a440738022003c51c8a3f007e0c341858849117a08ac520856513d604f451e8a43086e23e42198253076601041488233046237fc6df88af082e12440398a41115e02ac30f8a39117a08ac520856513d628cc4bf85cf046608c445786ef025205ec34386850a72160c3da84c30e36162c3e7864d029502ae10180a50a7101ce51d800d0ca6075c0398cdd147208cc5eb85dd0456312c10a8765100608745328d6b0f6e107451d843304a628cc4bf8a410522173c7268223046a08c42b288af148610dc6e986ef042e04a43fd8c9902f6328c3438a99155e19d434080ab0b061ed42618177144e162c6e38a0f00fe01147418295048d02ae520864d0a7d01ce10180a5119a1a1c2ed88fa80c328dc11585cd04f6126401088bd095e05a451982070e0a291c3218a068083003c51f803f11f229040088a4306da2b7c3a28a39061a0c2c42488bd045615944f5813d147a10dc219825307660f0c29a8235077e0ec422f8cdd04662f5c2ee8c4b042a200c10e8a650eca32bc2958dff1b7e374c1cb838f022e12bc32981ad040e35a41fc8c9901821edc7418ca3178e10746c08a990c3619c40238d7313b6284201fca3f1486004452080730522227c51c803f117a08cc118800f0aca22bc020880b100e03140338202808328cc039897f0b9e29041488a430022227c51c803f117a08cc1158231001e159451f88af147a02ac51d800d118e01840398e4d1bfe374c6df8cdd1472004401f88bd045608cc5eb85dd18960854401821d14ca1d9451f8a431482) (ReplayFast.packedGroup 6 0xac0078a41115e000c51c84bf00420044519897f0b9e2a5430f8745086600cc3c18a1b0506056c3a9820b0472091414286ef0e5a01040708a7b03261c2c411896113ba2432020ca3312fe173c1da814280672904457802112fe22042c08922803b003c52088af000628e425f8a3312fe180c00e402b801e29044578003147212fc0108011052215946df8a3f18960904519897f0b9e39346ff8e83152a39845218a3d1ba633740b48163151205940fa801d05ba28ec6b58bc705d20bd41a9865309b6185c01e8035039a090c03788030e1e130c3ed850d043a122c53180cd14ca05fc0b88d8117ae1edc54b8777083a1f445468a99145100862c186b2803b1dcc29c89690b02160c26140119472000c25b84bb152a003c52088af147a290c21b836d002228dc115813b09320d9428e8aab0a3201f40258a33147a28e40088a370456000c54a8a43086e0db424c813b0a320114555807d06ca094c42284bf001e29044578a3f007215c4010801d014a071c4438539110200cc01683550081008651f8a33147a28e40088a370456000c54a8a43086e0db424c813b0a320114555807d096e12ec28e80ff07820d941298421108a12fc0078a41115e15c42da801d038e1bcc10586030cd200cc0168145069a1bbc1a08369059a00ac36783090186174403780208097011452180ff04a628dc52087f315fe16d451d8865044e00d402f819f028a0d3c1b482cd0d9d01063c386ce8073202447c8a9a8043045c455401d947e12141b6816902c6059458882dd14760e6c4c189b90c450046007801111a228e452088af147a00742e68021014a12bc4f480b08043004452087f3001e22bc521836d147a10dc00e836504a610fc432885d10be15944c686bb13fa27b435e89b11472000c25b84bb0a3a03fc1e0813b045600e45198aff14762a54379820b028a1fec377834f06d202cc16d835d038a0644092811d0242180c284815d0a5e16a43a6401d9472000c25f800f148222bc0088cdd11a228f402584a1004229044578aff14761fcc2b28a4306da10dc00e8041026e1e22010cdbd14822bfc52183e90041012e51c8003097e003c52088af00222bfc66e88d10fe6290c1f48a3d0c3e01046de8020808f245c1e38876804329042948dd31ad6136c31e8c4b0c2e200c10e8a650f6e107433880cf1932328c54c8020808329044578aff14761fcc00e881d03ae24f423c40399466003c52080031472004446880cf147a22bc57f8a3b001a1594521836d096e12ec54a843702c607d40ff804106ca1474455825301fe2634288850d0d621aec01c84b30735010651c800f147a290c0088003097e29044578aff1476058c00e8dbd0c7a312c30b880311a2033c6b584db0a520fa46e98cdd043a29943db841d0ce2008454c8c99194500866b58a410a5237fc7418e611ba62abc3ac82d5058e1a3c34f81f1144e09c42e4401d801a29043f9848506a609bc32982dd00de02bc19d88650c3d004651f848514860db451c8003152a290400e8011101223e41cd401194860db451e8437003a0d941298a39002228fc2428a41001e22bc21987a3087e1ac435d80af00ce290c1b68a3d086e14741e0813b0932108451c822b147e121400184bf096e12ec54a800f148222bc379820b028a0d343778341008e045c16e8021039628ec3b985390b0228cc3018040808f17441c981350bd900760088a3f14820074023880900cd011e51c80a70152029451f8a41001e1594521836d00062a544578a3d086e14e44408a3b0f061e142ed80211436150c09b8599066211641c5401d802228fc2428a4306da28e400184b709762a540078a41115e28f421b86f3003a12840578aa511f2011c51f8485148228e400e80af1472000c25f8773001e290445788f90a72160c2c08a330c060102023ca3b06a609bc01080c9026e16641d883b908420e3412983c101fe051428d843f059a0d0441c4041827228ca00eca43147228f4520801d0082290400e8a39101628cc00184bf100e0ed4008800f0aca260c1ce80470462193c29040479472000c25f87731482202c5198807076a2a5410586ef007d010651d806d0042075c06988c8807f28cc09c84fb0c61008651f88c715ad007651c8a3d00060044379800f0c3e10cc129801d147628e400184bf0ee6003c52088af0a72160c2c08a331306248a00eca3f14860db425b84bb086e231c1a98ad7026e0ec41d98459028a0d0419c4011948628e40078a41115e28cc51e8b111476260c3b987cd11aa235c3da85390fae2322001c00f148222bc5218a3d1472004401f87f3003a28dc11585cd004222f45558845109212bc519807d039a014410388cf0082004451c8a3d003a28dc2e6822b004212bc1038a43155622f4424805100fa211424c813b007e003c52088af086e0db428c89c106ca0c040018253131a0e9c4dd885f062220ec3af404193c20b5c4bf80730082011c1c087750a961b9c4d9404793c228cc4bf807306362a0c4698939012501064f0898d09ee094c3ba838113390076520801d052200fc4f08e4d001e37fc51c801100c222f41198bd70bba08ac11888d10aca1fcc29488af1cc2290c51e8dd319ba28cc625804b0b9e25fc10a800d05ea200c3b2821d14ca01cc02380a5014e2a1444385450d8a35ac44a81530f6e36f420e86710d02))) (q (ReplayFast.packedGroup 6 0x28f421b8a451012022c3e584a113de279c2fc82530c061a543d789770c9e190c1b3802d010611e438088910f320c8c25a402d948604ec3c683c111de108421b8277147208ac5188079010e028c11d804d06060e9421482570ec600b430a80be801b000c52288d3147a28e40068003148a29040428a43013a04ec11584371012022c51987cb094227d42fc88ef0f1a09e40d988bd14b607740ea820d05b201f401a80450c06064404780a1006a290c21b8a41052a100c25e84b910f6012c15b40a18cee029c1a9809301421b3a053ca3f06a22b6a050c1e3055502760018a41148a28dc4fa84e480c31584030400993de002203fcde91bd60d144368ad100fd026640487ca8127043413785cf13a2137a045ca41147205a40b38a3300062914044c8d300ea250c56d4085948a202446f84d481071ed43a5408194662bcc24483d10cfe105203fc1890c4101de741894880db120426240618b02096202bc8af132101562e7897f09d9014e45787f310b5014637b85e6808325fc2aa403f932a204a01dc25b038900de625861680673a0c317402b927a0ed406840279cf6142a007c3c911c1000e51c800f036e09ec5198003119625fc585401d935e1e7a007c003148229dc00740119cfa066a001c0111472000c54a800f148222bc51e8a43086e28cc2e7897f003a1fcc57f89e100e6008451d800d004e07ec05181ff014e1b140198a3715562114455851d00ae1b1c04580810106048a013ca39147a000c0078a41115e007457f8a3b001a00444f08a3312fe173c54a8a43086e009c0158a37045604ec24c820b108a296c3778037039a152436283cf099e147407786e70796226a01bca3900062a540158a370456009c10584bf001e29044578011146600742e7897f13c201cc3f98021076a130c523864312dd00ce46889268057003c520801d115e1fcc01080111466173c4bf89e100e6234449340279472000c25f800f148222bc00e8aff147635ac26d8a3d05ea003462586170fe6008400889e10a520904519897f0b9e39346ff8e83152a290c21b8e611ba633740b18a8903ea009c0078a41003a22bc3f98021002228cc2e7897f13c201cc4688926804f28dc4d780531556211409d88ab14ca01f403b8037039a1edc013850d098636043c386d309a2281c3bb802b14d236f43388a8d0d021d6416a89e30d3600cc08486470ca214f2019ca6301de39ec23187e48057043451d843706a6194c4108833048615cc2da87db04a615ba00ec0111472000c54a8a3d148610dc00e8a370456173409d84991556211452d802b014607fc05480a7007612bc040851d0d8e0214045812b024500ae51c801d146e08ac521849900062a5409d8a5b108a28f451984bf086e00ac10580330ee628ec006803f039a1b140778603008a16dc523403f8f0a1e0c4bf83b50986291c321896e8067003c52088af008228e40018a95003a28dc115802b041612fc519897f1246037401f402b9472000c54a801d148628dc11584990276296c4228a3d0b9a28fc25f8a3312fe003c520843702d207d442481cd00de009c3b987851476130c1a98a070c8609d4387402782d228cc4bf88af0f9a036409c88d701de160c0978355004d007651f8a410522019c521801d147208ac0018a41001e28fc51985cf152a22bc51e8437005628ec0068051147e00740158a3b06a628f451c85cd0006003c0fa8849039a01bc5398a3312fe1f3446a803280a3082c37780510f061e1450d8a7301c207344058a7b0d8a0d941298433087e27b44fe86b1032613644ee860307d6291a028ca41115e010425f897f007e037449140418b0225ca01fc97f076a291c321896a805728e41158a33000612fc54a800f148222bc51e802b0ee617344bf88490f9a07340de80d3098500ae10586ef00561604405853880571dcc5198603007d00765208291147e019c00e8a41101629cc02086f3005628ec520801d100e28cc51c8003097e202c1da8a3f096e12ec5218a3d001e04e40288583042622d436082ef008a00d4083805f0d5a068c5234051805635ac26d8a391482000c25f8011052236fc62582411c9a37fc7418e611ba6337430b8803043a29943db841d1932328c54c8aaf06961e4a020ca3f147228f4521802b1476231c424806f00060d4c520801d100e202c0078a7303ea28cc4bf87cd11ae09d43e44033946625fc3e688d704ea1f22015ca41003a201c5198a39000612fc40583b5001e1dcc3eb8af0803b29041488a3f00ce003c52088af000628e425f802100220a442b28dbf147e312c1208a3312fe39346ff8e83096e12ec54a8a3d148610dc7308cdd00561bcc00e8a3b1ad6003417a8353118e136c01984a113da27f402080510f06360450d866d083a015407081cd0b02155c2a18a7b0d8a277c09b85990c2e02641d8808910060b04129821d087e29940c98777151a180c5e38a330b9e312c6e98a9106062f5c3e88a99144e371c1a58e73121205fc191890680ab1e0c3c38353146625fc2e78a390bb6130c1da824300de0c34548848b00aa0f343f7809d05c90146520800f115e000c51c84bf004228cc4bf88810b02248a020c033094228f45218a3f003a28ec4638a39001a003c001843700a229cc0e686c50082277a028ca41115e12fc0108a3312fe22042c08922808304dc1dc4033803a) (q (ReplayFast.packedGroup 6 0x29e453288b300160aa43db8a3119321f0c7308e4d148237fc5198c4b041613345e382330c3a044c00b801f0256060405f8ddd0d020b5406489e30f0202640b381f10b92059473b878f1022112c1088dbf02e1014638c897d023e1dcc4578a33041615dc30185cf0fae232429c84790b021ed444884c301ea1c6c4bb81a50e5e0714528832307d6168c028423b930e1f5c30084fb146225443f6423982622b4211bca4506f22692068cbd9129a317c42c80d10faa28aa102cafd040908d662f8524842b337410a4233995e28dc62f8c4b121d08ae51b872f038a1c6c3808439130e173c37d822b046606e434b8adf049a18dc18441718a56253438889b51ad2317c6258bc70b4a0a2c0c680c102e1082652281ef04120994185837a846728dc2b280db060a1d1a115ca7714861c6c380891704a60f1c43b83b3042712841094209930e072c27d82e7041108a651d89870e4e087a113c9870d721c5427d8660844b28dc2eb824d0df615943748ade83c728ec19281e2844713f455b421f9476224c1888abf1126152441f40c3946e157453b85e30a8227fc51889450186028c0dc8a1b119e266210ac9b503c9084e09e824c8423278444987270f2d005e51887c317b2337400b420f814607e2088c603133604420fcc22d036e1d3c46781f90f4d007e57c801f025d083600181b5140604444068afc84171d2451942078dea0fda102c733040505465208a31115e0c1c2ad841f065a21a40a8886f07d60fec32e85df0f6907fe524801f031907ee24282dd0f5107be522816f02da0b7457b8aba83cb253462f8a33189613345478a2a83c728ec51f87ff09ea113c21141df948a274445d85830b02165434687bc83bb291440480dc83af2f5c51883ed15a1003e625824102a61e44568800e838f1e843c5888a8387173c1d6898709fa1b920d1c9350b2d02be22580ae804f068c01340b191a202c449341b3806e24720d7c857123900de01b8856835727cc42b41a7888a22920d1c1691ced02c64cd80b080ef0b54536807682a71d6405f852902a50686726816a82fb0b540be417b82f6214a03fc0c110a601fc535417d858e05f20c7ca49031d067e518828f0a1e249a0cdc79102d5065e34782d513c6053c0ae85c903e1064e09d81430f2223f448181e51369049e1b6812682f704a46ee416b95f2052c0bd86811b7e1a3c294816a832305145578ad1150d063e16a8ddd058e214c0be418d945a2bea0a4c135134e0522088c4e1157a09ca00fc01f0222065a0a6c7811cee00ce34d8033029901de163807682f72be45248181017e05ea0a9cdbf149105360a9814d03e1062e06985d2830b39dc0b241819ba6052203bc69b00ed03860ab8a8d0eb20b541638a4d149237744298a6d0d36053c070828682f71a0416a817a82ff0b54060817d94da1a6c0a781f101c317240ae80e1006505ae3ac814f05aa05ac0f8417b93c622c40bbc16302ba2bb20b8c8b701d105ae4f1815d0b91044e15083591aea0952029c0f30226014a0b4c2d31caa21820b3ce7d0c3100ce73e803282cb39f428541639cf618620afce7b0869057673d803282b7395473241599ca61a9a0abcd7511d1054e7418a54829f3a0c34f414d9d06139a0a5ca690ce905263378674828b107433a414394d219c209dc66f0ce104de5348672826b19bc339413194ae148a097c2c3123104ae1618dc8825329746e4406580ca28ba092c625147903d653980f4800f2b3c00340ff906e03fa059c0b3094903661bc80d880af015c518412389e228c45ec87c30fa1002645f8008813f260404f41219396279c4e4411f9342156208eca3d1ce21b041d089e4815339ec05440e99cc239547328e7d0b3603a208bca33146a28fc4f085cf13ee05342674115948a272c4f38566821725d44c9849c820f210c1a34025948a274c344802481ff21fc2d540dd948a27d434480dc81fb198c333853681f728dc657852b0ecd03d638c84c305f103c636681a681df234c06340e1811e084206eca450ad62c0c2a840a19ca60284732863b03e205f431940d18fa232e2067c60b1501032642989cf0181031651f836d0932144c3e240c3946e157436b8292818318ac4d140bf8c261f8a056ca39015a1d3a05ccae3147902ce51d8403052a09ac17682b48163083c3e940ab98be02aa057c8530142394c0748e6503de1a4c00d8626815728cc62584cd131102a60f780e8801b39ec00640a79caa2812050ce7b0936106a018ca33089604140188516813b25fc301896e813322c434d849b1cc1023e1f4891e8117158c14940878c7a2832012ca4513ea0092026c857107900963fb8550801b22c44e34003800629144e8800d070201340018a45004a1a44346893c809b153c5204025804a2904519897f001a0e0451c87cd0456000c52289d10a9e06e4348804d117a03741f78922809b0e040dc8691117a0fbc32a4025800629144e8800d070228dc344854f14810036001800d010a2902006c003148a00344048a40801b290c0068003148a274451985cf09be0434469897f1226022c51c87cb047a1a0c25081b90d221a3451b822b027622f452d893d08760ee440c8603098e0f6401283f507c2190c28d858909f61ef2025c2f313a901164698ada805b0264522400d80062914469800d14761dcc5198983013a000c52080851486) (ReplayFast.packedGroup 6 0x12fc00080bd138611e43dc888b14621d3c1168a3303f2183c0b7816d09de1764520879d1306082c387831313b2267a05ec0bd0fe6290205ec001080602f451e82951466036400d8a4281b329141b984bf03de1f6205ec89308f228f45198d8100020bd46de8003195e291425f8a370a562f6410a8a310f8633746ff84cd148214a46e9801b14860fa464c8c5f18962a3c0d5894d14f229943fa875914e217743b2866b026e0b541638e610d1e28dc2958caf0fd2276c5268a491bba214c53680e90d4618a45e381248117180c4c1821b0e5602f44b5400180022902003cdbd155e1e446de8a3f0eb21914453848e8003000451d801b1465000651d8007148a03bc0008a3f000e00945228a37147a28cc0f184cb1466000451f8025146e291451d8a3d0fe6224c4ab84eb13060d8403c820b08ce299c46c4007800e036404580011486001c519812303c503660778a3a8117000451f8007146e022c39440cb946613f433287430015022e5198a3713ea1a2451d8a3f0fe6274c23788930ee623ac4aa872104161df44fc872f09f6022c2e04007948628ec0008a3f147a1fcc4498a3301d61dcc57f86031306036423c836112d610e406581150932001a08ac0011466045451b400780f2001a08ac60314761dcc51f8893064a061c2468926819728ec3b98a3f1126061c06540eb948628cc0758123022903ae00080ea824706dc25f8a33000228fc3f98a3b11261dcc4c1820b08f203141078a30822b28ec0008a3f036e12fc521849906f211dc14683250476130a075ca37147628fc5198893064a27843938987088604b43f98773124e2bfc42088fe800f119c02340019476001c0008ae9146500060038a3b000203ba05ec439008f23bc2234039800a13e2000c0391482001c51d8001017a290c51987d71176160440489d10b9e261c35c859503be1da44d4836b11121c6c1ee8046817b001c5208a3b000222ec0528039148612fc24c8097090a1ea4048830d108610c425f8007148228ec45d80a5146606dc5218499012e12143d48091061a210c4ca8379075a001c520880913a228ec45d85810fae1ae44c385cf03ee1dcc30180090f5e291c23c84390c6e18fc44887990c0a1b741f581ed122e251c43b40979176160451987d7115e07dc40489d10b9e261c35c85c50f7a060c34685ff0b7e2b8400581c5147a02062ad89ef0d1a17fc21e85cf14860de404b892104a625042da83e70dd6198c37c86de800328cc01c8a31045a028c52180071476020411680a3146612fc0db8499037a0c743a788cf02de210c0fd82dd0002227c382823b1352070a040c60314761dcc00381f7148220244e8807511a61ff40dc811513de2854523899f053e0faa031c9830c06274403a85cf03721a343488a1500c61ef201cca37000e0a44520400b844628ca003ca3b000e006c5194007947a002c51d8a41148a06dc5218007007208dc00180c711aa235c04c807917b228c45e388f711ea25f45298d6919ba317c3b98087035e0aa442b836d110a12dc2428b0f0932374c0338e611466312c10584cd0c0615dc2928d8112ce04c421c89931342299413b80810f6e1ddc3ae8123060619640c984470f2203ac05e8615036a1b6433040bd947637fc4bc821f15f2054c6df818e813322bc05e400b947a02640038dd30006398466e8a411ad228ec06388f1146e14ac657800b05521c6406388d5006e021c53c8a650f6e25f408f8a331896082c26686030aee165c11a8d81003e28ac3bb89b50f2204ec09a81ff02cb28cc2668a3117b21f0c11941358f2237fc097875902fa214c6ee812b031a287c6df8211095502665198007148a290c1b68a3b097e07bc4be8a3700ce290438c820b0c06026409a88af0fae232429c85810f6a03d4261822b0f5d04d60038a4307d239846e98d6919ba000c62f8067148a326442a821d14ca312c1208a33099a0f2451d8bc70a4a069c4598a370a5632bc05589db145a04bc52084bf03de25f408f820b0aee180c00f875900160aa43db81811bfe0b54163868f01321c645188bd9002e1f0c104812b119237740648a6d02e236fc4f082110452071407180f4813306d4102401f9466112c040893f0b2d001e51d8007131e1bfa00dc8cb10f1001e51e8cdd003e290c11b8a3b018e235c46a8a41146607fc51d8a43046e000c5198d811ad2133452080c7178e021c62f8037189614940988a650eee06cc15487b712fa180c2bb877312ce26844c98081041629140db84990e0a12dc25d8e611c9a37fc5188bd900f2048c3e186590f22374c0c98681000e36fc10888110269001e7308e4d155e1d6400382d50036278c360809902ed007e0018cdd146e32bc0b28087006e29e4532801e826b17ec0b54007828a3984521815302d629240be84d31bba001c429401f9ad214ac00582a90f6e28ec06388d50e3225f4520811f0ee628cc625820b0aee180c4b38d8113261ddc04081ff1ad228ec0018d810a5613345208bc7010e08d451589b50f22398462f8a3117b21f0c30e801f026a374c0d241ff915e1ed43eb88c90a7106967268dff0d021d6416a817d13c6214c04c8ddd029e07fc0f88dbf0b920844408815c82cb28dc5218a45148212fc1bc8165044a290451d805082cb374c51d897d0006291465784bf146e14ac5ec82151ad2337462f81ab129a)))) (q (q (ReplayFast.packedGroup 6 0x27847268003002232c451b84cd000228f417a8a410a5236f400d8d6b09b6291425f8cdd1bfe317c58985cb09361c946e98d810cda2b0c3408c4b048214944628a87145600dc41e8791057e29240038ddd05aa214c45886a502c60a1c2e481850f02056472f86a30c5229ac01581891932051c0eb402b99ba276c64c87e8803b29140088a37036e32c400184cd000228f417a8295148228fc2948dbd003635ac26d84bf19ba37fc62f84031ba60074000801b148228f40088a371ba629140db84bf0a020a54201857f1962000c26682f5147e14a46de8d6b09b633746ff8c5f1896090429288c5150e28ac42b883d057e2abc01587b70cf21d641f4849905aa0b1c18084771b021e445248ddd10a60b440298a6f0e6a08040c4851b0166217c08683550885014e6c08003099a317c51f8c4b0a4a291425f8c990fd20fa46e98001080606dc17a82950fe614a46de801b1ad633746ff89db14d618a435180a702c60a1c46583990b92004c28d8185178e0bbc0298805074a1d8a029ca3117ae2864088816908f6015200eca431cc20fa424c8c4b08ee326412085250fd223145438a2b003a0afc3db8aaf15861d6416a82c70d1e36043c88a491bba214c53680e90d4618a453589db14de0e6428d402b803635ac00184cd002233740008a45148228fc51e84bf189609044628c5f0a4a2a1c6de8857107a32c451582bf155e0a544cd8dd3080615fc17a852909b637fc72f8d810cda2b0c3c88a491446377416a82c710a629b434d808f13c2232c0b183ff050e17240c2815b0d4618a4535802b19321fa2015c9db198a331c0c486e701e60152013cc99015500460088e4d1bfe36f45208a3f0a52000400d8d6b09b628f417a8d810cda337400184cd148a12fc0138a43189609044628c5f0a4a2f1c01b813114ca1ddc54686790d0239844f085cf12fe01cc38c809f023e14ac64c81a70f22292451182d513c61a6c6e98ddd10a603a43c086a302ce18a41438a6b0b92276c0c28e711ce61e3c1e583d707aa1d742798bd911a20ef40158a92804f28fc4f085cf12fe01cc0018719013e047c30187f30bc62c4c4cd88cb040e1c944898931125e0c5428a8319110e12a42a580ea8023000c266806f004e29140018001147a0a544cd84030c06006c6b584db05ea3604336852b099a290451f85291b7a12fc66e8dff18be326442a8dd300a62b0c5188bd90f86028c4a6877b189629942928777034e2a343c8875914920b541638ddd10a600441f482d1011a312c3e18cdd0006317c5e38358811b29ac31486a3014e058c14385cf12fe17245e3818502d232bc2808499074a1fb437884770dde085c1cc84610561004651f85291bfe374c00082f51b7a006c6b58d81000613343018a451336014c5ec894d1932337462f8c4b0a4a069c3c88a491bba214c42a877b14ca1ddc546875905aa136c3368ac3058e28c42f189ff097e004465787ed0dde173c4bf85b9080a141a037cc4b0482231464c8a4307d239846ff8001147a374c5208a3f0a520bd46de8d81003635ac66e800318be291425f8c4b0a4a215c0988a650eee2a343ac82d509b619b456182c70d1e0a54201857f0a56069c3c88a491bba214c53680e90d4618a453589db0fd232bc0db85010932294c5e384770eba0d641cc8bd70026146c40283a505de1d8a013ca450006000451e801b1ad6136c17a8d810cda14ac2668a41147e14a46de84bf19ba37fc62f81b70dc232bc64c8a3117b21f0c2ee894d042a374c4278aaf0f222b0c3ac8a4905aa0b1c6ee885300220fa462582d10a4a1fa44ed8a6b0c521a8c0538163050e2f1c01385c88023374c2958003099a28fc2948dbd0036291425f8cdd1bfe317c72f8a6d0d36312c29287e913b629ac31486a302b6023c008405393fe1fcc37d88af00a6282201fc5cf12fe115c46580030c0612fc000804301620b9c51880a3007d010e38182890cad006e3b98a33017a28fc02182370036290a021ca45000202f451f8003099a36fc25f8cdd1bfe317c51b8caf0a5628f417a8043000228f414a8a37017a28fc52284bf080603643018a430bc6266c08a8983041a232c52080c313fe04044fc40439c9a261c30185770086261c52288cb0dfa290451b81a3130e12fc06189f88087290c730806706f2312c1058c990482215405588c50a4a08744ed8765034e29940ab866b151a290408f801f026e1a046e9875905aa278c34d8043044a014202fca45118e0d4c02f884314c201bc12180cd1521017e52288c706f20a5425f87d90e06101c1fe82e7082e023456f84950922293c2de861e80872f1c30182f5099a28fc1a98dbf14622f643e1811314923774054803505e603dc02189bf00be19a4523412385ce29843814115947e291413784bf02de05b416e8ad50856168425085d481531b0405440bd9466291408a80bd0e4e278425f85ad0b9e261c11d8a43121a08dc19284c2822b28cc51b852b195e02f439389e11c9a33740018c5f099a16b42e78987121a28f44b28c4b0196090446280370a4a29e43b28a2b14ca26d4335811511a21f5c2614115800600045e38c4b05ea398466e8dff18be28c45ec81650f86055c5208529042236044088a4d15f205246e987590d020b5434789e302c607c42e481850f02214c6ee8129193203ea075c7bb0ef902f652283731126) (q (ReplayFast.packedGroup 6 0x1fcc49384c311fe1c74039809504a6245c1b68439078e1cec1dd8213076d006e0038603147e29043f980390006317c5208007007e2f1c0d98037010e36040208a3f0fe6000451e84cd19ba01e442c813114ca09443fc80431c9a014c00d8c99034d006e0208e61147e14a46de8dd30035014e0518a630cb6152c4318997112e26fa021ccdd099a2f1c01b88590262299403c8a43148a12647308a3f0a52028c17a8dbd1bfe374c561801d1ad61ddc546875902fa214c6ee8a490f2232640d3403f947e29043f980070c0600e466e80031482001c5e38037043a29946c08001147a0bd4043863d0eca19b465780411cc228fc29487c30a5636f46ff80d1136a1fd433c803f0a56000c3e18caf178e03444da8d81149a059201fca49144605f44298dd31bb900e646888af14e6008409c401d8ee62bfc53f808a80370944008401781ee014a008cdff0cd60042009c603147e260c44980cb0f560312008cac30d021a3c0a781f10b9205744f182d50eb21fd46c0400f8d02065a003ccdd148a00046ff800318be12fc00d8d6b09b6001c1c0837307060e141bc8e4d095e290c72f849b001e0d4c0098a37196206dc0088a33189628c45eb84cd0b9e25340d58a8f03ca20f454382bf0f6e0fc41f983df0dfe25fc088899508c2326409f809b055e0ab43f4810d1626162c4f089331b7e06245208dd303222abc4ed8a3d08961a043ac818d05e61a3c16a8ddd13c602a2009c00f148a001c00d8001147a28cc1ef83f306f2290c001899b0bc60d4c1c18385095e0dcc25f860312fe010c25682e705ba090c10188bd00fa254411881cf0a421844250810d08ea2c4a008c4bf113202b2007ca45000e0de45218383070a12bc1b98381097e28fc4f0800f146e06dc51985cf147a180c1f983df12fe2c4c4ca813f066e1184086854b0a3e045c3f98a40801f28cc51f8a45000e0de4521838306e628f44cd83f3007d001e51980071482000400d8d6b09b6291425f8cdd1bfe000c62f84cd0b9e003c51b8cb1036e08dc20b8a431cbe374c2508a3d05ea00445188bd7115e04444a681ab107a29943db80131c9a126c4bf88cb02022a5c6c08777002e02946258a8f150e1e4457c818102a61a0416a868f13c6058c14385c9030a1e0400e8dbf149203045358bc709f1005e66e800f0006317c0008a450036001c51b84bf036e105c51e801117ae06ac4a6883d14ca35ac52082371486004c6c087770942232c080849b1c9a136c3db82f51ba6397c65885cf099a37fc64c8c4b151e2a1c3c88af90302054c34082d50d1e278c0b182870b9206143c08039119625fc4cd8603146216cc45787f3013e278427b8151002e0cda01ccdbf1492377403f401d8fe620ac4434013852a291425f81b7082e124c1a9840304de10040e489d700261764177816d044222f2008c295036e0d4c25f80a3037a08b440286f10e9e233c10b84970c1e210c13082b5056600f439b400f948a000400385cf00061334520801b1ad6136c25f8cdd1bfe317c2958011148639840338237195e326442a821d14ca1edc3018a3d05ea231c6258241118a1c444da88b3003a39344bf8d810f222be40c086811ba6003c16a89e30d36015437d88af044a159402f8a41000637fc66e8a45097e006c003801100ce290c11b8caf000228f417a801d1c9a25fc6e98e6118be326442a821d14ca35ac2958c4b0482231438889b5116636043c88af9001e0b544f184db0f6e0604340869b00aa22bc38c86030b9e1fcc4f080730071017e6df8a491bba017c0018603148a00042e784bf1bfe048c03480e501e6199409f877d148e233c01e88c280d3312c12088c50e2226d43c882f51492377405780ab13b5017e5eb8ab1151e188405740559ad614ac64c8c4b0482231438889b51b021e442668c5f14622f643e18a8f0fd2276c535812b1bba03240748bc715cd014e01a82f314bd00e646887b500be067a00ec2950806036200bc231119d00465228001000e12fc00881b7082e07440e988bd147a05bc0b6829505ba01a442182610ead00462958003099a2904000801b1ad6136c52284bf19ba37fc62f8caf14ee28c45ec87c30356085464c821d14ca1edc4598a3d05ea0044726849b003a004424d8e4d0002006c5208a3d05ea000c2958a7717b2291425f8caf146208546b58cdd18be06ac10e8a651166136c3db8c990f8613346ff8529178e02ac62589db002e044c0978129029202fc34082d51162360435088530d4a058c14385c9030a05646e98ae6803b36fc5578d810f2229240c080bf0d020b544588c4b151e1fa44ed8a6b01821a940b182870b9206140ac8dd3178e2b9a008c007148229dc52284bf1462028c00d8a3d0002100c1a9826f0c220724301801108260c2c1868843132a18c2008c26f052a06fc17382dd0ead001e5198001147a0bd45208a3f0a5236f400d8d6b09b6291425f8cdd1bfe000c62f84cd002232c400e8e4d000e290c7308c4b048214945e388c5150e28ac01b883d057e1edc55786790d0200ac5188bd71b021e445248a2305aa278c34d8dd31bba214c3c080e902ce1a8c14386290b9229ac01c8184805725fc51f89e10c06000425f8a43146e12642e781b7052a1fcc051822d100a1b6c3a788cf148e0f944fb8461027e02dc18880ff070e152c54887a506aa138a003c01d147e) (ReplayFast.packedGroup 6 0x66a010cbd7007209041e48857107a299451e82f5125a36043368a371962360400e8d6b0f221ddc6ff8a3d05ea2be40c08e6119320fb45358129017e05f40648dd31bb9007e66e800f0006317c6258241146613341e48857107a29940008007147a0bd44968d810cda00444bf85cf0c0639845208cb114622f643e1803914e2007c3778a4713ee04fc64c86670896374c0a18bc71b0237fc27c8a4d15f2054c0be88531bba29240948dbf14d6049404f84c915fd007e00180071466360466e800f18be312c12084cd0792215c41e8a6517b200e45388cb1146e28f403c8a3100020bd4496866d12fe180c008801b00ce29046ff8dd3148a06f43e18a43118e0bd47308353178e26fc27c8a6300de29340d0401d8ee6123406388d701321ed440585330f421f22008c007008228ca007ca3314820074457856500061bec6e98007023e006c02080671cc2290c4bf85cf0c06133438c800106a633745228c5f010e00dc51e82f5118e004406988c91b02007c54a80210e2e36fc0e680e30d0e160452c8a7b0132240402b888111c6151c2a181951ad6013c3c388111522014c26d80b50212040c0fa8173020a312c64c88b90362149411c81a702362994007401f8006001c00e86fb002229046c08bd70002291400d8041148628f417a8c5f178e06cc01b8087115e15946e9811f1cc225fc2e78603099a14ac66e8dff18962ac4292823914ca09443fc8023003e1bbc4fb8c9900d2069c6df8ac3005203840db8b04803f000c0038a41023e291400d804100ce00740008a3d1486231c00886fb12fe22bc2e786030aca2ac40118cdd18be2f1c0d9803717ae021c62585250472299412880d30ff2360417a8dd31cc21334295801f0e32034c46488af0aca1bec00081b9036e0b9c399802f0d5a0b7c52c80f5098607142d3896f01b6192c29e401f803e36fc5618c990051003e726800e805306cc1288525148a37fc0d380e113b60d643f48005195e003c0938e4c804737a46f5844b10d621c42cb893f064627da00fc719119222bc2b28a4513c22344493807306da049c56f82250ea100460008a450036001c00180411486019c520801d147a231c17a8c5f036600dc0438dd31cc225fc2e78603099a14ac66e8dff1b02008c62585250262299412887f9004236fc00886ef03ea04fc4fb8c990e06112c0d38ac30fea007c3ac89db02fa1fa44298caf1bba06f452481ad0d8a1e4445481bb1ad60e5c028401192fe00846df83530d5626fc64c8a63148a010452188c705ea39844bf8603099a14ac1a98dff034e29c43fa814b003e276c3f48caf037a01bc726801102d604143c880cb1ad5008e6c08001000e006c001804100ce290400e8a3d05ea317c01b80871ba63984521897f0b9e180c266852b19ba29146ff85690cda312c292813114ca008c66e8003099a021c62f80370002291400d80070082290c03383531482007451e8c4b0a4a04c45328d8105ea15a433688c71ba639844bf86030e3214ac6ff81b9036e06fc0e085b105ce32bc1c48c9914e2072c0178029009202ac46481f313b61aac4df86ad05be293453180d70fba2be40c0815314e6130c493807712de10e4170825311fe03c46df8a6b00a9008e02f86ef027e27dc64c844b034e29c40a180691b7e03844ed87e9195e2214093874f037a0e040118e4d12de003c21c811c80bf1c6400083530fda153446180d501be00f40178a91048618342c483870d8a232452c8adf0986017c126406f948612641b681a914a6011c45482d908720e240d6839d1069008645788d10fe6008438b40698dde22bc38c87f3132e101441781c50f8e29ea02fc63712dd015652480c0803b374c520800712fe173c0018603099a006c66e800118be28c45ec87c3129a06ac0d78bc7147a360442c82f50262299412887f9003a1bbc4a8813f13ee312c64c844b0cb20d645388a4d02862be400f8dbf132e2b4c4178a730e2e0464299401d99ba000c62f8bd9129a06bc26681ab1482001c5e388590262299412887f9000228f417a8d8114621f0c6e98c4b0cb229c402a8003000e33745208bc71462000400d80411486019c62583530d5626fc5318a3d05ea374c7308c9918be2f644a681af099a06ac42c813114ca09443fc8d8114621f0c32c8a710a52050c51e8a451bfe0d645268af902a605ac0be8e4d10a6377409480fb003a29aa02acdbf0fea052c00f8c9906b1007e6c0811f008239844bf85cf0c0637fc526815314920b54163817d02fe377453588530aee002c00f405386a60b7c03284610b121bb434c86350da20faa01fc66506e9007624c801c80373374001801b007e021c021cc5f1466312c2668525150d00fe00d8cb11b7a28fc0038cdd000237fc0018c5f148214a45198c4b099a01041208525079239845158857107a24b415f866b007e28f46c082f50fea19e46e98759008622bc57f8a3e808735ac3c88a491bba214c0be403f99ba312c120801b0006317c51984cd079224b442b883d1482001c51f8525196228ac15f866b178e010473085291b7a00045188bd90f86292c51e8d8105ea1fd452686791492288c51f85291bfe05f44298dd31bb900e66588c5f189607945478acc8037006c519400f9bfe19b43fa81450eb2003a00dca3f000e291400d8a3111a201044f085cf12fe29cc5218a4101a6))) (q (ReplayFast.packedGroup 6 0x265198a411462001c00485fd115e000400680411012180c0058a4306da003c51e88d313a225fc2e7829115b61aa41758a370f0e1e0c0fe849911de26a409087b3002618143ad87b514f61a2c4718867147e00440ba826f14ea118441980bb088d004e51b8a43027a24841e083bf071e0e5428d82f305de088428c401194860db451b849911de07f43c3800f147e0d4c242826f1066111c02d807104da119419786f100ba016419f81db045e20b2006ca41000e00440008a43001628f4519800d11a60e8c1bc8291146e004c5218291146e12644698a3312fe2c1c4e98ab51552173c04f87ff06f222bc2fe8009135200bc494868b02420cf4490808112821f3c3ba877d04b61bac1918141062a262a009ca310056231c01040119482001c4698015147a290c00584bf0002001c14a8011020e07341a3816d095e298400689d3000628cc30183790e5228dc24c81bd099623bc116807b0606233c18780ed002604f42fe8367138a24f41aa8037003202ca00accdd00060004521800b147a28cc2668c5f189609041e48857001a14940988a650a5212fc00382950022041c0e6834702da05bc20183e90ffe0bd41bc8e61053237fc5188bd7031613ac01a85fd146e32c40218d6b0afe2f1c24c88ef03f619ac4598dd30eba36f45468ac31b0213e43ac8a1f031a0b543158629089a214c351868f14da056c0c28e7702be07c40008a43001628f451984bf068e05b40b78a3703f636f46e98379093223bc0db8cb1000e00343ff84eb07d2003c4e984cd189639840e6801506aa0d3c4e2868d067a24a409e892107220f041df87a904422ae200ac00108060a542bf875d178e35ac17a8cdd1bfe000c62f801f1932102a008c09104c60052006c0011486002c51e8007147e231c0118a410002002c5218a3d001a001c4698a3312fe2c1c4e88a3f118e024c1a9829506f220241bb8a37036e126404b8833002205bc0b68843095e0b7400b40119486002c1bc8a3d0002000c5198603147e173c006897f000e27444698aa9160e20241bb8a3709320a540498353012e20cc00881b7118e12fc45e8231132a0294257874b1152257401f8a0e804728c40108a3705222902010c0a3097e06f4421874e802f01ac0144011920e04fc0f08a0f0045003651f88c7097e041c1868ad480172904003800d147e00946588a3710120d8c29489d31b7a02147308a4319ba000414c8dff0006317c5198c4b099a180c1208525079228ac543804d057e19ac00580071466180c0448a3d1466003451f8025146e00440068007146628fc236809f10120d8c4578009006a11e4426802d111e279c1f58020802328c403c8007001a28fc0128a37045a028c0428a4306d6109c30189d3000201d446981b9053628540238017148d002e726800b00ea234c4bf85cf011235ac0dc835115522ad45e38a3d1b020a54557808305ea1e4433c8a3117b201e452486810f86028c11681470022288c3478a151932062416a86ef0d420b3c4f1813f10a6028200bc669002d0086519860312fe173c085801b864615f2006c007003601d43468691127a202406e8a3713a21ff425081b911a628f40008353010a290c5198603012625fc4508089052a008466e80071012006c06e800318be312c1208a33099a0f240268a65000228f417a82991b0219b43018089052a25fc2e7809300ea1a34348893d196228dc7268353010a39845218dff0bfa22bc0ef802f073e35ac4198dbf0eee00742928a8d150e1e445248181017e1a0416a89e3001a1e040608a6b0092051c0138ac8804328c403c80a3045a018c50a8833004202e41ef86da8093312c64c81d68037006c0ee8a3680831dcc457884d0ee6202423c80e70d39006e0038a330c06006c044403d95b229aa00dc01b147900de521836b084e180c40488af006a1d2c04187690b1a16442c980470a32078409e865f0f4a1ce40bc81ec806b23ac47689630105006e000829504de100c025808514860dac2138a33000e202403a88d312fe274434686910ed224f402381e100f217f445782f900361df2017c0610fd500a640c802394861e344e6813311b900864ac849f12a1007e39a8201113a07a200eca3314c61b0403886650b120864032401b807a071c43a4011947e274c32d8a630a96218c087803505e6225c3f3400b947e1ffc192800b0746236c113400b8b9e28fc4c388930e4e002c17d400f86b6104425b806c800f0044520800f196228dc0038cdd000237fc0018c5f1466312c26686030b9e25fc12083c9147a360442b883d125a0bd43368a65003e00746b5877700361bbc4fb813f1932112c01180031466003c00d8c991482001c37789f712fe180c2e7813f0896291c3348cdd0002007c00e8a3d05ea00447308a371bfe005c0f58dd318be312c1208a33099a0f2442b883d14ca36046b58777125a19b4658852501562a1c3c88af90302276c3ac8a6b0041008e5eb80390f222be40c080230252075c53540239cc202fc0be88531ba63772010c17b02f9006e66e800f0006317c6258a33099a001c0008a410c06007c0088021000600040038a411466180c00f801d1ad6360451e897f099a312c00780110036019c66e8dff18be28dc52281bd04820f2442b883d14ca1ddc17a892d0cda290c4638e6106a626fc355852514c601bc5438dd31c9a) (q (ReplayFast.packedGroup 4 0x291c38780cd0db1003e03c800f1612239c08688330172058436d8463119d003e521849906da23bc50080468013001c00688d3098d000e0008a3d05ea001c14c800d0006002c00280a3147e28cc3018d810cda317c6258241099a0f240498a411b7e398466e8dff11a603bc148804502aa35ac02680110f0e299472688330eee2a346e98c99028a1a046df8d6b1b02000c62f8c4b048228cc26683c9009a29943bb8a8d1962173c51f801d0a4a2a1c3c8815314920b546ee89e300fe0532002ca331482002400388d312fe2c1c006860312a601143c189a913a20014494819d1462027c52189ad001628f40fe809d13421aa455485cf115e1a2c3ad85c1027a18dc324864b001e140c29e887d0ab6211c0ec81c504be0eac0f381410ef9003e2d1803a800b002400388d313a22aa400680030c0601143c180ef11ce1cb43988441147a0434000897f160e39345eb8a311cc2290c66e8dff14820bd46df80ef1ad63604266894d18be06ac6258a8f026229943bb8a8d0c0601143c38a3f06a6234c4bf89530f0626a414c866d013a268435489d110120a443d980390f22374c0c086811ad636044a6804d14ca1ddc5468cb1189600e43c88a4902a6377416a89e3000a24145798199006100162668c5f10a61e040198e770d260014351803d0c51) (ReplayFast.packedGroup 3 0x51c8a35145e28cc0038001019e27444cd88df0c0625fc24e88150d2216145204001948200040018353147e28cc04f8603000e1ffc4e9835506b600140518a3d001a290c00588d3052225fc02286a9013a173c4a98a370f0626844d4812111e600242a4875b0c6e291c3f685110976118c07c8920801328cc51f859f05fe217407e801a8007000c4bf8a32800729040078a37000e00243c28783135224ac001400f948228cc3018005045a002c5218499000e00243c28783135228f40fe87730f0e000c4e980a3001a000446982910b9e02740aa800f1466173c00382910c0626a4051800b0d161d6c09e863703aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008004000040080001000000000000000044000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008004000040080001000000000000000044000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008004000040080001000000000000000044000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 86, 90, 156, 175, 186, 206, 219, 229, 235, 250] 0x400082008004000040080001000000000000000044000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
