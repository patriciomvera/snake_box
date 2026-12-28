import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10960b264)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xd65a5348)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13be70280)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11b806)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xb214424809) (leaf 0x1398c2)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee5d53a8)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x15d6b3294)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be36c4f89b)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x10813f) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe2dbe24e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14585a)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc758730c)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13065927a)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xfcdf23e2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x16ced229c)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 53 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf61cc2d853)) (leaf 0x10817b)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x10de14426)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdcdb2362)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x144e82286)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc05792f0)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x128649276)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x12d82a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x14c868)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc728e3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x118e2a26c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe75c738c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x152e9e28e)) (leaf 0x1de3ac6786f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xcf597242)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x136e6627e)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x102dfe260)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x17aeee2a4)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(bitC h 60 0 3 (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [117, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 8 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x20230440841)) (.fork (leaf 0xfe1ec3986b) (leaf 0x2b5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x133836)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12581a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1428d4)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbc5712e0)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124e42274)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf25dd256)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x14b8e6)) (leaf 0x2023e47b8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c678c7)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x115623444)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x128820)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14685c)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xcb58f240)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x133e604be)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xffdf825e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x173ee02a0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3344e88d)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x110e1a268)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xdfdb824c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1448d8)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc3d802fe)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12c651278)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12e8ac)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x14d86a)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb355f2bc)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x138840)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xeadce252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1576a7290)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xd2d9e33a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x140850)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x105603262)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x181efc2a8)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 0 7 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 9 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfa1ec3986b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10a60d264)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd85a9248)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13de74282)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb956b236)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x122e3e272)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf05d9256)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x15e6b5568)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5b8b3)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x9611421803) (leaf 0x114621440)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe3dc024e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14ce9228a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x120890)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x132e5e27c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfedf625e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1706d929e)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 11 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023c440871)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1348b8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12689c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x145e84506)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11e88c)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a64d276)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf85e925a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1656c3298)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xb155b2b4)) (leaf 0x11018f)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11ae2e26e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1298a2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x148860)) (leaf 0x1ee3d4798d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd159b244)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x137e6827e)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x103e00260)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x17e6f52a6)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 9 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0xde1ac2784b)) (.fork (leaf 0xf61cc3585b) (leaf 0x2bd))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10ce12422)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdbdb035e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14267d4f8)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x11d80a)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x126645274)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x161ebc296)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c678cb)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0x107145) (leaf 0x11762726c)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe65c5388)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x15069928c)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xcd593242)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x134e624c2)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1308b0)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1776e72a2)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14227c4e89b)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x111e1c268)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe0dba24c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14968b288)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x11f88e)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13d84a)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xfbdf025c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1696cb594)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb5563234)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xd212423809) (leaf 0x11ee36270)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xecdd2254)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15a6ad292)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xd4da2246)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13ae6e280)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x106e06262)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1ee1dc39857) (leaf 0x1857032aa)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 52 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 10 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 24 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [57, 43, 123] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1021e43b839) (leaf 0x15787e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x109e0c264)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x124898)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x141852)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xb8569236)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xd216424809) (leaf 0x121e3c272)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12b826)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x15deb4566)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec568ab)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x113e2043e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe35bf24e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14c69128a)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc8589310)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13165b27a)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12f8ae)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x14f8ee)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xee1cc33863)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10e615428)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdd5b3364)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x145683504)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc157b2f4)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12964b276)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf75e725a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x164ec2298)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc738e3)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1378be)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe7dc838e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x153ea028e)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x122894)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13766727e)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1035ff260)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1538f6)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 4 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 51 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 15 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xde19c27847)) (.fork (leaf 0xfe1ec3983b) (leaf 0x2b9))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10c611266)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x141e7c284)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xbd5732e4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x125643484)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12c8a8)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x1616bb296)) (leaf 0x2023f46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668cb)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1368bc)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe5dc4250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14f69728c)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x121812)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1346614c0)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1005f93f0)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1518f2)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 50 5 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2dc4f897)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11161b268)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe05b924c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x148e8a288)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc4d82302)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12d653278)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xfb5ef25c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x168eca592)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb4561234)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xa212423809) (leaf 0x11de34270)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12a824)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x149862)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x123896)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x13a66d280)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x105e04406)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1558fa)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 1 2 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 39 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xf61cc1d833)) (.fork (leaf 0xfa1ec3983b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ae0e264)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd95ab248)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13ee76282)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xba56d236)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a844)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf15db256)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x15eeb656a)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a2334648c5)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xc611421803) (leaf 0x114e22442)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe45c124e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x14d69328a)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xca58d240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13365f4bc)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xff5f725e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1508f0)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 11 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023f44087d)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x110619268)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdf5b724c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x146685508)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xc357f23c)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf95eb25a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x165ec4298)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xb255d2b8)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11be3026e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe9dcc252)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1566a5290)) (leaf 0x1ee3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd1d9c336)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13866927e)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x131832)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1548f8)) (leaf 0xba16c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 5 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 9 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xb215c2a853)) (.fork (leaf 0xf61cc2d83b) (leaf 0x63e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10d613424)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xdc5b1360)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x142e7e4fa)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xbf57723a)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13b846)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf55e3258)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1626bd296)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b8d3)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xae12423843) (leaf 0x117e2826c)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe6dc638a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14785e)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xce595242)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13f8ce)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1025fd260)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x1528f4)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(finish h)⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 4 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c4e89b)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13583a)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12781e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x149e8c288)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc6d8623e)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12f65727a)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xfc5f13e0)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x14e8ec)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb6565234)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xb212422809) (leaf 0x11fe38270)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xeddd4254)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15b6af292)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xd5da4246)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x13b66f280)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1328b4)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x15687c)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 1 6 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 10 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1622b41882d)) (.fork (leaf 0x106a0b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x10960b414)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x124818)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13be704de)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb7d68236)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12163b272)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xeedd63aa)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x15deb4294)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee39c5b8a7)) (leaf 0x15623445883)) (.fork (.fork (leaf 0x1021041f839) (leaf 0x113e2026a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe2dbe37a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14be9028a)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc7d8830e)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x130e5a27a)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12f82e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x14f86e)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20238440861)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10e615266)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdd5b324a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x145683286)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc0d7a2f2)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x128e4a276)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12d8aa)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x10716d) (leaf 0x14c8e8)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3ac738e3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13783e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xe7dc8250)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15369f28e)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x122814)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x136e664ca)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x102dfe3fa)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x153876)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 15 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xbe15c27847)) (.fork (leaf 0xfe1ec3985b) (leaf 0x2b7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1338b6)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12589a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x14167b284)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xbcd722e2)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x125643274)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12c828)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x160eba296)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de39c678c7)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x18a15422843) (leaf 0x13683c)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1288a0)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1468dc)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0xcbd9031e)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xffdf83ee)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x151872)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 50 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(prev h 7 7 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be33c4f88f)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x110e1a432)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdfdb836e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x148689288)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc4581300)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x12ce52278)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xfadee25c)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x168eca29a)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11a804)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1388c0)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xeb5cf252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x157ea8290)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x123816)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1408d0)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x105e04262)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15587a)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xee1cc1b833)) (.fork (leaf 0xfa1ec3985b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10a60d418)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd8daa248)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13e675282)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb9d6c236)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12363f272)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf0dda256)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x15eeb6294)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc5b8b3)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xa611421803) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe3dc037e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14ce92522)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc9d8c240)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13365f27c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x150870)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 11 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023e440879)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10fe18268)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdedb624c)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x146685286)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc2d7e23c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x13c848)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf8dea25a)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1656c3584)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xb1d5c2b6)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11b62f26e)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe95cb252)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1488e0)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd1d9c244)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x137e684ce)) (leaf 0x1be36c4f85f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x103e003fe)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x154878)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 9 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c2884f)) (.fork (leaf 0xf61cc3583b) (leaf 0x2bf))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10d613266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xdc5b124a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x142e7e284)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x11d88a)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x126e46274)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf4de2258)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x161ebc576)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6a8d3)) (leaf 0x3182b04e09011a2284200c)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11762744c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe6dc6250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x10218428821) (leaf 0x150e9a28c)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xcdd94242)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13f84e)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x101dfc260)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x152874)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 50 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 70 [69, 72, 66, 78, 86, 6] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 8 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec4e89b)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x111e1c436)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe0dba372)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14968b514)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc658523e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13d8ca)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xfbdf03de)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14e86c)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xb5d64234)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xa212422809) (leaf 0x11f637270)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xed5d3254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15aeae292)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xd55a3246)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13ae6e4da)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x107607262)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x185703604)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 53 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(inc h 10 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xea1cc1a833)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x109e0c416)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd7da8248)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1418d2)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xb8d6a236)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12263d272)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12b8a6)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x15e6b5294)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a8b3)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11462126a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe35bf37c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14c691520)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x120810)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x13e84c)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x16fed829e)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 14 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xf61cc35863)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x134838)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12681c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x145e84286)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x11e80c)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x129e4c276)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xf7de825a)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x164ec2582)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xb0d5a2b2)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a62d26e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x129822)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1546a128e)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd0d9a244)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1376674cc)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1035ff3fc)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x17def42a6)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 0 2 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 46 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 9 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xee19c2b847)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2bb))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10ce12266)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdbdb024a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14267d284)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xbdd742e6)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x125e44274)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1616bb574)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c668cb)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x102145) (leaf 0x116e2626c)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe65c5250)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x14fe9828c)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x121892)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x134e6227c)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x130830)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x176ee62a2)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 12 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 41 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 50 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee35c5b897)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11161b434)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe05b9370)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x148e8a512)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11f80e)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12de54278)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1696cb29a)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb4d62234)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e635270)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12a8a4)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x159eac292)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0xd45a1246)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x13a66d4d8)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x106605262)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x184f022aa)) (leaf 0x7a0d416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 1 3 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(inc h 10 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc1c837)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10ae0e41a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd9dac248)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13f677282)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xbbd702de)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a8c4)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf1ddc256)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x14b866)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394668c5)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11562326a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe45c1380)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x14d693524)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xcad8e240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x133e6027c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xff5f73ec)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1736df2a0)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 11 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023fc4087f)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110619430)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xdf5b736c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x144858)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc357f2fc)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc214427811) (leaf 0x12be50278)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12e82c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x165ec4586)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xb2d5e2ba)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11c63126e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea5cd252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x156ea6290)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd259d338)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1386694d0)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1318b2)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1816fb2a8)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 9 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xea1cc2a853)) (leaf 0x2f43e83f07c0f61a82d03a)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdcdb224a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1438d6)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbfd782ee)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13b8c6)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1626bd578)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac728e3)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xce12423843) (leaf 0x11862926c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe75c7250)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1478de)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xced96242)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13666527e)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1025fd3f8)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x17a6ed2a4)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(low h 61 [62, 63, 53, 45, 29, 125] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec4f89b)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1358ba)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe25bd24e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x149e8c516)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xc758723e)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12fe5827a)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xfcdf225c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x16c6d129c)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb6d66234)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xd212422809) (leaf 0x139842)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xee5d5254)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14a864)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xd5da4346)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b66f4dc)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x108e0a264)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1568fc)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 36 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c43d34dd98f5a0fcc04781d89baf0fcc1fa85969bab04140838d2a9ba70fdc1e64dd1879a373e16882cf1a4d373633387b09b970b141618d269b171a446c54dc9981a30726bdcd7b1515371e6bd8a889b8b35ec5434dc39af62a126e0cd7b150535766ae899e9b7f35744ce4dbd9aba266a6ddcd5d133136e66ae89969a9b35344c84db79a9a263a6dacd4d131936ce6a6898a9b6335344c44d4b9a9625ca6d7cd4b12e136b66a5896e9b57352c4b64da99a9625aa6d3cd6f12c536966ac890c9b4735644854da19ab224226cfcd59120d36766b288ea9abf357c46d4d9b9abe23626b0cd61119935566b088ca9ad322f46b48d55115d36666b488aa9b2f1e942334d958f42116a6c9c79f04a936463d180989b1f1afc42c86c29b1b1a7c6c5c6e10d7936261668d269b0f1ec41d58d8584da0a6a6c1c6070e4a187a6c0cd31091a1a642404d7f953a2a7c6bec61304de1ec26bdca7f1a6a2a026bcc59d0b3e16842d18d2d0d0e1a2c3e14d7782ea1eaa6bac7170e3234a26b9c8e3010a23926a8c4a3012e1eb26a5c9671a6625a26a6c985130e356e3d5812f02621eb429e87b49aaf25d43fc89769aa726844d18d4f82be1eaa6aec9931a7626526b6c95312a2249c3f989289ae303c449e4d6f9ade253449e8d631ade359c6ac894d1ae223f4486891f1ade35646b2894d1ae2253c49a8937124e24a448d890b1ada23ea6b1c9110fe2244a6b8c93d11e61f9c47a4d6f9ade35c46ac890f1ace24046b188f11abe23846ae8d4f1aa6355c6ad8d4d1a96306c60c88709a97352c43f4d4d9a9a22326adcd5b112d355e6ab88a49aa7354c45a4d4f9a9e23126aecd5d11a535c66ac8d671aca357c6b08923124a244c48688fd11fe23d447688db119a35c46aa8d51115a22bc454889d198a226a6b8c8bd09fa22e26b7cd591ace359449c893b124e24a46b5891f121a23fc6b6c8eb11c61f8c4724d6b9252249c48887ef122535a66b488991a5e226a6b4cd51113935664818d391209359e6b28d6311dd35966b28d671ab235546a888bf118222e445688af11522274661889a9acf35844674d659abe23726b1cd631ac235744684d639abe237a6b0c8c71a6e23226afc8d51a62235a6aecd4f1ab2230a6a7cd531a9e22ca6a9cd571aa6228a6abcd5b1aae22526adcd5b1aba306460b886e9abb352c43e4d5b9a9a222a6accd4f1aaa22c26a7cd531a9e22826a9cd571aa6224a6abcd571ab2305c60a886c9ab3352c43d4d579a9a22226aacd4f1aa2227a6a7cd531a9e22426a9cd531aaa3054609886a9aab352c43c4d539a9a221a6a8cd4f111e35446a98c11181e219a6a9cd4b10e935466a688829a9f353c6a88c13182221a26a8cd4b10ed353e4428d4d8f4622026a5c79f10e53526004882f0015351e004882d00153516004882b0015350e0048829001535060048823001534fe0048811001534f600287d3000d34ee00287d1000d34e600287cf000d34de00287cd000d34d600087cb000534ce00087c9000534c600087c7000534be00087c5000534b63d287a10f7d34ae3d1879f0f7934a63d087a50f75349e3cf87a30f713496005879d0011348e005879b001134863ca800a9a3f1e440054d1d8dea002a68dc61d000d346630d80069a2f18640034d158c2e001a689c615000d344630180029a1f18040014d0d8bfe000a685c5fd000534262fd80029a0f17dc0054d058aa2001a681c54f000d34062a6800699ff152c0034cfd8a92001a67dc547000d33e62a2800699ef150c0034cf58a82001a679c53f000d33c6296800299df14ac0014ced8a52000a675c527000533a6292800299cf12b40034ce58956001a671c4a9000d3386253800699bf12940034cdd88fe000a66dc47d0005336623d800299af11e40014cd588ee000a669c473000d33462388006999f11bc0034ccd88da001a665c46b000d33262228002998f110c0014cc58882000a661c43f00053306003843d000932fe003843b000932f60038439000932ee0038437000932e60038435000932de0018433000132d60018431000132ce001842f000132c6001842d000132be001842b000132b621380089957108c0044ca9880a0022653c3bf001132961de800899470d6c0044ca1850a001264fc283000932761408004993709fc0024c9984fa001264bc27b0009325613c8004992709dc0024c9184ea0012647c2730009323612680009917092c0004c8984920002643c247000132161218008990705140024c818286001263fc141000931f609f800498f704f40024c798276001263bc139000931d609b800498e704d40024c7182660012637c11b000131b6057800498d702b40024c6981560012633c0a900093196053800498c702940024c618146001262fc0a10009317604f800498b701bc0004c5980da000262bc06b00013156033800498a701940024c5180c60012627c0610009313602f8004989701740024c4980b60012623c0590009311602b8004988701540024c418062000261fc02f000130f60168000987700ac0004c398052000261bc027000130d60028025000d30ce0028023000d30c60028021000d30be002801f000d30b6002801d000d30ae002801b000d30a600080170005309e00080150005309600080130005308e000801100053086000800f0005307e000800d0005) (ReplayFast.packedGroup 6 0x382c6728d2d1cde39da723ce5f0f513a0e61c80350f4e1b5401b87a919fa1edc3d58c4d007230ec61b8d371a5e3a0c74787af1c8e387c74482371aa212d42758ce50f5a1ea43a48e510c4a3a2c6798e651c3a166c66b8d290c0a1eca744cd37187200d401c803719fa1edc61d8e831d123a3e3d487490f4e1b5431286450cda17647358d2d19ca12f42754e8d99fa1edc3d58e7d006a1e9c6278c3d186e392474684190daa188c7114e8d986e30f46278e7d0f56392467e87b7006e1ea401a87a7189a00e461d8c391a6e34bc7418d511d1a1ea43db87490f4e1b543d585d91c16339431186451c3a37847478e4d0bd2389c3d68e2303ae0b047384e8f8f521edc3a485d919f6154c67986230dce12cc6a88e511d1e3a443db81cb03aa39c41b68e849d231eb42c982bd07f239c2747c7b71c4e34346948cd719b21b141f082c11c1e1edc0cc81d707a53a367238e1f1d1203f472686e71d1a145c25a850e9d1b1e9c36a87a90e921b9c7458cf30f521d243d386d51d1633ec3d687a90e9239443d384b50c4613ac70e859b19ae33bc6948d0b0d913a2e6f086230c893a2661c8c3b1cf53a1e1ae83cc9d0b207c1ea4e0f8b361eb270ec6450cda38747074e839cbe1ea267ec7010f65394e6798e529c8f1ebc3d5822f1c4e073c7064e2d8c46388a729ce511ca634647338d031a5939063d784bd0b8939263d883af053d39f601b87a90e9239f2727ce4f17e138fe7278bee9cfb1eac73e80370f5200d43d38c4f189a30ec61e8c371c7e1eac6268c3b186e39247268e409c7f1edc17a8e3f19fe1ebc2ec84b30ab239142e1834b1c9a1ec46f486250ec238b271fc4191c7e398273ac7230e421f0a726c5f1046e1eba724c7ab1d02392407f8d51006e1ea401a87a7189a00e461d8c371a5e39347368e4506961ec47208e750c4a19147238de10f5e33cc1178cfc9d031bcc1ab87b09cef18b43214e7f87ae201c1e64e7b8f5e08244028e0c9c171e9c2ec84b309d539f637580350f4e1b5401b87a900721d2473e8d2f1a6e30dc61d8039189a00dc01a87a71c16392417886d51cf603fc73f87a90e921eac6a886250c8a19b473a8d2d1cee391c3d7822f046e39b46798cfc9cff1ec41a58e449cf71edc3d4874905d60bdc7378e7b1a5a39ac3d781a107c20f4a73ec62d0c8539ae3d485d91cd539ee24883e11cd20b8267ece2519fa383a73cc70b0f6939de3d58e271bd21ff438587b49ceb120c6ba4e738cb619543224e718f6e0db41e6880707ad39be30387b29cdb134c26b850e9cd7156467d4e698c161eca67dc7a90ace33ec2b24d039a061ea2733ce670f6934663da860f1a32399e432871e9ccb1ea42aa852f0ac934066808cfd0ac5398e3da87b70e220f32726c4d509b2143a723c5d9096617c42ac85cb0b1235d2679ccf30f51397e72f87a69c7312bc2404e49806e1ea401a87a70072392471c8e4905e20bac3d580ff1aa2382c01b87a9006a1e9c6268039187630dc69b8c2f1856308c60f8e4506420d2c3d88e411c8e1ebc1178e4d1b221b6404d801905ca095c7314e398f6e33fc70887ae9c93354401b87a9006a1e9c01c8c3b187234dc70886d50f5e385c2f282070412072c7248e110f5e1eac3d386d51c2e179410482371c3e1edc2f185df0e92189471d86450cde19b471c4e498f6239241ab84b51c7933fe20e8e449a07340c67f85629cc71ecc3058d929cc31ec41d782a09cbf1b547188e1f1c2d39761f0819907a5396e1f083d29cb31dfc3e14e578f56389c6f487fd0e161ed272ac7ab075e37a2729c64f0cb21912728c64310aa1902727cbeb1a8a2fb2726c7a71c2e178c2ef87ab0e92189411b822f1c76190c322866f1a2a38e63d687a71a5e307c38b8d751c6612bc68f84ef0902145c3b68e389c9733dc2cb4e199c321e9a705c0350f4e021401b80391c16391c3d78e4b0e021eca725c7b7083a3912724c34b0f61391e70887a899e733cc67a85629c8b1b5425a86eb1c79390e36a8e229c831eac7138de90ffa1c2c3da4e3f8daa188c7114e3d8c5a1b02705cd51006a1e9c04280370f5200e461d8c391a5e307c36a8e111c2e1ebc2f28e1f040e1edc0cb87ad1c1635d271dc6710e9a191271cc59719ee34b271bc5091072142a68fc7ad1c4a164468f8e358f021f0a719c5850b0634a270bce170f4d38c63d385d9096613a2717c7ab0c4a1d246f48e270ec21ff43da86d50e161edc7118e2d883a1d042ac87ae9c57106c70887ae9c530af41eb4df98f5e06a47064e198daa38642ec8df89c4f05fc3d54e258f5a166c42585929c4712d4710c6e70d81387e3d785e50342081a70ecce719fa34b270dc66f0ce21f0a70cc7af0f4e08242f28e1789d220e42734e159afa1ed26f7c7af0bca37ba709c7b10cc621543304e118f4e17646fc4e0f8f52158c3228d011bc1383610287ae9c171aa42c284b9090138261bc881706f5381e3538d289c0b1ec47008815053d380e31687409c030a8c3d84dff9a8a101a6fec5350f6537de3d485d90ab237da6fdc3d10f6d37e63d386d5097a13a26fbc7a908aa1d242b24df58f5604b41d68d769be71eb43c285909be304b41b94def832e08326f6c313061e34aa6f5c7651bd305e43d54de78b6a37826f2c66510a619a26f1c7130e2a34a26f0c6730cda34b26efc4ed0f4d37761f983cc9bb7)) (q (ReplayFast.packedGroup 6 0x38ba687c7a70daa343a70cc29f0f61391e4ee89f29c3b289c0f48a289cf300dc3d487491cf137be3d38def096a13aa73cce11189e30f461b8e79189a00dc61d8c4b187230dc01a87a7007239f46978c3d1a6e313c7088e1d1c8e1eb43d587a91c3239b466a88351bc63a6c6fc85d90bbe17942f184d309ae1ebc1038235046608ac2c386e70daa1eac3d68de31a0638b42868e7305723a8419c8e971a8a0cec19e8d5b0f820e9c0bd4e19807230e461e80350f4e384436a8e51189a00dc61d8c4b186e39f46978d37189e387472387ad0f561ea470c8e171c6217d42ef85e50bc61ebc10382350b0e3a7c71d849b1cde340c25a84ef09ee3a5c6ad853702f634a41d983b51a12384a71dcd2f187230dc61e8c3b1a6e00d401c8c4d189e312c01b8e7d1c22387472387ad0f521e9c36a8e310f5e385c2f282070b0e178c2ef8e190bea18943228e3b0cde38d47258d1e9cf3381473c4df98f5a1eac36a8df91a021b543d4884b1c8208ac74e8d031a8e12d431187970ed235f26fccdf91c66342c31086e7096a1b226bec6e70d9139b63d687ab0f5239b46798d011afa38947268e9a9cdb17642f287af041208cc2fa8e6c9afb1eb43da87830a7234042ca85851bc5340e3be87811c3618943224e6f8f4e13e427f84ee9c8f1eac3d487a71bde391c7378cf31a061ed46be87a70f5237bc36a8e171ca2343471b8cd51cca34a271bc7a70daa1eac3d48def0dce39bc71b8cbd1ca538de71b8e4d1cad35f63d88e01053e0ee46be8e669ca739cc7294e1d8f5630e461b8e11187a00d43d386d5006e1ea46278c4d007230ec70e87ad1bd617642f287af041208cc2fa8cef1d4a39b466f8e949d4b381438587b499df30dc61e8c4f1c2233bc01a80390f4e1b5474a8517096a13ba677ce050e161ed2736c4d709a639b468cc8330a2537ae6f58e050e161ed270ec7a71bde38726f5c7a70daa343a723c2390205384661c8c3b006a1e9c01b87a91c221edc70f86d50e9200e469b8d2f1c8e37ac68c87a70f521edc3d58e5f1d3233bc7268e7a99df1ea43db87491c3e33cc36a8e511a1a340467d87ad19de126c7328d2899df39443d6859b19de335c6868d289a331ec41ab834b096a397c732862d1a313a8e72886050f653a4e3d684a10f1a383274cc7a90e9239aa68cc6c519b2342c6944e0d8f5e1eb42c985951c9a06cc7064deb8f4e1ea43db8e1f0daa1d2425a84eb0c5a145c3228643109a34b2687c7a70c4612d432284eb0a2e3782685cd0b1a1e190a71ac77d1c6938f610387ae9c2300dc3d487491c8e00dc61d8c39006a1e9c01c87ab1a5e384471e8deb1a32393473d4d198f4e3a043d88e2d0daa0d343d787ad0f5234642ef85e50bc6081c0d18e990daa1df43c08e1b0c4a191274cce9719ee165c24d8d749a331e9c36a8e1719e634047128cd50f6239447328d290c0a1eca6f5cc39187638443d58deb1c9a39ea6f5ce47006e30ec61c80350f4e00e470887af1d0238f43d88e2d069e0d3436a87ad0f5237ac2ef85e50bc6081c0d18d191d2a145c24c850b0b2e39cc2d78e989bd71e9c71e87b10f4e1b5470b8e811c5a1b541a78deb096a3a4a74bc7ad0b3216ac74c86250ebe3a5a750c6230f323a5a74fc7ad0f6a1e0c29c85910936378a74ec5190ad217e274dc7ab1c4e1ff46f44de39bc61ed274cc6250f323a5e70d86449a331eb43be87811c3618943224e3d896a38f26f5cde10c4a191274acde10c4a1912680cd010f51384672387ad006a1e9c01c8037096638f473587a70f5238442f48e8109661ec4716834f1d261b546f086250c8938f6740834b0daa38f26fcc7ad0f5233cc68085989d27337c672850e99d32f2c6a18bcc9bdf17642f28def19d21eba716c6d51c5933a640482069c8f00dc3d480350f4e313401c8c3b186e30e469787ab1c8e33a474987a71bf21eac74a87a70f521eac7238d37096637ac117823b0ab2170a6f5c7a70f521eac7238e6f0f6a389c6f58d5b0daa382c67287491ca234647358d2c9d2b1ebc1178e7a9bf31b543db87a70f563a046fc822f0f5e12cc67583f71d1537e63db87a71d0237e42598ceb07ee3a2a749c7b11d261eac7238e1c9d273a443db4ce9987230ec01a87a7006e1ea43d58e4700721b5470b4e919ce21eac3d487a709663a443fd822f047605ec1d987b51bee15642e48cd719d21c346944e918f56389c09687b50dee1eca738c7af045e37e270ece6f0e161ed2745ce5d0f6d33ae16082c71c5f188c3624e89965e0c545984e6f8f5604b4713822f04761ebc25985590b85391e2ec87af045e37ba70fc5d91c3d3a0e15e83d09d1b2c3c58d4d4196d235045b54e3f97ce38fa73ece7d006e1ea401a87a7189e313401c8c3b187a30dc69787ab19fa1edc74687491d06391c73787a90e921eac2ac8df71d1215642ec87490f5638bc31281fd0e821d84675817b03a61eb42f685c70b86335c26a8d291a1a3942744c7b1053e0ee47014e6f8f5e107436a862d096a388c32186bf0f623364685829f077234a42aa87409c8f3a0c01b8cfd0f6e39f401a87a7189e00e461e8c371c8e1ebc20e86d50c5a388c70287b51cc71bdc3d94e479c221ea2741ccfd0f6e39f46278c3d186e3a0c7008e051c8e1ebc17982fb0342398a723c039006e00d43d387a90e9239ac69b8c39187633f43db8e470daa) (q (ReplayFast.packedGroup 6 0x3bb60bd87aa9dd70dd43da4ee986fa1ed2773c37b0f693b961bc87b49dc734ec0a34ee182ee1eaa76fc1710f513b760b587a89db734dc0344ed982ce1ea276bc16d0f513b560b787a89da7076c3d64ed183ba1eb269fcd3f04893b3e0ef87ac9d9b0a743d84ecb8aca1ea2764cd470f2d3b1e15287b09d8b0a6c3d84d499a921e62761c5c70f5d3b0638e87b29d7f1dbc3db4ebd879e1eda75dcd3109013ade2e187ae9d7316fc3d74d639a9210a271ac381070a1f0274ac03f08b21ea26d6cdad1d2a256c4ae895312a235b471a8e9512b6254428d89529c6b1e9c086893d128224b471a8d5f9222132c4894e959d2a357c49e8d631abe24f475c8e951d6e38d449789151b3e38a46b98d9b1aaa39bc6cc88a70fae22a275ccd5f127a3a543d38929125a3adc71a4d63924e24b46b18e349d6f244405d89129d6b05a43d44eb385120a3c6934eb18f6a0ff43da812d1a193abe06480c71a4d3ab63d385d30926377a755c7ab02b204a46bb4e0b8f4e11547054ea98d7a215c3614e6f9cde22ea6afcd5f12893a8e7518be09d4f3a8c5ef4e959abe251a6b9cd7311cd38a671488f699bf2f0c3ae8bc49d4b289c2d28a2899df2cbc35a8b309bd7192c324875108ae1ea401f87a69ccf29946d38a629caf28d451b8a271452286c4078a129ca72bc433a8af29c6f16443d64e258f4e03943f580e29a17131c2df4e3384da0df26bec12d06f53a76065841d041d39060be87aa9a3f123c24487a7067e03926eecddd0f6d37ce3d684a11be5392e1d7814f073535a622786429b4f17c43d782310bea1eb26b8c1b1035e349a6b5c4a10a1139fe73f87b69ab300ec0b44d6785421ec26b2c55d0abe34a26b7c3770f6934361d98d0c9b4734bc2234dfd824637f43d44da58c4a1d143254d4b8d321a546944d4d86220c343e04d5d95e20adc5794d578d82216c35e4d099a12355c6ae8d4d1b5e260c6a58da51b4635bc6b28d671ab2258c4a88965122235ac6b889131222254c4a888e311ca035426887a69ae323ac47f8d711226254c27a88f49ae3243447d890b124224d46b889489b47368c48d8da71ada24c26d2cda71ada369449a894b1ade25926abcd53135934264e089bf1a1226bc6ab89b09a1336bc4bf8db71b7e35866a989aa9b5f36bc6b08d5f129634246d289369ac325846af8945127a257c4a987f512a1357e6848933126235ac71acda1122d34266d08da3123936866d08d091c6a357c6b08e6f1ad138d66b988e89a1338a447c4e6f9cde22dc23288b89cdf1ec43d588b900a622da71dca711a7e29ca74fcaab1a7a2ab2718cab90c7a2aea70bcb5d1d022d7a6a2c7b3177a1d4c5dd4ea38f662f747518bda9b3b2ff46a38bfe9d2f30146a48c069b4b368c4908da51c52359c47e4da39b463a5c6b98d9c9d2f38a447d4d539342354c3d78561134535fe54f8d7f0f6a09c454e4ea183b21eb2716c127030605f2681c7ab030e011c6f44df9944e07e45144e2991e6354447a4e7b92a2254c29185211a59335631786d5089a190a639c7ab02ea31cc0bc4cd788aa1b547284e6b84ce0a241274e919bde1dac1eb4e0d8b42167c6f04cf18cee19ec6964e2f9d2616dc70d4e938b7216ec6f04e238f5a388c745c08d1a5536261648d8899d707843d64def9d461eca74cc3d30f6d343613683729cfb1c0c3828d289cdb159c3d44d4f9a9e156c3d74ea38ee60f8c3db4e718bb608843d44e658f52053c3d48121030605ba680c1e502420722690c6330c6e34a2683cd1d1a0e34843e14cf3817a03046934cd986d60da46934e03873a0e7c3e04e4d8f623a041524e058d0a1a3c6964ce18a1a33842844e2383b2077463a8cff83ce34aa715c08301c933f65d08727174538460e187df038d31361be87fd06ed30de36e86e50f8530f63d587b11c920ebc72a829b02ea32446398d2a9c0f1aa47034c3b987630f461b8d2f006a00e46268c4f006e384467e87b70f4e38ac20e8cff0daa18b47118e050f6a1bdc3d94e2b8f521edc71587490f561e9c3d785d9096615642e18e4d1bd23a6c3da875d1c0538ae3d587a71c56106420d87af0daa12d42ec8cd91d021b9c7244cd98f5e1eac36086c30c4618a466c87b11a5239542a98e4d0b853a3e3148d289a1f2f8c2008be49bc712d43644e1f8b56169c3e14e5f8bb2170273cc7fb02f5384661c8c3d187600d401c80370f5230dc7088e790f6e397c3d38e1f0e921b546278c4d1a6e34bc3d58de31c0a3a6c6878e4d1d1e33cc6808e651ce21eb47518e6c9bc71eac61c8c3b006a00e401b87a9186e39e43db8e5f0f4e387c3a48c4d1a6e34bc3da8de30f6a30e461d8035007200dc61b8e7d1c2239e46268d2f0eb61ea43db87490f4e387c72f8d0f19e61b547288d0d1a021b9c3da87ab1d321ea43db87a70daa1b9c6f7883919d60fdc7454e998f5a3a647498e2f096a13ac6788e4d106a13ec6f48e0d0f1e0bfc14b86131c2533c63d68d0119e639b46788cfa9bc71ec46f187ab0f4e1ea43db8e1f1d21378e3d68de30a7234047358e650e1a34a466b8cd50b36393473d4de38f5a1ed43d386d51bc614ec714870d0f6938a669484831a5a18b43228d150c85378e3d68de31c9a17a473d4de38f5a1ed43db8de319ae33542c8878f07c21c447144de38f6a1c3c3868d289cdb34a466b8cd50b3538be16982cb096a) (ReplayFast.packedGroup 6 0x3a9c6df8e3f1b593fe674a8e509fef16846964ff58eaa350a7f9c28d050e35c2736ca05143536966f08d2d0c0e3692669c4530c8a334c7364ff18892368a7f7cd0519f23c627f6c60919a3190c668864a9fd71edc0d08fe987c23af27f3c4550ea2190a7f2c49d1d753efe7df87ac9fc707340e88d769da302fc0618d269da73b4c3fd8ed09fc314c439a8ec09fbf14e478c4fdd8ebe35227cec1a91f393f6e3d3803d022a3bca7ecc119022e1f027ebc7b707ee39727eaceb9108a3c2a7e9c44d1b4533ae3d681e5024a33aa7e8c34f01720ce27e7c5570aa634a27e6c44f1b4538ae01d8e2a9f971c6c3db8fc986ce1c443da4fc78e021bdc73f83f10f693bf608f812b1df93eb63d380bf1f593f163d681e7011a3b4a671cce319ce143a7e1cd2d1bc2183c7814fc18ba215642e54fbf893216847dece0f10863c527cec0c51f39353e0ae814f0f52353c72f4fbb9b4e08bc7854ceb8f5a3b3c3f48cea9cf31eac73c8de89c571e9c10e8e2a9f7300ec061814d1ddd3ede3db83e11cba3a642c087ac9f6b1edc1f081a71d31397672e87b69f673c242e581a91f6317a43d64faf835a06ac6934fad8f4e087403b8ef49f57369c1178eb89f53060c0c38dec9f4f052c0a88eb89f4b08541148f0a9f470d941b18d269f433b7c7cfc183030e34aa7cec22f042a052c1074c4d989a1ed27cdc4bf1d753e6614882931a4d3e5e38387091a513e567448b389f271e9c77b87e11de53e463d381111f1f01fc7884f8d97022e5a7c5cb81172535ce5bb8b551ae53e265998b429f0f2c4c5924f8596262c827c1caf516113e065658ae09d3f2b2c5734e3b9c763a7a6d4ca2d14853d0e5168a489e9739bc50b4dc39402285a6e0ca01143936c66d889f29aa7354c4e74dbd936a273a7a4cd53139135fe4da89c89ccf38c47338af69c6338c46bf8ae29c6338c47a48dbd1b822a52718ce3115993d267a48dc31e96296a7a4cf471e9229127a3cf451e8e28ba7a2ce6f1e8a2862737ce6f1e86280a737cdb11cde27d26d8cdb11b52277a6d8cd531b62272a6a9cdb91aa626da751c79308d136761dd83a29a8b0eec12c4da1880602726d7cdaf1b4138a66d789411c5235144ac4db99b5e36e46ce894299d333a47514f4d9e9a3a8a7bfcb9f175d3df65ce8bae9ef72e7c5d64f79973a2eb27bbcb7d17193dd65be8b8a9ee72d346aa4f71965a2cfa7b7cb2b167d3db65968b3c9ed72cac59e4f69961e2c727b3caed16013d965778b009ec72bb45814f6195de2c0a7afcdab15ad35ee5278d7a9ebb29446bd4f5b944a28e27acca2314713d5e5128a3a9eab27ec5064d099a1227aa7a9cd0913d136864a08db89b5f36bc6d089189b5f24544974dc997ea37226d6cbf31b9136de5fa8bf89b7f2fcc5fc4f519ea2274a6b0cf5113a134267a88d0913a936ee6dd89b89ea33d446b08dbf1b6e36b46d789809ea336ec4de4f4f9b7626ea6e4cbf71b91393e5f48e4e9d472f647514ea797ae3a9a674cbb919d13d365db8ce89b332ed46cc4e17976636626aacb5b1aa9366e5ac8d9a9a832d5c6a08e1716c535066a08b6e9ccf2b7c6bfce31159136ae54d8daa9b672a646d94db5952e36d274fca931b7938c66e08e311d3e2a446bf8aa09d3f3a7c5574e319c622af26bdca611af5371e52f8dc69b8b29746e24e3b94b2370a6e0cf4b1b8238ec52b8e6714cd38ee71d8a749e9729047a4ca2b1e8f28547a2c9ff1e8727c4737c9db1b53271c6d8cd53136536e64ab8e289aa735146a98db91b6225e44aa8da89aa7354c4d24d45927e367648a892a9b3f22a46cf4e97914e367a6e4cdc91d2e36746014e979d2e302a6e4cdc91a8a36746004d459d2e3022674cce9179235145e04ce999d22f426cccd99178e35145df4d9999d22f3a6aacd551c2e2d9a6aacd4116e5366e6cd8e1716c9366e6a08b709ae735cc70b8b609ae735045b64dab9b5635cc6bf8aa89ae73a7c55b4dab9c622b126d9cdb31b5635fc5534dab9d3e2ad26d9ce31158536d66da8db31afe2a926d9ce9f156536d67188ac09b7b36f46da8d7f154536d674f8ab09b7b38c455f4d7b9af636f47338a6e9b7b38ec53e4dc79b8e36f47338a6c9b7b38ec53d4dc59b8a36f47338a6a9b7b38ec53c4dc39b8636f47338a689b7b38ec53b4dbb9b7636f46d6897d1b6936ee6a989a89c5338a46dd8db31b5625ea714cd53134d367e6cf8e291ae6366c6aa8d991cdd3d061b087b50dfe1eca6e8c7b707e2374279fcd31090e120279ecd3100ee01c2719c7b507e238ca735cd351cd53cee69880b3011e01c279ccd3302ae04ac08e4e399a6238e279bcda7047d360e69e8d829e6b0c1440b83069e67319c62e83029e63317c63583029e5f0c243f283029e5b1afc42086c69e571ebc71e880104153ca63d4816b0fee05b2793c7b707aa20841e84f258f6e0f5c40683d09e4734e40584f2187aa1eda78fc3cd0f6d3c761eb87b69e370dcc3da4f198b321eb278bc5950f593c562cb87ac9a87350c3b34f139a7a187a6a3cd4708493c4607487a69e1f13a43d34f0d89d61e9a785c5c50f5d3c262e087ae9b2335446c84f079a6a093a782cd3708e937966f287b09e0719ac3d84f018cd21ec277fc6650f613bf6699811c9df734c40384ef981c61e9a77bc0ed0f4d3bd607287a69de7039c3d34ef181d61e9a777cd2f0065)))) (q (q (ReplayFast.packedGroup 6 0x33c6934d159a2a34b2898c1a104260712897c351067133de67b8f74a25b02d40a690569f6b3ed43d54c5d98ba31840e24d939cd2364a895cb35225342b45a28d40a24f176488f4ed39da61eb2633cc6718da0712892cc6518d20712891c57d0af634a2849cc331862403c84b87a6a0fb1ecc5bf8b8317363dfc7a68e4f20fa38fc75390931c2d448631a86e70d793b263bb8ec89ce31ebc738911f9d6e2124784511d95e240cc579511b95e62bc415891199ca61ec288bcaf110362bca819c675056a1ec27c4cf89206543368668e8f8c5e3a3a876c7ab02ba43b288ac7af0bce173c78551138dce1422888c7af1d7220ec761510f897212242b890fe9de33bc43d34c9d993a34aa886c7ad14223a9450d8a30a0c31e9c49490609c5b38b43d5510b8d8e20f435e4cff83ca33fa884c3e107b1441e78d8c951dcd44163d3833f0f4e030c71551038f6e0fcc0cc8f26a2031a743508d28a1ff1a8424f8eba9c6b04240858e351ba943f626390fc9caf28dc72b8a11143543f634f86e31d5143ee3d88d671026386287cd039203a34b287bc6d10d7d313e6278c531df143d67c990f3816602d469350f1a1562e1a877c26d1e5d43b61d78d76a1d717543a78ec8a1d3020c87150e787161c9c3da50e5899e133469450e38dae1b3417150d78f5e133c86b4dfd9bfa3b02870c7010f65437e18288130605437617387e105c1435e6598caf21ae1eba71bc5e91c6d436e0288e489cab1b5c35f4c3d8f5630f43d887ab00920ebc70c8c551ca943668358d371a55435e2e88fcf1e1143560958f1aa1a71e9c08982191df143463d58eed0fb23902867c11f043a0702866c4bd0daa1afa61ec0511879432e15987c0a1931b5c36682dea18f1ca478950c5847235da861c5d10bae3b72860c4c11fc9417e15c80c50696417a85fc50d106a144285ec62321771b543604c7b838231ec0e250b98212042c3e050b7994234aa85ac7a90a661d1c7654dbb8c6a36ea7dac05308ca1ec2790c7b71e420dac7da8cd89e431edc1f08f211e3a06946e54fb59b963ed2859c33f068a188c36350619b5e36e4830893c9e8f0af46b9c3e105bd36ee37384c70d793fee3d5812703063bb266fc7b319be2e6c7bf90931ff53ff67fe89c50f561ea44d890291b7627344f04f7399be3fea67bccf71ee540ce8198cf71ae5350667b8d409e9f3ff47a74e3ba02238ea6dad0111b69367e7fe8d9f1e8e29226d9d0111b653d7e8088f5e9ac33ff46b050b19ffa36ea6a9cd9f1ffa354a7a8cffd1ea138c67fe90111b3e38c27a5cffd1b3e3d2a7a2cffd1b3e3d12733cd9f1ffa40447338b089e93367c7fe8f48a15f367c7fe8f47148536c67fe8d9f1b6136e67fe8d9f1b7136be7fe8d9f1b5d39be7fe8d9f1cde28727aacf531ea93d3666f8f4c99d3337c6744d9999be366270bccdf1c2d3dde8198f769eeb40cc7ba4d9b99ee366a6aaccf7169e3552856d03316f142ae8198b7aa15312dc25d8d28a14f1e9c083803d1ded429613582fea147055c0ad8d26a14304b4767509f9c3a28d284ece810dce1b8c3d8826d05fd38561388e149de33bc43ea8f10a13732646955099944e07dc5144f2b8f5e084c795509792a6146c4a8509596223a24714509397522eac67e8b91172942463d4844b0bc23b2a847cba120d62e8a846cd9f1ffa27146d8508b8dc21b22844c62f0d9a1afa843c7a71de61f7c778508595ca420e5638acea103393c7538e3f20f9342620e8eb8a0f70314109841d1e5541fe393838d0f693d4e7fe8f5320fe270c74b907b1a1141fe6b08d089d2f40a44d750339f962dd27fec9751bfa25da66fccdf0f6a3ff43d54d9f9b3e40cc3d384571d2d33de5a98b5119ee1b6c3d3507d97f6372283dcdbb1ea141e6260849b1d7541de62f8c5d1e2141d63d380c1042a00ec77a50738f6a09b41d58f1aa0e3054c82b506f808a30ec7774d0d9a1a1ed2836cadd15c941ae39a87331a5941a61a083430f813cce7998f311ded419e6a884a10605419674086e306113f867f087b2a0c709941878f2ea0c3254c0868950a0bf0cfc19c505d84da0d2c184505b898213146945059809a415e01d8eeea0ab33146618508999b143c6668508a0a7145c24c8512a0a330ec0218eeea09f1d143d94e39893638e2826c7530f65412e3a586449a2b191468a8642a0931eac02787ab076604b40ad8d76a08f09a478350458e8a1eca821c089200940066f090011a5941066f08d2d0c0e192a81fc2ad1a5540f65ca8ba4a077275c0c989d8a073289c2d68a28a06f27146bf4e29962a35b65918b349b5f36bc6b68e28a06b3a5422a8ef4a0673a5c74a8d9ea0632b3c572502f93ae15ac4ec502d97421cd45d1502b9e22312c77a502993ae062c4ec5027965e0c745984d6f8f6a35bc40a8ee6a04b2e0c5ca502393fa2812810c26d07e20c2280fcd430f85407651385b11451406e1358f1aa0330ed43d55017851a0a1c6935015833a067c6934eff8f623bfc4288dcca027118477f5011951a39a45474cf796a20d145a94df38f0a12846f98cf71e2940262ce9008a017402c3da4fdf8f5a167c7ef500f92a62544806c111022a34aa805c26b189940262d187c2a00f2c9c59c500580e63bea7dcc04f1f71400e3d88de11a5a183478150018c0e191a7ffcb9917513ff65e183b517893fee7a68e171c9e) (q (ReplayFast.packedGroup 6 0x337c69e90f89e73281c79c51fba2ea281c5238f399422443450d8f38a3f32c8c8954e8b86120c141308e8aa3ef291c8ba51f580ea3bea85bc30918c642da8f9c9270f4e24f484b8f4aa3e30fa41ee8e98a26744cc1074f739ef243c47ffcfff1ee547be2288644a3db2e848e98ba2a3d7131c37391e69c5f459469484631b453a4e7498e2e9cd739ac69351e9a37a068475c51e78d9a18b436451e5958e38c280ccf812031388e37684a10a1d33ae6758e2299f71ea422a874919f5374e1658dd2a3c71ebc2ac8f089f0746f40d48f08a11b35c478f5027a04e34ac597831b1661357e3778d489c73122c71c4d139a263c0a66fca27238628a28c5c2cb1cfd3fa63db82c11fd1476669c8d2c987730ec8ec4f038f6237344198f029c7f118c7e94e6b9b9e39aa753cea71c7d343e68790112316337a83ecd0f20f946fe8df8d5f21193dce6878f72a03340647c14d9f9abe46fc6cf4f69a0323da2746d0191d19354e6af8d529e97357c8df8f4a9e8b357c8df8f449e93357c7a450af9abe46fc8574db19abe46fc6d84daf9abe36ba723d1bf1c8d39be8df8d5f1cdd3d568df8f549ea746fc7a989fb141d393e6878e4e9c7f343c71f51e1a0322c2a8efd1bf13f147768df89f6a3b740645864d199a32143a6f3c7b10dda11848014e2f9c5e379c70d51d980823bba8ebc7b71e3a202c75e4ff78b3e3fda733c4bd0b9538c68df90191abe38c47c191171ccd42066878ce92101475670e8a109f6307fc0cc8fb11d71474e8738d3920d547463db8e7f034a373a637c85f1bf93ce651989fd1b8544862718642a3931ecc0ff80c1040647248908f390e02374279ccf3918de474279ccf390f55474638086f70f6e3f243d551c98f66030405e8fa3239144863d980c1017a44847d187010f6d448626480c5040607fc3d891210e021eca890c7b707e23c7c15f9120a39f1b9c8e6c6350d81472e0f787c09fe3117c7f84f439e8645d28e4c7010f6d471e6418d2a98a317a47e0c56f1f8131166228c511d3547161a98d629bb7320463e8edea22f2b6c88b8adc9a1f343c6ed87b517c61e3c5f24d0f9a1e1eb26edcbe307fe2f9272bca211cad436e86d87b09bbf377c4188ddaa38707dc0f98d2aa38305443d551bf93da46f44f7509f8f5a284c50f909ea37b068c3d7858103361eb28ddd0f1173146e66d48e3a9f133e147c45061860e1fa41844db99abe36e4830518d940e286c8c651b79a963cb28dad0ad15d146ce31586311a5139761fb82bd07c237ec4138e5ca36315cc2ba8d289b73425c6dc50d58f6a3e8c13690d4a35f1e9c083919698a7314c8cb51ad8626022c79a51aba2ea28c452351a998fe34aa6e2c2bd1b89469e17f881d0601469684a91289b8b37b48318305011634aa8bad1751b8938ee8ba8e3a9b8f45d46e34f5da2ea3d726bdd1751af538c68ba8e309ccf45d473351a3865e0cc417f51a1896a1b54364519f8192012c777519d87b60f7c8b0519b8f6a09b47198c771e3546661ef8d46a32f1e9c01e8f92a32b3a048328c631939464e3718d5698c70c2463182fea0ff12cc2e985ca9e7b069c16880911e79408e51a8e571d4a408a873d0e720fe34aa8c8c9d70ada27628c7caf10cfe2bca8c6ce1d1461462e5bf8b82a1b341fc86c51898d9a188c363518795e22bcc6ae903ea1b3439c86c518598ee3ba28c1d1590eb637c28c0c7b11d8e1f6c6b3517f95e23814579517d8f620ecc0288ec4a2f713346b25179a2f21ed26c5c6351b1545e61d98df0a2ef1c043db517594aa455c5294f519ea227144e65019960e0afc5825159a2b240643d8875b0f6945ce25d8fd29b0312e46c051718a3a147c6964c4398863b7a72ac33f1ca945be2508ccc9927323c64982e49943328464d82e4a2db1b3436b90e319320b7a8b5c25f1e0d37c63da83f31be145a63db8dcb1fd1459e0aa9058a2cb12fc2618d28a2c71ec402883511d8945860c481850f813aee2458ebaa2bf34ac67f808122bb44946338c5d1e453c3e4d88dbd0f5227844f19029138635fa87bcd4b21ed36863c48d489b2717a4259850e9c7b2cd459b8cef163e3e12679c7af042633cc71e4d1581060702672cce51a2935166a28d929b2336446d080d29eaf289c0f98a289a1b17a475c4fc98f6a0fc47e48d0c9eb73d6c7ab8a271452287c509880f142133967868ce51e1d36ae1098f778342083a6dac93d1abe36ba855caf10d1a2bca6aacd5521553dd66aa8f749b8b37146da4d619ac227927a8cf5113cd42ae8558f76a02342ac5c44d419a822ccc5a34db39b6640446d58ad8a2b736cc56a50ad9b662b4a6a0cd412159366e5a58d9aa2670334899515987721eaa8abc2210f5208942f287a69f873f0c3d851558af215642e88fb2a26b309c89a4fc79f963f1a82cc0b520b1322e6458c8705ae0c226f9cdf30f59454e12990450c953e7620e8f9c9f3715d42468f9a9dfb052477e51518dee1eca6bec7b507e635f289dc289227544b6025912ca1831a848605071818241c28a7c571090a125c75d4fd59faa1eba8a6c575092a12147cd4dbd9e9e36f27c7cf8f0f4d452e15c905ca29318ec31c8d28a28f18243a286429d7f1e1475f51459e0e349a8a1c7b719b23af28a0c7b708363af289fc4510c9144f61ae87b4a2770d7c82351399692366a89bc04f1ddd44d67d19046a267) (ReplayFast.packedGroup 6 0x3b126a7c4bd1a9d4aae6d392aaa49b17a492652c3898e3142960c0931d414afe0cc8a10a57b3a347b552bb8b5e34b28b4d21322d14ae611e8d629abf1e1c6af52b7a2c2390295acf9f030147fe8b38d26a197289c5148df919be07bc15790ca9fdf34149368fee9ba3485c6e891ff1aba337c8dc4eab84723aaa7f2c6ab1fc942468488d28a2bb33fc8ae8d2aa567144441f850aa563012415982a69d7f1edc2bf8ebea55f063c6954d698c5e35a263ecc7d037d37d611c8df4a55b1b8c2638ea8a533058494c4c8198ee320486852ab9ab635da954c1f503e234aa77ec1a51df940de81b8e972439466e3da83f123354a9e76282a70c4619d432552a5a24634326b3cccd19c641aa64bcc8f192e359a8aec07d22b94a8e1f787c0a0e71ed41f89072a1ab1b9c74083af0f6a43546c352a183320fdc6fd51c587de471294fcfb500a214226e7c1a5034e3aca750c7ad07e604b475050a18f5a0fcc85051b18ba246c478450d58f6a013c02486e707e209b486a919b1c9a373c8ca529d991e325c72650379b7a40dc8ee4d6b8bd235aa6d5c41b016e36aa94dc7b507e243528c0cc8f192e460294cc1591a4d36ae0ae82331b554a5e0c681911a554a5626391cea5273c2441f8ec2a31f174c25e8f08a31b48548c64f6395b61ec47b38f6315e22bcc8c78ae90cf242b487c92919462371a947cdc31b724852890c6d922414a366dc923f1251493e3d6878d249d498e85692629dc707ac7714cc58966488a82ac5e920a9337666e8cc51cf94a2e6b292309f7b3ef43d64d59829a3562944cc671a553efe3d886230f5a15bc7df528795fa476a942c9270f4e24f48f9909723723a948575283a15e3d2c75291b8998f331c73e52818c12190a93fc7b115b6394c80c527d9a7a3fda679d1871a7245fa823c287208d49e635682b924f1405680a8cf2a4f743e469b8cdea4f30c5479a4dc98932383a727ce4f1b9149de31687409ccf174c7334de5898e491a7e1c49b0a113efe37385e91f7e1ec46f08fc308c2379293ac1a1247302dc91c5273857a3faa897c0b9225d49c68ad8ae8a4df00f47944f3b835a3cea8ccc227233139ae66c8e6aa0b3416479e8d26a4db20dc707526b899a39f2757ceaf225d49167ba9244a4d334ec7024dd195a22b1c7b44dad8342396a6dfcdbf1b5949166cd92449cb70af472d51d187e247446e8510da21a47da8b8c95322e2254282ac4a10dda41547174e9d9fd2209474e5267904a3af2651cca30f8148e610a814b247149966d78d7ea4c72ba4930cafd23bd496e165925a9d3b0b0472d4d719ae23a7292fc3e10106071292ec9531fb2254283fc56f20fd496e1f88f1ea4572b1c7b451898dc246226e0c9fd140a37049154c378eea1ddc61b525996522ce28a2d12d228941b68369216a4af275c0ca89d89ed33a7c90b91e11ca62b747c050af93fa3d148dc91d5215d37660d68dd89fbb1e2c7ee510387c2440a6ecc7ad047237628e5ca27145237e48e550d9974243645d14db3a02241f2823c2d5208d43566128c2121a93ec626491bd1f6138fe31384b11c7d3d767ae8db29af735ec6d94f5f9eba3d7a6dbcd7b1ebd393e7278db69b7f393c6df51dba3b63da292ad1db1631477e8ed8b169ac335848ef4f519ea2477a6e3ca4d1b8d47764f191dc9e730ffc3da878f08021eb28cac6e32329343668687aea46b48d43d75221a4421eba8f4c55923d13ece8de8fb29a17342c3d751f1a3e21eda741ce830f6d488e91187ae9cbb39743db5135984644d291fd23f0f5d41e634c907898df31bc3d94ddf9bbe1e9a79ec0b31e79382670487b49b2f3ed46cb5233a4663ce28c6d18d1e71494e01e8107030e011c76d52518d9a422a927c53b1c6d47964a9895123ca403a71bc7ad094238da783c25b1e0d47d604391f49c7705340a48d26a15f42bc71d524d8ade172a925cea118c23b3a8baca311e8548ce919918c9b3f367c8ba5249999234a2923c6e323cd49165c787b50f662dfc67e8f729fff3de47ff4ed79c8e37026f1c62d0dc6378a6b6cd6d1b354906920921a9dab3b543ea8ed69ffb3ff48ee52439c2a318a787cf0f23b9478657d91e09fc333847f08de0a483157c73e523f896617a49115233a46628c291ec7ab138a40a47184d0f83161cb46a14e2996722b9489c8af91aaa38a46874dff9a9a37fa906c355241948ee1a387c0a47308cc107523783f63ae291ac56f1a1b45946864f9b89363e6a919cea5142536a66d48e3aa3cb34f48b84e7b9cf64792714d1e11c5244a262bcc571de948c631a921a9a1717a4685522fa0222e626d4d2051b5148564d887a90f5627148149214a45b17a426480c51d7148ae79c8e1d146148a6366862d0d7d462e3db83f12315344e15c8d4d061136d66da8db920b2249a68dcd1b1a25489e0f98ee2a44b292c6e350e79742439c5d152238ade174c7855221a24617a4888521f9f46440a852c3f11a4e373c852521d93c2477290dc85f0e814836168920c9d070f847415079891a41e290ccdcf226a349a90bcaf923c13cfe24b8f3e9b1f1b348728d8ea42b35fc7235213834a069c6935043817e410a908c1211dbd483e74a8642a0f315c483c520d81220bfa905d1391ee548260e187f70389481e7238a06a40b391c6e1520385723a2e6f68e8aa4032be48f08b14a3ff2bc41568af2a3fb))) (q (ReplayFast.packedGroup 6 0x4d2c3d5534fa69e47243d38de3269e1edc10181ff1f960fc474253518c0e4c2a9a7c7b30dee1ed2673c4a10bd2339a922d10f1aca399a673d32d0dc6339c922534d8f5604ac9a5c3b31aed4d2608a8ef89e0f094478350ed9f6a356c87653478f622b748c38f66a68b3ed48ac8d76a6871b0442e86bea68318b43a293029e873d2c70e8f42a67f1c043db4e47a052391a901c34b24053f7e3a48fde9c7f157c71f530f8f56061c987533d89124302710c6231c41451e2269146a677099c9784da38c76368a85cd139225236ce6aa8db29c6b38d41c183872171353e0ae8d4f0f5d397e3d785591cbd4bfe03f92fea673213c32252c1a5821eb280dd01b0f694cde5cc8f7b233d4cd63d58161009637d2999c41b0f5e131c7ea530d861e4c346f653318a3a147c8004e278dda35aa7e6c7b507560d747194d8f9a96363a743c3f11d0d338626386e719c14b2e22792ca9d1f32bc7478fcc987b30f43d84fdf8c5a4cba7dfc7ad1f7e17a47ef4e418f5639043ee8e26a3631ebc2ac932f098e18e431d91b0a65f1564981532d89421b8c2f484c70a1d328e3d785591a15476681791d9207541ee0d0907a994f329c65151a9a352049c6954f979f2e1eda976c08325d94cae1f882bd20c530ee1498c3aa6530cfc96f5327a0ea372a95bc341256d4b9e97382e2a64b1ec41aa826d22f9404e3d8867320253b4e366928098bf317c7695323a2524c867448b34a63f369c11993049f9b155c7e652678f6e499c74c531d925203744934ecb8f523f3c765531b88c23c127bbc2111eed34fe0f68d3ea25f0b0489753198f6e0d7420c918aa62f3ed47fd52df8f4e375496f8d2aa2e3105c8b84d138912377a985d30b0c9545c61a68d62a5470fa49514d87a0a2349a988d3111b0d32f665f8cbd22e13c6670e901d0f5935866b089d71ea242c44d889af10062762737d04d0741338e3d784c901a136563d38e951b29310e62187a89d273a4c6f086f119c531462f48c509c5f35947174db19b6239ba851cc2321453e6694c8f9899a7334c3d44dd19ba21ec28e8d1d10f6d491e3489246a2e732bc8b94df59bea1eaa73cce790f553bee0d38efa9fdf33e47f752518d2249428c7d18f0f5d46661a191989d3b3a743db4dad9b5a1eda72dce5b0f6d496e92d87b6a0ff17a483f5103a2061eda742c7b71d0a3c7a982d3050f5d3cee1628f3aa00b02cc8024f2380fe3c8a936c7ad24da3c6288fd11f0f5d3ee61468fb8a5274a4c3d75167851e459a823c363208d48ee91d8d12a62b30bc615903aa62730d4618903aa0ab415469451eb9a9647aa924ce951de931261fd83eb22c141866f690609d8f3b1c6248ec49f2b2c9c90b8f949d233ce47484f9596fe3e528d8d1b10f5d49166668d2c9f2b2c7c7ca9095248946a67208c47235138063d88e010fba3b1a8aec3e10332020c16f82e318f632648ae4ced99da4922988c28b0f61458e3d8828b22c54c3e0248de89ce71eac1198d02a2c70ebc8b14fd389763f4c2268e729a8f103c6a34f8f820a3e3a986d1c3024206fa8b5c25122d54c2e418864698873e7c6958c431bd145ce3188d6522e54c266968e0523dd37963488de4998b33143d74d3f845a043c69f52f7a5ee1ed2623ce41188e35da983c4c70dce355a982ceb7108e3ae2981c8630e814aae9558ee18ffe3b82980c08125ff0c4c1714ebf9d7e1eda97ec509021a1452957c7b10092313c95752fb8f6e1a7c75fc8611d7d3cee03c8f3a9b0f1ec41a58d86a5f31ed47d192f784c645e297ac7ad201215bc7de52f39d122ce2978c7b11d0239343ee8e00a17f459485f5185a30a3c6a977c7a71e22324c6ea52ed83420f8463d52eba13240ea974c21903de0712973d02b1bd94b963d58d2b1f3e31d4868526fa4de34aa73ac7c31cea1cc47194d15843a3452971c7ab1f3e34ac09390d09c0f04b411c81e29b7736ec2ae855f1c0d4b863d381831f3e375496fc07f1de147fe75991fea5bb037c0708edca5b735948c75005810e401296cc0791de148ce3da8183030e48cc7cf52d78f6a48ce1329232a5ab1ebc2e685e71e154b4e3d5814f075e39e26bcc7a7043a00f47124e11843a33fc8ae81211c2131de63b90b6a5934b243db52a18d2e4a843db4eab8f560ebc0288eaa9cef1d1473b52cda59a1a046bc513798d6317c18251b7a29246da851d0a3226d4ade3d5814b256d40de7a787ab138a273481b51d5940a427c5109022a17718b485d50459cd241147284f2f857609ac7974f238626022c0828f229c5f34847174d9f86963d161368c62a46742dc6264e6f9b723d3c4e6921d140e39bc9198e46a33f2ea4840ce17210144be19f912e9be71eb42f48df2a31b46346e34ed59daa1ea27cccd271f32467a93fcac724fd4abe3d88ecd10323802628c56f18a23e9c3d44efb983e372c03d8efaa077275c4ec87ab20764aba6f1c6d50d3e378a86ecded21b939e60c380491cf137063db841b1fd53b263678ec89c8f36e47a789cd243a35fc7238dc113fa3d146cf91d51e854b468de81a11fa94b3e7ab91e4a59b40243418d78a49b131c92652cb8ea24a02964c3f31bf536261a58049009e362485b52518c464942963d1cb0552432a950c69b0d2e4a8281fc2b7207d4b163668e8f1e5947d68fa8d26a3131a448c451f5a42643cc8fa4d71846635c270cce191922) (q (ReplayFast.packedGroup 6 0x4e3c72b938b24294e164e28d611ffa282c9c287ad14224e249c5918d1eb947ee7ad91fb1af5408e8119224a71f282c84f538d9b5e3d3a9c5cdb920fe24a272bca0b140e395a9c4c7ad14223a949ac5387820a01fc07751b78abe46da9c2cf5314163d6a811ca0b143e408a823cdd501dd33162f48cc49a9335844fe8f5314123d6a678ca110f5a3d4c7ac8f5b1d4a27f45044f659eca3822782cd51214945168ab82152525412e36a84bd26854dc63d383451e213bee6128efaa5571eac6d38d5b255535666ac87b09c93020c1f090cf834a433a68acd15043a04846958dd51c9147f61f791609ac708f41f784131ac5341632386451cd2432271ecf871c793b866d3822f1fa9460e8c187aaa0731eac11781a902ba40e2862c7ab076604b4862823900a23b8267cccf91a0a383a87ac7a7186630c46ea90f4a1bb0af486e4f81963e4252846d08d0f6d4c865888f8726414b663d38ed125b146a62b785cd235135d66ba87b69ba730a46108c250f6e33646e950e187c2438474c51e1a42e478488b8f80a323020c63d5315a62a46448fe50c58f5601441d990c4a6370ecc6c2501d8f6a09a48bc4ebf8f6e1a9475f5133984e309420e9132a24f1ebc2ac91269e27181c18a8f129a8f0f9410f833d1a8d44261ae841b221141ce0a78c35186230b41d692e2a24f1ebc25e91269a030874680513da27a41ca884c1a122114cee99d87b09d971ea46598caf0ea2113c76550398f561eb43da83ad192944462648c471d7136d62d681e90f59442615e9108a6eb45641d6921a9aef3b846bb53779ec22b1c8564d5f8ec617bc6af5337a1e24cda851cd271d6600ec8514d858f620d2c6c2509da6061ed28d6c08326ff041c724c03d01dd41ee83d87ae99231c043d9517d8f620d448be51638f62458c145835100a232447244ec58f62099c1448ec4a3f747549124fdd88321b0a74cce99104e37ea6eecfaf1bb94d9e80493671fb93d961d283a90f81311e3d98c470dee1ed278fc7b7057a3d2c7eb8a109d170fdc7454c3f876e4712745c2bd1d1531066208c3e988f07fc1018fcb188e1edc1f882bd1e3d311e38087b2a16f42dc7744c958f561ed46be8df1192a311a77ec3651df9489e0c18121244d46de83c86d1236d3d867b08f65222e2ba2787d017225d37161f88dc4a6f74dec49e8daf1e1e48548fd52bf946a4afc50f4d5980a20ebc762537ba6f61ed437b87b2a7071ea410e8cdf007a3e829b7c2511bd54dee9bd81990f5935fe6dc8d7ea6f74dec0d087a9237a4704685537b8f524dec6dc892926de27f40d081a5034e1ebc25993831ab2405c9bf90bb0f560af43718051265646b41f8909d1f3e4dda6acc1a103321eb46dc8929124e46f43d88d5926e94e0e9b781a1147a47dc9bd81990f5a1ebc6dc8929096628444fe8927237a4e0c9bd8db9124e24a49b781990f5a46f40d087af09664d6c27184dd09ca173c2ee81a7034a1ea46da8d2704d228f48fb8a11043a27f48888fcb0f563ff402883b3140a3fec50d8a31144e28a481c901d213206dc2d9931b26e20ecc0288269020205cc8be82a71daa40fc312904aa6e3310c74d8d0303164dc48a285e908c23c143298cf10cfa14543e1858f1a91451664b82bd22894c6e3d583b300a209a49a58eed0202061c0c5917d054e4dc433a931aa7071ec49ad84e509c6473c9c181990f5a1ea40d381a520724074823912d0f55411e8238d26a70728c450d8ffd14094dd63d784b326b613948e74d598c7a068451e91f71b7224a43d784b3033228443d687a9124e08748de935b09ca138c3d58ffd140a286c5188a27207240740db8de1208e412c6ac9212a08f189482387450f654dbe9b79374a70304b49a5536fa6f636e449491bd26de06843d784b326b54dfe6dc8e4512514dbe9bd8db91252174c9b7537da37a2034785537b9e1e48548fd53798daa188c81c901d26f1444688881990f59411e32286431bc239a482387b0a17b12f437090bc9c6b375471a8265189944467fe91fb242a36e48888928a6f337848f79040a2234dbc2f491bd0e6e068488850c58f5604b4862524fa49e44029bbc0fd1d3537ae61a8c2f21b94ce699c8deaa6eb06643d6537383523c2a9b8c9fd034206645028a3d0f5a284450d91f723fa28c275ac1b903763ad29b7c1a10f5d3e863d48a27213206dc7d04c8f991e3264184536d939a48727e1d1651f8634a29b5d225034228f28fdc1a1033228f48fd536997aa0f2c5e953678bd640229b2c7b51a5637b413282e7193631329b1d3031f914d8634d82cb1e594d7e3d392fd1e214d766a68ded0436044c8cb4dd38f6e10647d78dd29b1b43946c6535b8f5e17a4785529b8f6a0ecc94d4cfb8c5a1ea43a48cfaa6b3287c51a53578f6e0fc415e8f2499cb1cac39787c299a74d0c36186a12291341e3bf878b1a0d33ee3d386d508aa33ec6698ce4987f30fc76253559ce64b8a8d4c5e70b9547668c891d8a0c30ae48304ea1892613ca7cacb11163e2b1c7298acf15fa2b948ef8f949c8f27143d587a91362391a7f4cfcb1fd1364e6a8808d1b261eb2850c3530f8144261f891089d0f3a1c3db5273a4e61eda7f4cfe90f66132485d87a723921bdc3da4fe9840607fc7f487010f6538e634c8e38988f1eb40968c4721423a8463091a8a6a71a7c3518feaa2fb1ec4134917ca697) (ReplayFast.packedGroup 6 0x3d9c74691b5210a3dac5938e28a6e712f485d93732792488c117856f0ba63ed42e58fc102be1ea46c087b1045e20cc7f48f76a2173ed48ac8d76a6e712cc9b952b5a4964ad26fbcdf71f9e1ea29b9c7ad0ba64f249b990bb07e61ecc3808fcb1d094e069c093c9097a15bc733910b2176488c1f88dbb1b59442e3d890bb27924e042b78e671992442c13683f1097a3f047dd922302be3ed43d483b31ff60af43d9862d1cae1b543a28e8106123b3417f8c631f5240fc6a891ef227e192c70786071fed442e72e9245220218e4371910aa703174c9e484bd0f5a4dcc85d83f327021eb485d812d279a3f229c0c7b1057a4e042bb8fb6a7034f247338dbb1cb53eee25e85d31f7612f485d93c90ba63ed47858e6702be4e0298dd31b0f6140be3d489af205e4ee29e6c6f70f65479e6a591e6a27f3ed46ad8eeca29f453c69451efa3de213c89f50bb8f6a1bdc3d951e1a3c22c529d6c9cd27593f3e0a58151260944fe667913ea3df333c8f74ec38ae615747615373a37a4dca6fbc559260939762b9855d1ccd4f269e4856f1a4215dc3d691bd1cb934869e4856f0f5a16f42ba85731b4e3ed469093c90b7a15d42b987b523664c0c3a287b29a4304b43d98d210f6236046fb4d219a423f3c9ba8d76a5b7485c92a4d758daa18b46bd4f0989924d3c78450918c5a412a7e7c7a90e8e14cc38287031f9d49c69389084a7972b3c9e54ed7a40e3b5a7e7c7a91f9e42426c0c12d076635da6fbc7a90a6637da750c7b11d421ed2756ce9b030e3712750d3252536405a9e5d18d276d4f2631693c90f6e1c043d953c9a7921ea425e85d323c64f2c20d87b30f521564380874726063f2c3da83e126ad4f2e15e8fc70f654f269e484bd0da2369c7da93cb09f617a428285011d423ab43d68d81198635d496d86350f624e043da86f70f654b6e36884bd0d821b247ce869525b54f269e482bd20461eca9e4c62d27921b6c85d8329279a3d4c8a884bd0d3e14143645151a2a21ffc6d38e870f6617a499e87ad248204b49a25151a2a21ed27a9c9c51ea640a49e490bb067e249c7a789cd243a3d0c7ad85d3097a1b6c563833d06560ca419d832706464f347d487ff030a06240c181871d122c447da8b1f1c163ea43ff8183030e12f42e98fb509f617a428291a11a263c343d686a71986115c8308c491a523bbc1828d33011a024c9e78f9e9c171edc5ea92a3060a0c2470582651f3e13ec9e34e0b8a0e425c27d85e90a0a382c49e8f491e1a1eb4509909f1b2626c490384572406024c7af8f9f230e47cc6d88a1b1dde1ec456d8f6704ba371c6938e8d236a374c7b58bb11f294f3e12e8d26a17712f428290ba9d0f1edc74388071bbd4f366d38fb527963a6c3da86f70f65377e3db83f106ba3c729e4d3c90f6e1c043d953c987c2174c25e93c91f520b8c04284fb0106377a9e4cfb51b4e4f2474d87b50dee1eca9e4c15127914f2e8e093c98296463a828c0c320a14f1e2828d92a78b066472e4e4b8296106c1078e4b036206bc759521fa43e1eda8efc7b507e23e8c7745085a10a477a9e1d1bd2665387670e91aaa66f44e499b4e3d9c7a44a2859c6e121654f061f683e70f8136ce59d8b351a82366c6d94d73810635ca9dfcded05720c2a9dec4c7067e1b5c8e752818f4e3bdc9b88e952501317e6348c5e9a27174c6894edb830e012476d53bba71227f48ea4ea18ba63a8274ec7b724263a728edc08509c24dc271ace350f6944666f7877126ad4c8636a908a9d3f2b4474f4ccb9996191a71ece3d26413b963da8eeb104a3b9263ec6e3098e45be2f4916e9907320c63e4da18eb2368278bc1630f554aae78a92ab1e2d3d161f88f44a30f461c88c5117a50e445c8ed53b9a4ca48128ecd1d924094ede93091df222f445c572517d8f6230a4613901722f9477632e86570c95312e7cf8d2b18963ca291bd1bd1b4e48da6dccdb923ba27146bf4d779aee1eaa9dac51d0a1d324e6508c931dd54ece77a80ef0966146c68c53b19bda0b8a9d7ce1d18ad31ce3d58051046631ca9d6d21d1d2e36ba9d5c34b185e098483053a98dbe1b2c36453a7a40a3a5c8df53a58e8a4a9a9d1c7b11d664c929d0cf9f062e0c648b0520d87e209b4906539f80fe38929cec3f106aa09b48d3539b857a0fc490990e0a7331b8c94f53978f6e0fc474153958dae35e29c9d22526ed4e461f9819921c13d8630486cd0c9547ee37086a10d793aee25c8eba98af28449024c5b98b6315a6d7cdaf23ba27149324f559eaa47ea9aed35d0f4d354e9c68d52a3bf2bfc8ef525595fe49528edcaff23b5456e8ad8f60a31b456c57550ada15a3d8290ad0ad15d5371e5198dc6a3ef28cc8fb4d619ac228227a1cd6114153d4e6b08f529ea33d445044dbd9ea2282a6e1cf511ea546fe8df8dc29b7336e46de4f4f9b723d3a6d7cdaf1b79310e62187aa992b32543d652458ade49126d8cdb11e854e2e3fe87b11b0a04ac80b52d9984e4b626eecddd0f6d358e1ac8d62a07340e43d65133836244ca6c9c08b1b253e3e7c787a69caf12f485d50eb8ef243aa747ccb11d1d408e38087b6a0e741cc3d550379b4e354407e85129d333a643db4c3b819230ea8b9ccb322e53fbe7f787ac9af71b8c88086c8a51b4404956508b8c46422a678ca3d138a35843d68a1119e24a346bd903720454e3e7fe89c51ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce485c9139212a43c490b8b99258a32e47bf91ed233d363e3db82bd1d1226c48588ffd1b7a4e244e28b7f0f662d0450887ad1d4a370c7ac87a90f6a0fc45c88adb0f622f5458f87a7125235fc9038a1b25223d745638e53215a46d49438f6b19ee363c5889261164e2ce485c9139212a43c490b8b9915ca3dfc5679081221a4dec5d48a3d17422e8c8e48215071a0e246d6808307c23a0c20a840d03fa4b9c1b8836f256d363e2af855d0e06363a9aac7010f653f0e2f48fc29d5b01441d98e2d1d59361e80b8d86a0c71c043d94f8f8f4e08547c7906326a936d65148db5144d330661a8c33230d32e665c8cbb22fd32fe65f8cc122fd4b166158c2d230d3e6e2ae8f9b2589408e66590229feb403c7a4507d9ca649827cbcccb20453afe75f8f969f132c447448f889997332c83e8ff525861ea283ec1990f5944a68f184cd1cf946768b0919d1f3e01fc18f82e2a1d71b4c8754f8197aa3e04894901120f93a86263935a9feb1bdc7fa52bf9b7a4afc9b5520d8f621ed49068ea0987f39fc88283631d39406e80d8e3a9eef3ce46264ff599963fd40cc87aca1bf0af46f690de9feb131c31687450f6a332c8de87a70bd23fd43d88f7706ba30fc7d98c3f0f6a3ddc7fa8fb519921574988928c9f673ecc6859237222206a40d881af214643b416182692276372471b926d1cd23ce4748858b199e41ac6264c3f8f6a3ddc1ae8ff50f620ecc66591bd0f4e131c2f48fa50c5a3ed41f882bd2622466c94d873d1a1648dc88881b1214630fc7258eb3073e0e7486a916b21f64d743608c5321be1b5c83b8d2a9b9316846e44f779996131c62885e9237a2ec47bb8ac71996131c7fa87b50f620ecc7f691bd0f4e17a47d28c511f6a33242ae8ffb22aa4a343da87b107660fc4136929b26360d2c7669017066a314c62c93bea2ab1ed42638c510f6224a47a78dc322aa26c46dc8dbd1eb63a9495f8f5f26d646f43d385e91f4a4dec588939d07e20af438090669eef342c91b91111eed419e74493cb163e2c9c59c90ad1d1a3db43da87b107663fec56e87a717aa2dfc7ba90671aba3bb4714833f16813bb63da87b107662b743d38187007a35747768c5b1c524e2c5a050678f6a09b45c88ded20ca41748338ccd168247b49054ff59996131c8de8c511fea2714419846308c2394c7f68b1112523d3c6e18ccb098e45544d88db91b7a3d6c5638ea5257e3d7c9b590ad1d1a4dec9e591bd0f4e17a47d28acf0c5a1ed4814855d273e24f47f1915907660e9c1d883ad0e023f2c9208adb17621c0c24d8ae50a1e485c58a8b291ee24bcc946914f0582379c2cf8dd71cfd4bce5888b1525e62f545c887b512521e9c58f8f8107e20af47448b231b363c746d98b7f1aaa43c41ef83db1f0a3ffc7ec925d24fe47b48cb8f1f2372472451e4fe38aba4e7c419846308c2394c3d38fed277a2c444948f4f1b86332c2639155136236e46de8f5b158e3a9495f8f5f26d642b4746937b279646f42f48fa518a22b3c3da8fb51fc63fec74d873d1e353a6e6bb8e9b1ab604ac0c48185030e062c8f68e0d1b760fc415e8fa917620d74683917125fe0f7c1ed919d24760d1c13592331e6a3b4483b4d078f6a0d7415e83f11a0d36ee0c38b910f6a2c7c1f882bd1d123ea45938f6d16fe2ce47ba8dbb22962b6c57292171f02366c8788fff17aa4da41e192fe9feb342c91b81ff1eed38362f484c70c5a1d146bd926d0da61b2c706859f19ce4d9c3948ff4a5ff4bfc9b24dbb968236ec89c8bd51ee5341e6dd8e7e9e37332c8de84c703f64d6c6288fb51fc615749cf883308c617a431687451fda40a478d8d7b265a341c38187550ce235947e590c12556163479c926d1ab644fc6878ee69e37332c8de84c726b628f46288fb51fc6284449e89c51066118458889291e9e370c8aa89b11b7236f47ad8ac71d4a4afc7af936b215a3a349bd93cb0bd22b3c31687450f6a2c7c1f882bd1d122c9c7b68cbd0cbe09b47e592410e02313478d849b1e3a356c6f78e0f1ace3fdc2c586071d8132f67448b39163e2ec47298b11172224a456d8ae5242e2c547c08b231b3635543808bd51b662dfc7c290f124fe3ffc65e9282a73f118c23087a71fda4ef466584c718a218b43da8fb50a064e7c1d687b522b23f2c8de87a7098e17a47d29241265603e407a81bd1de14cae74d932b251a02e4970539f8f4e4ef48de84c70bd23e9431687451fc63fec7798d771a06356c70785a10b3e3fdc8008d3d1d2a4e7c971532b9d36061c0c1932b1d5a03ec96f4ef38f4e4ef407c80f5020246bc7788ef31b8a021474a90c10e0638ba9cec3b31ff61e9c995939d06aa37546e28ead007a369c07b8fa51f254b863d3833f058243fc0428d1f0f4e3bc408581090f6a06240c1816525c24bbc8cc93c0a4572f5478f90b9237248ac7c04d079a3a12842f491bd039a07ec9ad85d526ce341c78a4cbd997a423a9e0d3c1194231327f6cccb0e8a1b343168ed31fda330c26391551b2a11747518d970e0a47aa764c5d50e863b22927c64d0caa486a989d31323c946c63a391b09997332c37b87b4a29f44048a74d5f9abe131c3d6924f0bd212843c6908b1f7e1b4c365875725e9332e1f893c8a0d741ac7604d8d8c461c1c3848d8ca3f713348fd52ab893e43fc2c692aa999f333c66553c99f961c047424e29959e) (q (ReplayFast.packedGroup 6 0x3a967ed8f911a5541769aa8e670f66106c38087b699f71e9c25e855919f5399e73387010f654b06307866d1b053d8e36b833f1c41498e56387b115b6394c93150b79a56099485b50498ade41228ecd1d9237141262f493329ccf4d543db8e6720920af49c850498f5a15bc9aa873d1a154ae61ac92b89ccf4f343da5199873e46628d8c56f0bd23e927acca111b514d569aa87b71eb246c4733904925863d8a824d29b0f6a1eb4758822f03520d8c82492c11a4d399e7ef8f62a3633d648d88e670f5a3f2c7584e679ec615bc2ac8d0aa3633d8c8d887b2987f1b7c36586c09ec73d8c7ac8c3f1f963ac261fc6f70f6548d6740834b1aad3d8e7b193550f6e48d43da83f11b5a30fc5a093551cce3a2458887a90f5a15bc82e8f6316fe1ecc7ac92351d4a28444d890b120522ec458f8a3d198a342c494855d138a33c47fe8d7f1b7a481c9c4910d244a456c7468f6b136227144948e8916221ea426385e91f4a3e9c3da826d076640a45ea87b7163e2b1c85c93bd159e4f2c6168c31186a376c59392e301ae2ce449e8951245530fe9aa87b720ba3d8c3d992350f6a0fc47ac8c3f20be3fcc9e44c3fa6aa1edc91a87b507e21ea415e8f630f5a331461f4e678f52131c3d685e90ade41747d287b326aa1edc91a87b51eb2399c7648f9b188e0fc413682bd0c5a1b343a286091aae483c83282d905b63bd27cdcec90f5a15bc6858cb10aba352c7cd4ddb8f6a049c6ed8ee49d933d8c3d993550f6e3d643d692350f6a399c6658ec920f2131c2f4856f07e209b41a582cb05fe354431686cd0e8a1824920864b23ba483428486e9259a383c6ad8fc89ccf1ecc83c85e90ade399c2af8e7ca0bb3d8c3d693550f6e48d43da83f10f4e36b491f4f638f521eb42f4856f098e3e9c7ac92350f6a0ecc9aa87b71ec641748d19095082a10340fe862d233942568d18e89163e2c4451e89b121621eb42b78ffd1b7a4e249128cf10f5240a46628929138a35fc903910d22b63a347b58d0b0aba4d543db905d168248d43da8f591ec62dfc3d983f104da0ecc7528a1117aa2ec485c8fcb2309467671682bd1f4e0fc413683b30f5a4c3c86f8ded1aa20c2483290ef253e33341a486c11aee37a436b8d5b233a49f470750b98f52131c2f48fa51f4e2b1c67b89c512523a245888b910f6a1ea481489b1163e2b3c9e58b27167242e489c909521e23da45cc91b91efe42045d4902d19e6479490b8f4b15ca24f456e83551de63ab29deccf71d122c445c88b1f158e4f2c9de8b27185a30c459c90e7266d4ef667b82bd1d122c445c88b1f159e4f2c5938b39217244e484a90f117323dfc8408ba907c2020c81692e719e64ef483651a3a6aa1edc8d1840d082a3d6462387ad20ba46dc3d9877b1d9241e43d484c70bd215bc91a87b51ec63e947d383f104da0ecc31686cd0e8a18249148d5726c2483c34a86e90dbe41947998d65274246a476f8fcb18de38cc3968e74a3471eb482e856f1a1632c42ae8d4b1f3541763d484c70f5a17a42b792350f6a4d543db8f5925363d8c7d383f104da0ecc1a582cb20ba102c20e8329066e104c19991a31f723d146628d5106220c3c9ae8c2d230a3fec716812725c63e8c7da929f206e3b9496c91131c9a045c653535d84da0ecc9ae92b11bd93d8e2f4856f098e3e9c9aa87b707e23d6413683b30f4e48fc20e81fd057a4c3c7168ded1c8a0c2291ac6f70f6546de2f4907f1cba46da658ccb11966157c91a5329986630c461587a701724ca26c7c7451ec13d667ac86f70f653d667ac87b526aa1edc0cc8fcb272d4d5e2b9855d231d3d667ac86f70f653d667ac93550f6e1ed47e583e126ad3d663d68f590ade1ecc935c5d123c6435c9354f59a6aa1edc3da83f11eb2363c20e8dac9eb31eb491f87b315b628443d68ea5136242c46e18f59125236e46de9389158e3d7c3d88e531ece18946c7856f0f4e3d8c91687a920522e443da935517aa1edc5d88b1f0e8a3f2c3818705138a35fc9038a1b252246d49438e89067e3dac8a28d8f0f4e0cfc3d886251ec61ed49ba87ad0ade48b49aa87b705961ea41f8925502963e3a92ac7ad1ec61c14381856f1a1945162f49145246a459420e8b7f1f2e496c9bd8acf15ca485c92a8b2716723dd46cd87b522321edc16583f11e4a10743d3833f0c120b7483a8ef5211a3a54907900b0c8e1aec7f04d9ba12a366c3738ce121e242fc7ff8f9121b13d8e3d98d8f26aa1edc3da83f11ec610746d64f6397624d543d68a111d4a1ea44d88d8f0f6218947448b1f216224a46dc8dbd271240a44e28d7f240e286c9488adb158e46d46e18f591eba3d8c72992871ed647ac5889261164e3bc449e87450f4e0cfc3db82cb0ade2f5451e91ab159e2b94750921722ae2c545918db31f0a49fc941895312a2147c65e83e101060cdc9738ef51a763a549984ef18f6e1e9c05c834f067e1ed477e910501063cf477880f3214947ae3d8855f0aba47aa6c7c7ad1b1e41fc6c787b30f624e3c7fe9385138a18d43da923116fe2d043d4902913624d543db83f10f5a3a945088adb17aa2ec458f89291afe481c50d92911d122b1c72987451ec646d49438f6b1f961c0c38290e523da41f49bd8e82a3db3d843288d569b1f1ec431a87a920524d545d88e431b1d41f667b8adb236a2c445c887b1163e41f45678b2715ca) (ReplayFast.packedGroup 6 0x4c841d98feb216a3ee49e69063267e3f2c381901d237a15d42b7928b1aca1eb495a8f9d07e604b473c92f71afa442c982501d8e0a1c0c3808fcb0c6a131c3da932107663fac85a8fb920c64cfc160901d0e0a1c0c7e584c70f6a4c841d990b5067e3fac831933f0bd212848d88c5127323fec7138feb0766131c62885e920c612849cc8ffb236242d47dc933f058202e499491af25c64c7c6b28ef31a624d3469390171e0d389e713932d20460cdc7ed8f911a12333280ec7ad1f3a0fcc80e8e7922f24bdc7d78ddd05320cdc6c08da71f5637dc7d2855f1aca3fec6bd90c11a56317c8ed510b9b4e442a684d2f71a554c7e686931f1a1244cc9a68f0ea64342d43da93211f961c048815321a79a1ec431a906326421eb47f584c72362418c25085e90ade1ec437090b5067e4cfc658841d269e3e5c71392fd26be48e47c9808500f206bc74a803b2182349c69a87051c5d32c63d684c718a23fac8d89063094217a42b787b10c6a1b8485a833f0f6a4cfc7508d0b19624b542ea855d1af644047e9932d1f6a3e5c68e8333066e415c3a28eab1a6243fc7d18d1f0b1a476c6668e951e2a49b48ac93310f161dfc67a8fef1c36407a880c7ad0ade342c2ae90630f6218d42638cb11af6440475085d525aa31447f591b1094217a437090b5067e02e43a28eab275243fc8a680851a3e16348ed935f1d2a3c5493680f508c240043c5877f1ab633d47f78e1b0f864d146a14ccd8f5a12842f4856f0f6a1bb47138e23199a4c5c7ed8f911a5634f47fb8dd6a03b1ed41b1901c9fd73f2c37b87b51fd61c0488190b49fd742d499f87a90f5a15bc7f5841d24d53fae99f90b505821c047f587ad0f5215bc93553cda16a4f3420c933ea007404c80153cda79a4dcc3da835d267d4dce9b986f9216a1edc16090bb07c2475a9b9d33f21763ac43da9373075a37c470a90630e721ec43768e12a6e74dcc7cb50bba16a42ec20c933e9baf49b46eb8d5b220d3fbe3d68fef0bd6339285dd0bb0f5a418c85a8e9d225e17a4250828b0dc6131c7e9929f249a3e5c38092230f5241c4922512f851644bc97d4e9da79a1ec43d690631d3a3afc74e87b10f6a0d743128745098e42d416090630dda1eb42f4856f1c4e45bc7118f970a2e136c91f90011be6370275fcebf08c6130c713524d8ba215649264e9d9d3a1eb483192fb216a0b0419f8fd09d3b42d414882930f6a1c0474e50b5a16a418c85e8f3b098e43f495687b70d3a1a846d18eff0c5a359492093411cfa45647e587b51a5e35f497b901d025a0fcc73c8faf2216369c1179304a2171b8c8858fd32496471c7674eff8dee418c85e90fd0f6e368c3da812d2279368e83192ad0d421a7487e87b70dc642f43d886231aca39f47e584631b463bfa79dd0bd216a418c79d86f71be93cee99f8f3b218a1ed49a0855d0abe4a3279dc62d04721ec437091fb0dee49043da8f3b22b204b46bb910b00963e8c77f8da30aba157c7554da39cfa1c142678da30c7e334a6fad0b5029e42f483187b5218a0eb46fa87b11f6a1b8499f835d1be2385439c8e12a17b42d483187ad25f615bc85e8c7d0dee42f43da83b320c6424485a87ad0c5a014497d8ecb02964d3c1198e7318e64d3461f93430dae4c9c96f4ecba0c61eb42b78eca98fb4cb463e86e3098e4ab425085e923623f4c34e86a127323f3c9c086f70c5a42447658d650f6a4d0c9a781fd26ea1b5c7c8934b1bd23e7c6ad927c987f133c2668e7ca64f1b5c04183e1264e45b2765d2ad0d423b2c9564fd5898e17a47ea50bd8f5a15bc83192fb216a1ec485e86e10c4647ec61f86f720c61ec431191fb21d64d9c3da927520c61ec485a87ad1b1a462431191fb0ade4bec0a7882708360eb4839839321ae3ad46818187007a369c8618ec31db93ad604183e1057a4e5c6f690e321ba3ad474a9044a6cf49043aa875f26cd30fe7e984c7255a30fc7da8ccb08c61a746af87b51c1e356c67693751a1607f46bb4e0f8f5a17a425084c70ade43ac71b8e0f0f161acc357859f19ce3a4c8048607218d4d9e31191fb0dc21eb42b784c7255a30fc25085e90d3a4d9c6b28f1523523962761cfa51d86133c75550d7a0c6188c8fd856f21ae39f293ad0b520c61ec43d6862323f615bc97d92ad24ea3b2e34e8d651a1542d63d485d10a66156485a9063267e3b2c3a892c31e121bdc8944f099fbe49dc73e87011e121ed48ac8575099a3f2c1f98f831dc23a12894c7a90ba214cc7658559258644a4831933f0f6a4cd41ae9049251a40e49495129a0c618b43d891fb0e0a3aaa961c7a925861eb2784c5d10ab215bc784862d1cfa44a435084cd21fe3954042821320693aae3818d28a52715cc94953358f6a4cd47558f3b23c549f693e926ca56b01443d682390f6a4ad43d6812d1bb14ad697c87ad0f6a478c09683f3076605240d592b4a3c71ed47d1901d1a4d3b863d68ee123c6080464a5049a0c61b8c7e9904927034e046654f01898e1b8c2ae873f0abe440435e4fd3898e35aa922c7b7083a491469a8e9ca6431d1425e86d526421a743508d6525163f4c73e4e798766012473c8d811b4e3f3a8b9c4b320c645cc6ba4eff8f623bfc7808e15230545ce25e85d30abe45cc6908eb6a0c7418c7a09354a0c7418c858905d0f6e1ed473383f11b5942c685886f90f6542c6733905d24e5))) (q (ReplayFast.packedGroup 6 0x1edc0d08a3d1b6e1e9c3d784bd033228443d68e1f163e3d443d98b111d12495c5d88cfb1cf61eac4e28ffd13624dec8148a0523aa4dac6bf9205143642b49e58e8d1ede401c7b48dd1162a35b46aa8f811c3e3a2458f8ceb237e1edc3d381a10f5e12f492b81990f5a39ec9bd8ac71622249c7a789fd1ea23ff48ea936b2796401c6e18a3d1b6e42b47468f6f138a26c46bf8a1119f61eac8149205140a286c3d98f691ba22c546b68d550c5a2ec40d381a50daa385c3d8901706960af41f8932504da0ecc6c2914b1e8a4c6c7008ec71a4e48641878fb50bd234ac8a9905324d1385e3da8b8f19fa3de470b8ba916fe46ea7c0cb411f013da656387b703421ebc25e81990f5a39ec9bd8acf0e8a2ec47448b11147a2c7c37b9379172246e47b48b151ada2c8c6aa8de3234a35045a08f8524fe1edc37b87b507e21eac3a282bd034e069440386d504da0ecc1a590171b3e3c2c1e483370652461477493651b124a9c73491351c753c2e7e387b69bc748bc7be8de31c2d495e3d592571c3e3c2c6a78b411a8e26c43d49029124e3d3c4fe8f511b72475467591bf0f6e4dac9bd8ac7159e46346e181a1147a36dc8569083163e2c4490a8f6f1d12401c89c8b8f0f661ed467e8d551ef206645088a05143627146bf92051ba246949178ba919d2393c7538d99207a2dfc5c14d4799d646f48df87b703421ebc0cc8fd50f59353e3d38ceb237e1edc0d091bd1a9e1ecc78587b519fa2e3c92b87b1075e373c70f82bd1d122c444938f4f13fa370c5638a3d1b6e069c0d28b1f1ea20d2c20c8d47237e1edc3d38ceb237a06843d784bd1cbd351e3d489b126f640a46a38db9159e2dfc8ea936b231a485485690831ede401c7ba8f79212e01448b18d631d8a484c7578f9918760cec86d509799d646fc3db8199142227f44938db9140a286c3d987b519fa2e3c70f8e891622068451e87ad163e2b1c84b8dd1162a35b459191bb138a2ea49428dbf1f0a487481e50db88ae1ec46e790db237a353c1d788070daa18b473b93391cd240cc7188c3d207e4b941168c810f824a8c6ff4f0ba4ae1ec467591bf0f6e373c15e81a10f4e1ebc25e81990f5a201c8de826d1bbe4c641f885e91faa3c2c8ab87b1075e391472b83931c023b1c8ca52578f4e33ac3d991bf24ae1edc0d087af097a1b5498c8e20a37f1c043d95097924e1e9c49e9097237d385e7a68e171aa5495e37b87b49bc74cfc5d54f89963e3e2270fce1f0c5a1e9c25e86d519d646f46f1819903421eb4685855d24ad378e6f187b69c3f1ecc67587af03421c043db4d259bc61eda703c09507fa381a855caf115e642ac6928e1f25761f0a866c26d1d8d471611a91c49adb2c7c7448d6ca0ff359483f51959cca465265bccb70d2a43327e4c34b0c121d147e586f70e063f248d98eb10f6a4a6c3fe81271a6232bc3d683f104da3d147199017244242dc6c4873b1d8e0a9c33a930aa6473f2c38086f7272e1ed27c3cf8726454d467029351261149667449258a4af157c6bd51cb93fa1f048e592571b5146ce36c87030e0a34a48d9914699d733ac88b8fcb272d445e3d986f70f6940f63da8b8f19fa40f27e2cc2b1f8933ae38087b29f8b1eb46198fc50ff633aa6c3c4b326b54ede3d784b31cf5485690a93b69a7f061410b8d3e9c7738ec6c3509384da0fc41bf4d858f620ecc027828d1b0933ee3d387a90bb233ea942c93d15ba4a148494dd195ba47dc8188dd09c630af4040831305c139ee2ec8559223d370e7a88dc29c6f46f40cc8e36a12727f449387a72032424c65f8d3b1eae39ea849c9fd20323304962918719be424a842d261210a33049628cdf2355424e8498e30a107420c88b4f3f9a963cfa9d7d291275e371a691cb851a454c868788f7d19fa2e429e6d3cd0f6e1c043d950038f621bb48014f7ba3762ec47bd50b5a6de34aa9e6d3cd0dee1eca6d0c5f30dd236829e6cfcb0f661c049e693970f694f369e681a10f5d3a5e74b8db89fd72ec470b4dbf9b3236fa99fcb7f204948766a08b829b7f33a46df52cba59639f29e6d3cd0f6539066d38e409d2f3a5c9b64d539d4e393a6dfcea71b7d36be6d78e971aa53dee7a68ba91b7e385c7534f5b97063d6a6a0cb351a813e2e7c58ba6a02340447bd4d23a0222e6a878d0f11ef53d6e8788b9a9edf2c9c7b74dc39b863d6a7a6cbd51e9933a65ea8ce89d4f2f5475350b7a16e1ed26bac4b51ae9312e62587a8a2d345a43db53ab986a4eaa692cd251a461a242d48e1f1c0946662049198a6af4d5c3d753c5a78a1eda75dc6991d75351e1cf8d469d1f133c7474d539aa648729e6c6f720c637949e64f6d9d1a3db29e6d3cd267e3fac85a93211cba1eb47ce935722e5397625e90630bd241fc72e855f1ae94c863da932107663fac85a8fb9279a418c99f82c1067e131c81191bd0ae615d42b791490f5a4ad47ce83f3025a39e497c8fcb10be1c0c6be8d65260a442c3a052f98f6a04b41f983b325f201e46495023a6423f2c81185e92642131c83184a1273231447f591b1203a1b8c3da83b3216a0cfc7fd8fd30bd24c84263906309424e646288feb23621c143818fcb203a1ed41d990b51f724cfc05c8351265243148d792e322fa4c7c1318d711aca3b3475092ab193e3dda811ceb10f593f4e7e9932d20460ccc19783371c323a9280ec4c70f6a) (q (ReplayFast.packedGroup 6 0x190a96bc4c720f54b2696487b499a735d4371932d1a7e334a656c7ab076e32b49874e638dee1eca6abc2bd07c23f2c75e52478dee1eca928c7b324a2491c96752518dee1ed2923c19907c20af47e592c899d333a492392510f564b3c1fb8d570596398c9678d57065e3f5a731cc351f96398c96b4d57a48e33a431a86e71aad491e6748c35259e020c6f68f6320294a8604183e105820cfc64c4c9da356327451e4ce999d21ec49e292a10aba157c6a59229248e4eaa950c62d259e0f847e592a1213a0b04914509d8332413c964909c99d34b3c61a87b11d16020c1f082bd1931458682787409d170cfc36b862d26863a2c3604d8ba59e1b846c591cd057a1b5c8a1c3e101063262967d2cf0f6542d60278049216a349a802cee30f6534fe80684df1df132a663f81b71d3232a43d987f7029e39a469f8c67200a450c3a284111c064584874862d241e3ca268ac1a7200a02cc03d83e1193234527b7cf6f19d22dfc7c58d98a137426c16f51c5882a0edc8e24c25984a307c3d753cd84264f349764ce999d23a9a8abd15709ca3c42621cc431a5531966328c689e933a5c7a4526fa4de1ea29c8d3911ae93cfe8728f3e9c5738ac3d35349a6921e9a6c3cd870f5d3f1e7e38ee29df73bec6ba4feb9fd635d2892d12524cd33be67791bea4e744949395131a79a44c28a0c1a1224a45027ebc2bd224a3f5a9c9d1d51eaa4e4a753cea71c9d35264e28c7f1a9135864e28c7f13fa35829e6d3cd1ae93a9e8928ea6a0c74494831512ba24a44aa7a6d1251e9949c689292709aab44946aa4ce9a24a33a27c3d1251f0d377e8928dde9ef744947bd5169a24a45a290fd125243d4f1689293c4a72f44949cb4e99a24a3a62967c7010f6d4b2689292c89cb7449472d51d1a24a4742881d125220547c689291f0a31744948c55143a24a450a790d1251e4139fe8928e7e9e4f44947934f1da24a3c72771c7010f6d3af68928ebc9bf744946fd536d8f5a17a424d8f149def3bdc3f68ef8a24b1c043d9528998f64a22823d0f3208d4c6601d9212993332641714d799caa35e277dc0bf1df5426e63d909aa35b0c5480a4e8b9d023a2a63bd3cd1ae93f0e7da8fc2997f40c465f50cd8f621ed47e6913d219a0fc41368c76a19b1ec41d590cca72302e410e9391067e46b2648cc9126321ed437b87b2a4df08740a78e6524dd4e4619f915ca1c343849c891bd0342342c3d64e71842639c288fc4e5223d3b563d491611da93e8e7d1909298d331a489281c91bde31ba64ccc991ae5327664e87b2a0b71b9c82d8d56993b327437b87b4993b327438087b2993b1edc0d08fcb272d40561f082bd05c542861a490a09ab31ec41aa8d58a05f31fc4fe893d275a39b47a491f7205240ba65fc9fd197d3b567018ed4983f307c61390149d8f132c2638f2aa1970684991509b85c640ac633909a9c8f24a47234c71883a1ecc1658fc6997f480465f8e8ca0f735d483d87aaa76b12649da4c7598ea31c40df4c7fa79a35d263ccc7918fd3bae64181211dd631d40df52c7a58e0aac8654e019c023b1c64e53718daa4dc2975cf5123aa4d64975936ca52f30d461892971dc531fe63f81be9c6b38d46ba4f49927a27f476b91ab1e9236d49674c439aea1ea401e821d0f6a310c622811f1da203ba9a4c03d26913fe610e8ff91df13d966ba821d0f6a048464181bf18ea07ac7b253b1857a0f849d84feb867e35ca812c4bd0f4d418e8dd9063204a3faa7a6d0631fd73fac7a6512b8f662dfc67e912a9e9b3a9c72753cda79a1eaa746cac71d3d496e7e5870124b544ae81290631fd644aa938cb411ece49c4746900719ee3d32989d2651dad499e3db83e10342499a8fccb1f1d1247e2817c93d135e4994817893d240a4c4c9d34cbf998232fc85591d89c3b46e474f5315a3564c5476b4f3fa2463cfc6944d559d122c7c81892711aa93b5e76b8e1d18ae47da855ccc1258a337a677d00724b233bc8554f7b96fe3db47bd4d55a37e48046aa4f4d9ef244e47a64f7b99ee3dea7a6d1bb1e9a3824895cea71c9d355689c8b231aaa44ac9174e9f9d3e47827bdd00722721ecc5bf8cfd1ef542ae58892009fd72e946cc4f7b9ef23dea99fc57b19a53e1e89c8f87245d42be3d589c5215d48be9178f7d1e9a393c753933f1fd542be81490ae9bbf0af46ef4cb9997232fc8554e979e9e3a5c3d553ad8f564e349d64ce9975633a27f5cbab1fd536665d58d98a0c72ea46744e0997523faa7b7cb8517293e365c18f8c9e9b2ec47a64e8d9d1a3dba924d2490f4d39ee73d87ae9fab3f543d753a7a74e1eaa890d1211ae936be6d787aa99031eac3da81271902382270fd19b216d35d63d587a71aea387c8318ceb237a34948c7855f26ad34963d38e1f0f56418c6928ceb03521eb43d987ab20c618b436a8705221e12f483f8cb31af535d667587af03421edc38087b2a6af4d5c6ba51bf963e3a248034e1f99d646f43d387b31c3e1b548df87b7033206843d687af097a370c30492570e8a18b43828cd51ec244546a591e721ee3a047e487b10dee19c432887b5186e490475d848b1aa249e27e4c7af0c5a18243a28cd5097a1c1487b87ab057a3f2292bd1bf0f6e33ac92b8dc303421ebc0cc87ad237a1e9c71c8d0b196e359292bd1bf0f6e1ecc20c82cb1f8d370e4938f4f13fa370c5638ceb237e) (ReplayFast.packedGroup 6 0x429c7a790f325d60d8c9129397248e35526b9cef91ae6411c36a8c8922a619d49924e578c5a395c9ca86c099a7401463f935b259228443d6862d0e0a1eac0c38d61138a28f46ba8c77043a00f404184c7057a30bc61689fd127a17a49c693ad25d63d549128fcb0dee1ed45c88cd3163e3a249918fc707e246f492391e91f4e3b745bf8cab1c860ecc1368cad1dd2107c65284211b3a39ba669d3430dae334a721c5e91aea31fc10e808326b600f426392c51a6e18b458887b115b6390c3738f6324e23be49da908ea5930af41f081991f961bdc964535ba00a31dc1f08d75043a020c9ad87ad033234048af8d11098e33a2688d0050f66432c3d7535ba6b640143d790cb0f654d6e3d9935b0f6231fc8028c7707c235d410e80830c5a1c1437b82bd1a2231ec8fd92411d5645646598d2f099e157c82a93431b161b5c86490e91a2a321c94483c51dd637ea63dd00518fe4d6c3d882bd18ee0f846ba821d010631ec7448b1f200a31fc9ad87b10e8a35246b089c50dee2e447298adb16822c440d08199147a284456392471b6e3d9c95e8d55244a4a349dd4c7b98f637b487492949a23401415e8fc6a51b4d6474b93791251491e0d091bd1faa4dea9add35b200a31dc6ba8e49248e372c7e387b2a3fb0fa48fe5247a48e40146ba80830c5a4a342638ded202a344472a528da51a34bc89193cd1a154a36697935b18fe401463b89fd16822c442ac855d1ac235247fe91d5057a4a343d58c7f22f6308c697924726b618b480291251f521b5c9a186c11d0237b4810528d8f6a2e3c9468b1f1d122b1c9e68f5f147a355c912937b215a4f2c7bd5247a00a35d4923803b18ee35d410e83e1010631e40908c830c5a47048b091591fbe3b648268fcb260638ca923d00518ee35d404183e1043a31ec0d38c751906392469387ab248e1ed41d987b504d23b927efcc7707c235d4041821d190618b463c8121238245848ac8c751fbe1ed47e59092a38347042ac8edea6b74d6c64687b3196a39f27c9ce81098e1b029add00518ee0f846ba821d010618b42af935b1bf60f1499187b29bf735d48028c771c9234bc6e583e11bf635d48028c7f18ee39246978dcb099e0f8431692131f261b5c9a186c11d02322c86e4f93a00a0f846ba80831bda0b8a6fdcfcb1bf54d6e63d83c9078a4d6a646d00518ee0f846ba821d010618b46468f9301b63a2c63c8c8318ea31ec09083c9078a413c9ad8d6f265e470476f4e8b991a3e4c9e690051d160f1499187b29d17132463f90051aea3a2c5088c7707c21b5c316934321ba37b474489fd263a3d3c7a886c11d022c7c72a82bf01b2254451e8ac7043a39245a08b1121be0c246458c8f04da43cc66f8d2b0f6a2e3c49e935918ba3f7c6d7922513624dec8579393247a4f2c74f92bd16fe46fc67b8f869f2731fc64686d70c5a3e4c9a184cd1cfa1eca7c9cc8d200a3e4c1e483c503321ecc9e68d7518fe1b5c891900518ee0f8410e80830c5a1d143828d2921ca395436087ab19b63a0489b8c79190631d491393631ade3ef48e08e409f274c8c3d9535b990631d482793031add44de80282bd07c235d410e862d21ba39a4647920f0c8634ac89b935b09c63e4a9e6d00503424c8c3d94c8d9aea40140418c8d279a4ec2646c7ab200a35d47d482c31ae6448c8028c7707c235d410e8083058632246468f07190e0b8c8ae87b30e0a34a424d900518ee0f846ba821d010617a498c930d1f793ea68918d75200a31dc10e80831c92342c7ea91c11aca34c469390151f5237b401d92109a2b39246e58d151a4d31fe31687b30dee40143d58c7f27223f5c83d87b325ae1d1438282c11fd639a41f08d75067e020c17192a1043a39243da9105184e34d46118c89191a321c8b2921f0f5a17a4626832d263230ac6168e011c4635d401e8c2d269234fc26d90449c4734647118f04989b1eac63f87b5243e104c2058d75043a31343d687b51aea1eac10e8c71185630b401e902b01de4edc0898c4518963cdc1208d9d1cde0e9c65291de989b4a241e2937d189a320c6958c6b01de455c90751058f6a4e447eb900525ae104c16087ab18fe0f846ba833f01060b8c9508feb043a39246388ed1220a3ee47e591029f731eb47dc9391200a41ec6ba833f0f5631fc041821d1c923b448828c711fae4b5c1608feb1cd20f8417192a10f661d142f493b72766401463f8d75067e020c10e8e491da21b5488253b3a41e4ecc0778d5118d63bec7cf8d271dbe04846f6833320a13ee69db87b11f720ecc909920918f6319c6218c851e6e35141204e018f620ecc700531998fe0f846ba808325120f146268c831bd944161f082c1220a484c84d53918f661bdc80282c118fe4e443d68fd720f61ecc3a287051fd639a46ba92a118e21ed498c85590e060cfc3d5821d0172020c9bf937525c64e1c994920f2152447a98cd0051aea1eac63f92a1067e087405c808326fe0b0496b83e105c64a241e283c91fae3fac98c9005058235d419f821d0172020c7f58e690f661d149c3810526e2483a98ccf9f1a56320c0908c4d1dbe321c98c4fd7a00a1ecc3a2870523824c0c7e587b522061eb43818c711a1a46f499152d7a00a0b0463f8feb1cd235d43d9874518e24b5c3168d571fae46f43d6935b275635d47248c23191a474473187b4a757484c88284e509c6)))) (q (q (ReplayFast.packedGroup 6 0xf840418c990dae401464d84c7239d326e8c9916d1aea0af46388c7707c237ac734808319321b5c3d987511ad235245638db71936401496793c514223a2458f8c33185e439c6608d3d186a4c1c5888b7f1ac227144fe8b410f622b749a38fcd257a1bf467b8fe70f56401496787b1075e4c1c31e862923013f9e7f38cd1125243e474b93591cda48948d591b52062480496d91f9227240448318b8f0ab20fc4870516da00a131c6ba808322d94d0e6389005057e4ab28b6cc7107c218b415e916d26854c1e80292cf278a1eb28c9c62d232541663d58051200a4b3c1d78ec520b1464e8028c7123264c1c3168c71200a4b3c7e387b30d9a3e4c1cc93610dee4332983cc71200a18b49834fc78f660af47e350058f5e401420d87ab1aea057461281a11e56030466c9272a00b1ecc638862d200a1d1476986cd1e5a1a64663900518e218b43668f2d0d220afc92f87b10f661d147698d8f0f56456439b934126c61ed47e58cdd024e0fc4136923518c6387a663ccc72435497e3d98c71200a1d143168ed30d9a3cb466e8e209cb700ec6ba534f947e4d3c51e511ba5a24dea7becb911ef9447688e911b18ee396c92f9191254607b48c351f198ee087404182bd1cb6497c8cc91f107de32146484f9f8f523e7c93750cf9aea31dc04183e11e7a433a759c3af1aea1ecc79e805106aa459c75991ff1cd6099c73493a49edf28f470e4c91a0d2324265fcb8f20c54c564fe8e6d262a32fa648cd4d20294c4e4e293ad0f5226c49894c7198e21ebc64892cea6271eac4e2902926253df67be8f6e9a47348c3d98b7f19fa4c847c68f4ca19f433c8ff4ed793fa3b5c65f52cf8f664b3c803874523ce4d6c3d88da523ce35d43a290050c5a3b4c74a821d024249dc8e081830f5549de967935b0f62479c3a2900724ee3f2c8ac919a9b4b1ea42ac8fcb24ee45648cd535ba3ce30d469d8d750e8a40143168ed31d2a18243668cd1200e363c967935b1b4a49443d587ad249e479c92887ad200a18243a2862d0d9a334469d8da50e0a35a43818f3ea49f1ea410e81211f3e493c6ba8f3d0f6a0fc43d58127186a4d6c10e81211f3e47047e5937520363202927d1c1249e17a467051e79aea4b3c80286cd0c121d148f38d690f520874803862d1f9632bc9208ed31986335469784c71d2a363c9ad8de526c23f1c3d587b507e2456477e8e1f23da194473f832f08260cdc20590871f5a429485b8e351aa23f6c9594e1f8f6a0fc43d8903f04da48d476680491c3d479e26390050e0a401c3da8d8f259e4d6c8f38d4b24521b9c3d8903f04da1eac94d92f1202e0ccc0d3925aa3230f848c85193898e464a8c0d181192e4a747e1535ba59e4d6c80387b4a6b74d6c80287b30c1245943d487470ab2363c73e92770d9a35a438291e71d0219443d886e305963d129adc7b322ca1ea4802935b0d9a18b49654e7d8f66133c2668e7ca2cb1ecc80290070f6a45949ad86cd0c5a1c1477187031cfa439484486c126860afc7408f4520b61ec28b2cee3200e1ed480286090e8a35d41f882cb18e23f2c382870322ca31b43d88c770c4a01f410e918b0f563bf47e285e9208646f41e0819926fa34342af87371aca126c69c8cf918c230cc6188d751d020d3c196850f201a4a02630ce3f2502318405c8ed10fda06fc68c826b18de13746318ff90d263f9269ccd75043a01f43d886251a72400c6f08f031c2a3cc4631832d2501410e63687b1200e1ed47e58c770f563f142f48efd1aea087431287050e06459463882cb07e234e48218e2f195e126c2be92a50e6e3c9c68d91d31976404c230867320063a049218dcca3a735d410e807d0c4a1ed469c8c2b23a6402c6968ed119f24a040f38e071fe13c9e63687b1200e1ed47e58c7723161eac7e283f11aea087477e82cb208601f4717857d195e3c9c6f7862518e24014304874518ca37f494081c9065a318271fc1051fe3044468c4e2f9aea01f431287050e0645947e590050c12401c6158e7d1aca38bc6978ff11c7e3a54693900b23a6319477b4c6da00a0b2c80387b5069637947a24c61a00e1ed46308c6d22421ec43128c7105960fc46ba830b0e0609ac8918ed12501448616583f104da0d2c1855281a00a18243a292812242361a803c6f70f65409e58f9027200d3f163d6819907ee3f1273fc329064a39fa965d2cb2009363e3168d8f20094d6e80284cd0d3248a2991c107022a4cb27acc2bd07e21cf48704cef8f5230ac0c3926f0726377a96dd2db19dd3db65888e891ed9401680287b299ff27f466f8cff1eb14016771900503424c8a802d0050f524d6c63f8559264646f4685535b8f5a06649914c7fa1961eba802d00518fe1ebc0d093230f6531fe8028c7f03424c8c3d94c7f8f6635d463f808326b6131c3168cd31cae494c42e904b1af1494e37b935b1aea1eac6699253020e401463b821d007a020c15e8c2f185a392431687b51ae640143da83f119a631dc6ba8f3d26b61eac92982bd1c921b5c9648add15b60a54877912d05ae4862964cb911d122c7c51e8d491aea334c8028c7f18ee4d6c5638db70f56494c9648a110f5a1d146b089c5098e4b144fe862d16822c447b392bd214e39ec7fe91d51cda48946aa91ab1b6a3c649a850a797221ed46ba900518fe31dc9ad8ac7258a30bc10e80831c9227f45a08b111252) (q (ReplayFast.packedGroup 6 0x4e6c6ba9005259e1eac6d58c21260e209c9cb91bd1fa94e6e1c98f9e98431ecc37b87b49853401496787b3185230849cd86f70f6938b63d986f70f6938868c99005259e31dc6f58e211c5a35d40418f471cd20f8415e93010f563d3c95787a91f3e392410e904d1d6638943d88623241d3d3e9578c711682464c5888ac7138a40149678c77278a28444fe8deb1c4224a47a792eb219628f49128d750f5640bc9e591bf22722dfc7448b1f1ac23a5c7aa90ad257a33dc04183e1057a0b8c186831126021ecc3d489b11f3e46646bf839d1e3a0fc41f787b5171e472c67e8f7918453c768c99005259e37ac6ba87ab07c20af49808f9f26fa0e4c78e53c39bbe4f0c9cb52afa60e40142f48c71098e38847168d75252a15649688e71255d4df6802838f259d388671087b50dee1eca611ce9f184538866389193200a4b3c1ae9397034a069c8de83e11bbe442425e8e2d1aea020c15e82e3061a0c447a38e69260237ac98387ab0bd23f54710937d0f523e7c3d884e3190641341c8826d216a190481f8e609c5b401496787b307c238b480292cf104e10248c9902b034231dc69587b307c20af48de8d7501060b8c186831124261bdc7b24e2d9bbe1bdc3da4c8398ee020c1f0821d1906048480292cf0f56053c2088409075a049c7168da7252e4ccc76a5213a60e3f543d44d2ba05606848de8deb23260f8415e93011aea4c1c6959213007a3f543d452139bd6464c1f082bd260234ac8159213230e464c80292cf1bd60f8415e93011bbe34ac8de8d75260e1eac2f4933319dd461e8c983e1057a4c048c387b30f6a33f45c78adb2056068451e903b232631c463b8d7501060f8415e82e3062a401496793c514223a2458f8deb260e2c445bf8d49138a27f45a08ac70daa4b046db892924f63d9c7a78e97257e4af4736926319ee46ac8df8f79206244e49008c23a3f2418a909d02b237a464c6ba808307c20af4171830d200a4b3c3d583af0092373c9098c2304ce1b548698f210f56401496791931aea020c1f082bd05c64c046f59307081210446a685e9266643c2790cf2105d20a9c1598c4f04464a8a909d005259e40ac6e787ab034e46f48c98d7501060f8415e82e3061a0c449808deb260e484c94c906f099617a476b841122853b5e80292cf07c2377c76b87b4a1e31ea41ce8f9ea2874df499984e50f523e7c8698e029daf1bdc3d9502b8f66401496783e1057a3a641f886f70f6940ee56e87b1232631c463b8d7501060f8415e82e3062237ac980903b200a4b3c9e28a111d122c7c9838b1116fe35844e287ab13fa2d0456386cb0da61b544948f4f1d2e4bac73690cb147a4e4c91292bd236a33dc84291bf227240ac6388b41232628f480292cf18ee4f1450889fd138a1b544948e971cda2c4456e8deb1e9e4bac91291b5210a46fc89c8b7f1d122c7c6b09393257a33dc15e8d7507c21ecc10e87a9135e35fc76b91f91eb64c848a19307237a3f528a1ce9907e2450c3da502ba0564abc8de90f118e231dc80292cf0f62373c0d291bd1682464c51e93c5142227f44e28e971cda2c4456e8deb1e9e4bac91291b5210a46fc89c8b7f1d122c7c6b09393257a33dc3d583af07c20af4980903b1aea020c17193070f663ce41f882e905da0f141e387b5171e31046ac916919fa3de48dd912b1e9234d468591f91b4240c46b2920119724db2878d0f106aa0d4c49e8f491a163f5478b87a913623e7c947938323320e748dc925d1d1a48f48fc8f891eb6348c7be50f198e231dc80292cf0f62373c0d281a7237a2d048c98a3d278a28444fe89c51d2e39b45888add1bd63d3c9759225236a42148df913920760af46ba930716fe1eac3d990cd19fa43c48d3826704da484c94c90f3171e30e47a4906319463e8470e51a78f5631c480292cf0f620ebc9e28d59234e31046c88ce2a05731c45a091930daa432c51e87b1200a4b3c63b93c5142227f44e289291d2e39b45888add158e37ac7a792eb244a46d484291bf22722dfc7448b1f1ac24e4c95e8cf70f560ebc1f082bd260235d404193070f6640ac973909b1e22439c66f8d3b18ea320c63c81a721e246ac81890d1227a131c2f486b9276a4b448bf87a9240238ac8fc8fa3197d44f63d89005259e31dc8c983e11aea020c15e86d525ce31d489e909b1b9e46f469d92492056215c6f5930105c64f1498387ab098e17a475492d10f523e7c715930d209a484c7de8d05267612647024e1da3f24a3c70e52afa32631dc6ba808307c20af41718deb200a4b3c3d58e9925120ba417692aea2872e3c67e9062a1a31eac80292cf0f620ebc028835521a23b1494c4ea998e240142638ea8a197432c3d94deb857a35d46f586d72326450a6f5cd751bd61eac6389005259e30cc51e841b03423b1c8e74deb8c5a30cc51e8deb0f564014967841b03423b1c8124deb98e240143d592cf0f620ebc6198a3d0836464c1f086bf0d8235d415f8deb24e60e5c94e4c338f6630cc61790e7198230d46388c7723260f845889005259e2dfc6a48d6113fa2d048b68b1f1aea3a2415e936f061e020c64c86d7158e36dc64d87a91ffa475491290ad257a33dc8678c71232635d415e83e1200a020c64c86d72529433e3d88add219e46d449e92612626409c8189139240243c48fc9063171e40843168f929937464c6ba82bd18e2) (ReplayFast.packedGroup 5 0x43ec6e78e9905fa0be47664f578f661bec3d993070dfa37ac93d8d751eae42646948083057a345c7b1861107c2401496787ab0f66181c9608e8f1b0635a43d88fb5207e438c1d790fb05de373c74c4d179ec6464c1f086b71a2e0b8c36b8d68a09b35d480292cf209a37ac84c87ab0f661d1c7cf4f6387c23d8c15e8cfd1f963af267eccfd260e46f40d08ca299fb1ecc6389005259e464c63b83e11ec6377c3da8cfd171e35246ba8ac7138a4f1450889fd1bd63cf449e938d25d63d7c9d68e6d260e17a42638e89163e2c445bf87ab16821ea44d89029029e499490293af215a4af467b8f7924c646fc89c906323f238840d0911b27063dba710d00518e2388436b8f3d259e464c63b83e11ec6377c5bf8b411d122c7c5888d491aea2b1c4e293c5142227f46f5893d271a4bac7af93ad1cda1eac3d49029136249949d790ad257a33dc93191bf22724a5456e8b8f0f661ed467e8f7920c647e410e814f06820d0c15e8e991d7a44748c891fd071e480480792dd1c8e40c2931c9c5232640149678c77278a28444fe8deb1e7a24f49c692eb275a39b43d587a9205226c493293af240a35d47108ac70682020c1f08b1124c64f2c8ba91f726f628a484c8df9147a4ba47cf91c51c053d8e3d98b7f18e22d048c98e89163e2c444e28f3d127a4eb480292cf083628f46b08c7713fa131c6ba8e211ec64e4c95e8cf715ba4f145088e6d0f622b1c6f5938d25d648948da9085237e44e498385e92626446c3d592d1237a342c78b9383136249943d49029240a46e474f91f91eb64c846e786d7057a18b41c98f931f3e3d148668b8f22554c4e6388b4123264014967841b147a3cf42638d751c423d8c56e8c77278a28444fe89c5127a4eb47368b11158e37ac9c692eb244a46d484291bf22722dfc7448b1f1ac24e4c95e8cf7104e020c1f087ab0f664e5c3da8b8f19fa3de41c9906323f24c4c8c98c71168231dc80292cf104e4e5c5c7841b147a3cf42638d751c423d8c56e93c5142227f44e2893d275a39b45888ac71bd64e349759225236a42148df913916fe1ecc3da8cfd1d122c7c6b09393257a33dc7bc906323f24c1c2ac9127262a39c449491911fe94c4e3d489b11f3e4c4c814920924ca30ac67f8e9e9e7b1ecc80292cf07c23cf46ef86f70f694ae63d583ef25713cf66ba8f3d2326388436b83e1200a4b3c3d587b3104e30a49cd8f23062638c473492a90ea238b41f8939727463cbc0da8cd71ca23a5487a52a9a73635d48c98f2303da401496784111c4237ac61592a920d20f84718834106860af43d587a9029e06247018ed51e52396c654539ba00a4b3c6ba87ab1bd6))) (q (ReplayFast.packedGroup 4 0x40a44e289b124ca48147b19193162240145a091b91d3e496489c8f5b212238f4494923c993b426464e505986aa41627acd0051eb24b3a8dac7a91aea401496787ab1bd630ac7cf91b518e231dc6ba8e49200a4b3c3d887ab029e020c2638e57072a3a0482c51b596fe31c45a091931a9231dc4fe8d611ffa475484c92911eba4ddc56e8ac7236a2c4496292611eda33dc3d887a9200a4b3c9698a111aea37ac3d58c2b1f3e40a44d88f6307c2271449e9265193a4814818920124b244e49be9343228228f48dc90191c7a3d647adc7b316fe3d6c99087b5171e44aa84ccf631bd64c1c8c99005259e1eac84c8cdf209a35d49919199209a3d5c88487b4a3331ea47cf814f2332087401e839d27063b6c98390051bd6337c7b18d752646020c69b8f191b6a1ecc9bc86231df21b5c8204edb8f620ebc76d930f258e10448f85109a00a4b3c1ae930722124e5c8de8fd49eaf3d8c8028f571a62133435090fb232635d40418deb260e49ec7b187b3258242cc8d650fb8f621eac6f58cdf0092401496783af057a3d8c1f090fb0f5637ac66f8049200a4b3c1d79193057a1ecc983927b0e4a3d8c308878d1aea020c5138a2903de37e41f08c55056e0acc1578d831e261ac480a90e3068641a47ee90a125464ae47628e991ad64a6489f8e36a1f7) (q (ReplayFast.packedGroup 3 0x4c1c80284c70bd2128471f8c71200a131c63b80831ec61b846f583e1259e473478082bd21d24dc47d892889a9335246388c7713fa35847fe91d521324a447ae9377200a4b3c3d587a91ec637ac983919307c22c445bf8b41158e35d4041821d236a3d643da878d193a37ac63b83e10332384264eca11193a4f2c7b68cf71cca4014967937d072631c48028f63260e0f8496784c70bd24ab4780934326a63ae48de8ebc9ccb3994807932d200a4b3c6f587ab1f3e1ea463b8e490f62053c8b38dcb23ea0a2482c532d927a4cb426385e90dc612848069029147a4d3c898937123864cfc78a502998e231dc4fe87ab0f52) (ReplayFast.packedGroup 2 0x3d991771aea3d8c6389005259e271463b89fd278a28447368e97212224a26bac7b30dee1ed46ba9307200a17a4967835d07c24f0a6bacd75200a4b3c6f587ab1a923e7c1f083931bbe1bdc3d94ddf9bbe1ed26a4c7a91a9235d410e8c2b1ec6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008080800200000004000800000000000001000a010000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008080800200000004000800000000000001000a010000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008080800200000004000800000000000001000a010000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 76, 85, 87, 100, 159, 174, 205, 219, 227, 235, 250] 0x40008080800200000004000800000000000001000a010000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
