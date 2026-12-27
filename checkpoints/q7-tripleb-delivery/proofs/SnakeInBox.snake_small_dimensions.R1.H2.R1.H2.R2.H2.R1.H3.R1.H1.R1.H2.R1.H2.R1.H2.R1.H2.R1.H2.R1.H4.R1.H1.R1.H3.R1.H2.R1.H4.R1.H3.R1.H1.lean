import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1422644a889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc31833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc838e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xced96242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1422741081d)) (.fork (leaf 0x19224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x103e00260)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5702e)) (.fork (leaf 0xee1cc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1de1bc35867) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdcdb224a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x20238440861)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134838)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469893)) (.fork (leaf 0xd219422825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb6d66234)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1cc2a835) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d638c6586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4346)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x109e0c416)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc758723e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3d83f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xfedf625e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c428831) (leaf 0x1458da))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be35c4f897)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x114621440)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xca18c22825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd259d338)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x620bc1682b)) (.fork (leaf 0x19626c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106e06262)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2102202402803004)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdfdb824c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11161b434)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbbd702de)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc39867) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12c8a8)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd9dac248)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbe16c2784b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12266)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcad8e240)) (leaf 0x16a29451825))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda1341680d)) (.fork (leaf 0x12622c41803) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1308b0)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1288a0)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11762726c)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0xda19431845) (leaf 0x138840))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb0d5a2b2)) (leaf 0x3605c0a01322584a018))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1941a825)) (.fork (leaf 0x11e23445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x105603262)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c63857)) (.fork (leaf 0xd219c23827) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12689c)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee1cc33863)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619430)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 2 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xda19422825) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb8d6a236)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0xfa1d42a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf15db256)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd7da8248)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xde19c27847)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ae0e41a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x120810)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xffdf825e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61d439863) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x17e2dc578a7)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x115623444)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233464851)) (.fork (leaf 0xda1a432845) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb4d62234)) (leaf 0x3343684f09c1362484501a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfa1d439835) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeddd4254)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1b435865) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd45a1246)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x108e0a264)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3585b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021c437869) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba24c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be33c4f88f)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128649276))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbdd742e6)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x85)) (.fork (leaf 0xfe1dc39857) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf55e3258)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x11018f) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14266)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x121892)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x18624c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x102dfe260)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe6dc6250)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x118e2a26c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0xe61ac31843) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3ac728e3)) (leaf 0x1722844c889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1298a2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d6394718a3)) (.fork (leaf 0xde1ac2582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122814)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda19416825)) (.fork (leaf 0x19226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x131832)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c63857)) (.fork (leaf 0xde1a433847) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc0d7a2f2)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0xee19c2b837) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b324a)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1cc32863)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10fe18268)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1a432825) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb7d68236)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf21d42a835) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf05d9256)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21b43282d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x124818)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xea1942a845)) (.fork (leaf 0x11518d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10a60d418)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc7d8830e)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3783f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xff5f725e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61dc3a873) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2ec4e89b)) (leaf 0x114195)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 9 1 3 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234467851)) (.fork (leaf 0x1ca19431825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11a804)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf21d439835) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xecdd2254)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x123816)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1622bc1882f)) (.fork (leaf 0x19a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10760740c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de3ac678af)) (.fork (leaf 0x108a0f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe05b924c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da3345688d)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x111e1c436)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b846))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f478881)) (.fork (leaf 0xf21dc33857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf45e1258)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12589a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1a233c2884f)) (.fork (leaf 0x19e27c4780f) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613266)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61b435863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcbd9031e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0d40e815)) (.fork (leaf 0x18622c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61dc39833) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5250)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe619431843) (leaf 0x117e2826c)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xea19431825) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb1d5c2b6)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd1d9c244)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde19c17827)) (.fork (leaf 0x13623c45883) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x105e04406)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1bc33847) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x1021e434839) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23bc758af)) (.fork (leaf 0xde19c2782f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (leaf 0x13625449883)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110e1a432)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xea19422825) (leaf 0x125643484))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb9d6c236)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea1d432855) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf25dd256)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xda1942682d) (leaf 0x142854))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd8daa248)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xa213c2684b)) (.fork (leaf 0x19e27c4788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1338b6)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21a432829) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc9d8c240)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7a0b40e80d)) (.fork (leaf 0x20220438841) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61d439833) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe45c124e)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1368bc)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb5d64234)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xea1cc32835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d53a8)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd55a3246)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722d41c835)) (.fork (leaf 0x19a2744888d) (leaf 0x185703604))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x10960b414)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc658523e)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12f8ae)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x114a27)) (.fork (leaf 0x1021c437831) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12781e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ba3544e895)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x113e2043e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3646b857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11d88a)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x87)) (.fork (leaf 0xee1cc33837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdc5b124a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf61cc2d853)) (.fork (leaf 0x14224447889) (leaf 0x2bf))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615266)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcdd94242)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba16c0e81b)) (.fork (leaf 0x13224444809) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1035ff260)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61ec39833) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe75c738c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac678cb)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1378be)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1c61cc33863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b22644a889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61cc29833) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x129822)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcf597242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x15226444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x103e003fe)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xee1bc34867) (leaf 0x13c848))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5b036)) (.fork (leaf 0xfe1dc2b837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdcdb2362)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd219c32863)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1348b8)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11b806)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf21d432835) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd65a5348)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xda19426845)) (.fork (leaf 0x11318d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x10a60d264)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a899)) (.fork (leaf 0xd219c32849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc758730c)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3785f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe24e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee35c5b897)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0x10218428821) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1ca19431845) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb355f2bc)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d439865) (leaf 0x149862))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd2d9e33a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1622b41882d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3344e88d)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x111e1c268)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbc5712e0)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc60881)) (.fork (leaf 0xf21dc39857) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf3de0258)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc35867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12581a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15e27c4780f) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10ce12422)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcb58f240)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde13c1780f)) (.fork (leaf 0x14622c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x101dfc260)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61dc39853) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe5dc4250)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11762744c)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0xea19431845) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb155b2b4)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61ac3182b) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd159b244)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0dc17827)) (.fork (leaf 0x13623445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x105e04262)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1bc33863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdedb624c)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x110e1a268)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ba35469855)) (.fork (leaf 0x1ca1b432845) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb956b236)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0xea1942a835) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf1ddc256)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xee19c2b847)) (.fork (leaf 0x15e27c4788b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x133836)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a433829) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120890)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x2022043f841) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xffdf83ee)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13683c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233448851)) (.fork (leaf 0xea1a432845) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb5563234)) (leaf 0x10f19b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc32855) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee5d5254)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd4da2246)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10960b264)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc3585b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12f82e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021c437851) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe0dba372)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de33c5788f)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x113e2026a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3646b857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11d80a)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7)) (.fork (leaf 0xee1cc33857) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf5de4258)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1bc35867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdbdb035e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x12223c46889) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10de14426)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61b43584b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcd593242)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x18628c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x102dfe3fa)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec39853) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac668cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13783e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0xe61ac31823) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728e3)) (leaf 0x1b22844c889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe95cb252)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d639471863)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15a29416825)) (.fork (leaf 0x1922a444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1318b2)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1a433827) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6604c)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da394668ad)) (.fork (leaf 0xde1ac2782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdd5b3364)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac33863)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x110619268)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 12 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8569236)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0xfa1d432835) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf0dda256)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124898)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xbe15c27847)) (.fork (leaf 0x15e27c4888f) (leaf 0x15787e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc8589310)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc2f83f) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xff5f73ec)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf24e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17e2ec4f89b)) (leaf 0x115195)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11562326a)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c48851)) (.fork (leaf 0xea1b434865) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb4561234)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d439865) (leaf 0x159eac292))) (.fork (.fork (leaf 0xae15429813) (leaf 0xed5d3254)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x123896)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x15a2744688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1328b4)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xfcdf225c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021c43786d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe05b9370)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x17e2bc4f88f)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13583a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x1be27c4d897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf4de2258)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21bc3382f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdb5af24a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10d613424)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121812)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x14624c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e634c59873)) (.fork (leaf 0xf61cc31833) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe65c5388)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c678c7)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11862926c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb255d2b8)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd1d9c336)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xee19c1b827)) (.fork (leaf 0x19623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x106605262)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde19c23827) (leaf 0x12de54278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1021e42c839) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1de1bc3384f) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdf5b736c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11161b268)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca1d432845) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba56d236)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea1d432835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12c828)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1da1b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd95ab248)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xba16c2684b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10c611266)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x20220430841) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x130830)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc39833) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128820)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2ec5b8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x116e2626c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d434865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb6565234)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeedd63aa)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2b44888d) (leaf 0x15687c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x109e0c264)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21a433865) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10c145) (leaf 0xc6d8623e)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xfe5f525e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c434851) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12789e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x17e2dc4f897)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11462126a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x4f01e)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdc5b1360)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c2c857)) (.fork (leaf 0x16224447889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10e615428)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x116a2b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xce595242)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15224444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1035ff3fc)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61cc31853) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235c6a8d3)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11a62d26e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d446104f979ea2307a7cacf5118393e4e7a88c1a9e873d0c59d4f919e862ce27c7cf43166d3e367a18b349f173d0c5994f339e662cb27c4cf3316553e1e7998b289f0b3ccc5934f839e662c9279bcf37161d3e0679b8b0c9eff3cdc5854f7d9e6e2c227bdcf37160d3de67a78afe9eef3ce45574f759e722ab27b9cf3915553dc679c8aa89edf3d145464f3f9e7e29f27b6cf3f14f53d067a08a6e9e6b3d045364f4b94be3d2c79a8a509ed73d2c5264f69927a19f27b3c9390bc53d9649e85b69ec724e42d04f619276043a7afc93b01193d7649d804c9eb70efc4a64f5992821aa44ed86a69eaf0ca47834f55929212f47a9c27305b13d4660b8f1518313cc60b289409e5722344478f089e5b251c15a8def05793cee2fb808b12853cde5818f1316093cce5908b231e5f3cbc33d810d12853cbe08589409e7b2c444c38b129e872cbc78d8b309e932bc4577898115913d3e7a78add15d93d3e7a78f491e722ac47a38aa31e862a4c79f8a831e7a3cbc7998f371e763cb47958dbd1b76284a795cf2b14413cb67968a2e9e773cec51c4f379e6e291a799cf3314ad3cbe7978a669e7b3cf453a4f499e723d1c7a28f3f1e822b145638ab5155e2a7c5508a97151e29f45378f491e6a3cc45278a51149628fc7508a3c9e93297c7a48a5a9e9f3ce47a38f4515b22b6c5648f4d15822abc5508a8d150a25e45434f4d95922acc4bf8ab49e973d2c51d8f0f14793d2e7988a3e9e9318d449f4f39954a3c645534f479e8a3d0c5484f459e8a3d1c79c8f351e6229845318a5b149e29445258a3f1d3e28f27a3cf4114e13d1679f8a7e9e873d0c7a08f3d14e53d0e79f8a809e8329a478b8a6a9e7f29dc7888a789e7b3cbc79c8a649e5f3ccc7978a549e673cdc7998a449e6f3cec79b8a369e773cec79e8dbb1b72284279ecf2b143d3cee7968a2c9e733cbc79a8a529e5f3ccc7978a429e673cdc7998a349e6f3cdc79c8db91b6e283a79ccf2b14393cde7968a2a9e6b3cbc7988a409e5f3ccc7978a329e673ccc79a8db71b6a283279acf2b14353cce7968a289e633cbc5188f311e6636cc6d88a089e673cac50b4f319e5a2892797cf2f1e6236d46d98a0a9e633cac50c4f2f944e3cb649d8a229e5724dc50a4f29801227440054f278012273c0054f25801227340054f238012272c0054f21801227040054f1f801226840054f1d800a25ac0034f1b800a25a40034f19800a259c0034f17800a25940034f158002258c0014f13800225840014f118002257c0014f0f800225740014f0d927a24e44ab4f0b927624dc4aa4f09927224f44a94f07926e24ec4a84f05801624d40044f03801624cc0044f01925a002a77fc92700153bf646f800a9df71e9c0034ef98f4a001a77bc7a3000d3bd63d080069de71e7c0034ef18f0e000a777c78500053bb63c180029dd71e040014ee98efe000a773c77d00153b963bd800a9dc71de40054ee18d12001a76fc687000d3b7634280069db71a0c0034ed98d02001a76bc66500053b5633180029da719840014ed18c0e001a767c605000d3b3630180069d9718040034ec98bfe001a763c5fd000d3b162fd80069d8717e40034ec18ba6000a75fc5d100053af62e780029d7717340014eb98b96001a75bc5c9000d3ad62e380069d6717140034eb18b86001a757c5c1000d3ab62df80069d5716f40034ea98b76001a753c59100053a962c780029d4716340014ea18b16000a74fc58900053a76003858700093a6e003858500093a66003858300093a5e003858100093a56003857f00093a4e003857d00093a46001857b00013a3e001857900013a36001857700013a2e001857500013a26001857300013a1e001857100013a16004856f00153a0e004856d00153a06004856b001539fe2b380089cfb15940044e7b8ac6002273cc561001139de2af80089ceb153c0044e738a9a0022738c4e1001139be26f80089cdb13740044e6b89b60022734c4d90011399e26b80089ccb0f8c0044e6387c20022730c3df0011397e1ee80089cbb0f6c0044e5b8512001272cc2870009395e14280049cab0a0c0024e5385020012728c27f0009393e13e80049c9b09ec0024e4b84f20012724c2770009391e12080009c8b08fc0004e43847a0002720c23b000138fe11c80009c7b08dc0004e3b8466002271cc231001138de11780089c6b049c0024e33824a0012718c123000938be09080049c5b047c0024e2b823a0012714c11b0009389e08c80049c4b045c0024e23822a0012710c0e50001387e07180009c3b03840004e1b81be000270cc0dd0001385e06d80009c2b03640004e1381ae0002708c0a30009383e05080049c1b027c0024e0b813a0012704c09b0009381e04c80049c0b025c0024e03812a0012700c093000937fe04880049bfb01b40004dfb80d600026fcc069000137de03380009beb018c0024df380c200126f8c05f000937be02e80049bdb016c0024deb80b200126f4c0570009379e02a80049bcb014c0024de380a200126f0c02d0001377e01580009bbb00a40004ddb804e00026ecc0250001375e0028023000d37560028021000d374e002801f000d3746002801d000d373e002801b000d37360028019000d372e00080170005372600080150005371e00080130005371600080110005370e000800f00053706000800d0005) (ReplayFast.packedGroup 6 0x25bc05f510d8a8a43d27a5c8fd103e252a7bcc94303f207ca7e7c9430bea3f3a7a6c4c7025e125a79cc9450ee624fa7a3c3d5127e3d162fa863aa05340a44a74f4f85be25227bac4cd216d3dde78785929e6f251c3d688b90fc53cce45c888711493d0e1be837912b13cf664582ff191944268848f3d1e863ccc7c08b1f1e6e3ddc7ba8f4f1e8a3d1c79c8aff16023d347bc8ab315de02b45424f79951a2a847bc8ab515e22a5c316893e9ef32abc54e8aad15862b5456e8ae89eeb3dd455e8f791e922b427bbcf791e923ddc56a8aeb1e9e2c0279ecb3d168d44265ac8b5722123cf45a451099f022c6c7c48f911e832cf45a24f819f023d0479f8aeb22123ddc56b4f4195fa3cfc56e8ae69e7f44245698ad11e9a442e7b98ab8a2133dcc7ba8abe9ee73dcc884910b1e7e3d048838f4aa21743e45455109a1e22a6a883d107127e29642da8a5aa20f2524883893f14b616cc52c51079282296c0258a58a20b302478f8c0aa207310c78e8c44a20331448808c5118a60a644a65101928e4404628894d054a314a880c9490f62314a87fc93f19f640b467e50fd9aa642046aa5011a02235fc28f8d7ca02340444a74f6f9b3e3c9c6d050fb9b4e3ca46d44f779eea2b0c7bb90f11e8e2a7a7bacf7521f643e47b750fba1e22a7287cca8501022a1a87bcc3704ea30d287ac1eb128543ce5e08215178543c654a8f3b152d43be6428c971932322c6468c7f136a31d2876cf0d1e323c2a875c94f121a1b4447f50e9818e3c2a873c78f0fc54396435886912b5438e28f88e50a1d438638c87171f85437e78a829121bb092c12150db915627f445250d1a166434286cc60d0b2e164a86bc8250bb2175286ac7ad117222a2869c30d101a251a868c7bb203d3ae64a086a31db63ae47864ed19296433450088369d9324fc7648ed10c79433e865872d1fe94336417894a9db7250483e8edb0d45432e39787331f85432618783051e15431e4a087750cf241f2862c9430a8a4314846c943211a021c78550c59286040484750c3999e3344823886512953da64a0907d0d463cbc76d8f68a183063c0a150bf929e23e450088fe9eaf0c947ab50bd83ea250a85dc50b129d42e61b58e4d06e142de1398450a16b220c4428f08a1671eb44a683bd128d42c619a894c9db3250476c8edf0d4142be3258f0ca15b064c0ca8f069e5b251c15e8f2d087e10dc72c8e2f1e1542ae3a88755007e02f2854c12f214f03c40b8814aa14b07ec07881d0a14714940ff81cca1430654037509f8f6e1ee4784509d893a0fc421b509b88c611947855099880e101478350979032206c7865095929620d44fa88369d8b24fc31f8ec50c75424e7138e3508ad4246418894aa11f07ec0f9508d83d607c4713908b83fa3c2a844c07f0175421e43088671e19421645c87b31149420e0e58975039d420625788c1128d41fe0798feea0fb1a7c4a0507b88ca03cc21d507988ca03cc21e507784e6252283ac26b08c641ce22d898d08a941c678d846501e6061c0945021862a4082833c9450eae419a808cd7d1afe4044488894aa0b712f482d506f8d4e275c352506d928a1da436f8740a0d71d5c39e50698f6622344525067928a183c3b6873ea0cb262c0b550638e4e256a830c2dd1291417e5ba8b8aa0bb2f041008bc2a0b709cc17250598bd61c3a82bc9d90c8941563a28944a0a720e44a5502b87d240aa802c9192009414629181cea09f25047fd898d1f8d41367fa87dca09719b433350499ace3c8c6b45047999e0e0466850458f1e20e2821c3150a11410648c891d1fe93cee79d893ea07f32a465d503d91aa1eb4453503b9a0e3c84684503991aa22ba817cd89205d409e8138946a06f253419383a4a06b0fe4282503393721432818c71312853c967928d92a05f3c946c85019a032252a816c87d07ae2522815c51b0a1d40a628789990a09409e3f887eb0fb940961e78948a047182c2ea50218a36142280fc3a712994076290850aa03713540885019869a26941a7501791aa229a80ac6af0d66256a809cd3908ce34ea808cd7d0a5a35fa807c9470fb627e43ec4f259b1a3c946c7500d917e1eb44535007927e16c4803500b8f7e1f1c3fd50098dd21b9c7844ffd90523ff2803c93f0eda183c31d5005923a256a801c6e50dc63c22800c9bb074d3ffe7608f089ffb209c7844ffb82de25027fcc9430e2627c43854ff7874a25327fac8071012256a7f9c3a912993fc648b891b12b53fbe21d89a508793fb64a487f913f21fda7f5c31107593fa63a189449fcf115c4d584589fcb22fc7f1c8d51fc31eb44534fdf92923f744d482dc9fbb0b844a44fdb8dbe253a7eccf250aa13f5e284894e9fab25247868fc30f321ffa7e9c437087e38bc2318f0a9fa3250408484bf1e613ed614d8fb49f9f250c48f87089f9b04242284fcb929e1b6448788fa9f930dfc1bd8f0a9f8f05a44a04fc58e563f0e40588051e193f061f485109f7f0fe47dec53d0a093ede4288fb69f7725341de83a71f730cc41998f069f6f21547864fb585263c1a7d9c53d0a7e1c3a7d8c9430a8202240f54faf933a1bfa7d6c5410a093eae40e88211e113ea6197832d1e0d3e9e3fe89489df3252c4188ef910693e9618e83191e0d3e8e1e28fa180ea02ea7cfc32306423c1a7cec2e705da3c2a7cdcdaf1b7d3d467a88c229f33)) (q (ReplayFast.packedGroup 6 0x2ea2884d1091705495e8848b809ee72b8c7c54f819f023dcc55d4f81956e2b3a7cdcd971f353dfe6ca8f9a9f13365c6cd4f919b2a366a92ad25516d53d0692a8b68a21349548848b6c9f1b3e345a85255a4aa3d047c88f891efe3e0458e52559f1a2d52929cf8d16a53e6e6cc8f9a9e4b362c79250119af64042928cd792021455e6bb9156a49f35d48ab50499aa24122926cd4f2091441e6a69106a1ff352c8834f6b9a923daa79accf91e693db667b8f6ca07733d481d90ff1a0140ee81d8d0ca27731e487bd10118c53df66198f7c9f0b30c47c24f87985e3e1a881cc2b1f1d44067c99101220630a487b8c38a207440c6235101a20231527a8cbf91ea13e665fb8f989f2f2fd47cb510597e23e527c9d24b1f2644145f7913b17fd44168828c0ca4972f64924cbc5248f2ebc922cb9924872e24920cb731ef72d7c7c1d23f16953e2e57a90f0a47f43f491f8f8b1f062c545798f7aa47f2cf459f50fd95c23dbe55b8aca9ee3292c7b850fb94923dc27cdcf9b21f63dbc6d250fba1f636b27cdcf9b21fa3dbc6d150fda1f636aa824d0491aca43f46ad5049a09235ba883d1071ac643f46ac5107a09235b27b5cf6b1ac243f46ab4f6ba09235aa79acf3521fe341279ad03b1a213db67b690ff1a053db681d8d0ea1f343e487f8cfea1f340ec6854f7d9efa43e487b8c40a1f3440c6274f7da20231727c2cf851efa43dc61f4f7da20631327c2d10118b53e1e7c38f8521ee30f27c2d10318953e1e8808c589f1f3e3c7c390f718753e1e8818c489f1f440462b4f519ea23e3c89d8c069f1f441460a4f999f323e3c89d8c049f1f44146094f979f2e3e3c89d8c029f1f44146084f959f2a3e3c89d8c009f1f44146074f8d9f1a3e3c7bf8b191f0d3e3659e8b42a1e343c47c68f851efa2c5a878cb3d16813dc67b890f121f23db479a8f6b220d48f6445866f0db246aa723ccf11eb633ba816d02d127d39167228f131c7e391c21b84510ce23cbc33350d9a13e3c242d690d89e971474297852b1e95437678a87ad0f7643744a3523b9e2604d408180e6a26b333c66890c3226948e678885d70ba948de788807300dd48d645f8fe0a46714ec8965231a1b622ac2678948a45f3c4c1f680ed01cd435e78890d6a04340844a7522d807a430283bc8d711aa41dc22d504b9e26412a915cf11011201ba850cf11214141fe232907ea11f250c07e908ea4533c5412583eb04853ca67948930a44f40b481b50239e22408a805d00b1291489648f89211f9a250a911c55b114d3efe7df894ea4431aec0c38af115de195c065913ca43f0dc44d58372a43b130c79483d30ab215a290dce0b1bfe0dba90cce011c1e0dba90bce511cb210ea90acf1b08ca03fc0b880f30251484e0a38983029148462ef8f190e66218c304520f929e14344de8508a41b1cfc4a2520b9e320292904c6a31281481e3548940a40b14144a752038a1e253a900c711128547fe3868942a3fb1c3c4a151fb8e16250a8fcc6a5128147de3538940a3eb0d244a551f39e2a1e22791cf2311c147c678e87a8a3df1fdc4a451ed9e4e15728f5c3af129947a61d6894ca3cf0eac4a651e58e8225128f1c73d1289478678c8608a3bf20dc4a551dd9066252a7b0cf2f1ec13d7e79d8f5ea3b73c5412151d9906a252a8ebc7e3128d47563f08946a3a720044a451d18ffe25228e7c7f9129147363fd8948a3973c4c07351c9868e252a8e3c34b129547161a6894aa3870d444a551c19e420f928dfcf1100dd46f615a8946a3773c3c01751b982d625028dbc2b3128d46d678e828aa3673c6c09451b19e46138a8d7c167128146b678b8064a3573c4c33351a983de250a8d3c1f1128546960f68942a3473c7c11a51a183e6250a8cfc2db1291467615e8946a3370aec4a35199856e251a8cbc7d9128d46563ed8946a3273c9c49751918fbe251a8c7c2e31291463616c8948a31723fc4a7518991f2253a8c3c74312894616480894ea30723f44a7518191f6253a8bfc507129d45f6320893ea2f73c442ea51798c8a24fa8bbc63b127d45d6321893ea2e718f449f51718e8a25128b7c63f127d45b639f8944a2d71cec4a2510b9e5215a279fc9430e2e3fe27bfcf7f1e7e2be457d8f4915ba2b8c566910b22d32acc55a91678156253279fcadd1e7d459639e8944a2c715140848f74a2c32dbc35a8b70a2bf0c447e48352a2bb0fcc783515b9be63c2a8acc8ab13f6228a883d10714b93cfe79f8ae6a02340446c15157a022360287cd0f9151143c68788a98a2ab04c40998f56a2a7251c01e8df5056d445e14a8299051e445c451515192961e4c4378830a29f1f744a34efd9292232c4568efd1f4d45366ae84cf1abd452e0e6898903a1452626484b512b1451e07a8e35039d451664582ef1919450e5e0871d17854506667885719a144fe4a382b51ca20ada89ec6c3031e3c3478e8f0aa2772ff479c8bfaa2732f3c5e88bc117862ed44cf8baca26f322c4068c8ca26b21744ad51338e12250a898c94d074a25f41d7512f8eda1cea896c27308b544ae0848458a253251c15e896f0571449e7dc8510a24b16d449f51239176436a873cfc321ce3c32890c16d1281447e18883aaa23b0eac4d783a4a237235488cd09f1145445e46a8948a22b09542958436a227214c427895a9f7b3ef44a7511184a2118c21d510f8186) (q (ReplayFast.packedGroup 6 0x4dda763cec71d9e45ca9f0c91b27494f7e3568f0ca7bb3cec87a53db86b60d648394ec380fe4eba765cecb1d8645ca9eccd2f1a794f5e07f84651fcd43c65e0872517853d266598cc319a941664a18fc321c241627c0cf811e9243c27b8c42508b143ee87d80411ee14f5664993d398d231fa6f5c0bf017648646f58f0aa7a302fc6f580baa79f252c03d837f20314f365b7817916e14f2e667838d19a14f2678592cf278f00e499353c58a8a09cc1b589bf06ed4f0e22a89a908b138fe7838e3f086d4f066908d2ea77f1ca478653bd80f2426a9ddc94b256224dc12e53b991d222929dbd081274d4ed62a3853b23054ece5cb8b9e9dc325044a1867723ee3b8481853b180664c9a9d7c0f703914eb628e8510a6c3202c9b0539f911a4e7a9d5cbc10e522f0a843cccf210e33429d4c0cd1e154e9e07b843ca74b234479453a3917e2292766d0531d9a42429d0c27108a14e7e3c591f2a73b13444a0539b8a6a118422a539985460a747835397929247344fb8fa6a07b22fc81e539596de1aec5b85393984a096c613539199de4af4678538f984a4ac4613536b88c24daa9c6c04101793b7648f85f51f9e3b748fe538b9e760daa9c4c9d523a94e1e4a4902d239a16c449f504590c241129c2c9470f263cda9c1caf115de4e0606580d11e154dfe8d58f08a6fb09c483951b1830246c29bdccb726f3331c66c537780e246fa9baccd919cd3abe74b8e931d5e3ae2754c04925d53ac67588ea922e54dce4a48fc31e1a1e648e953718772407a9b7cd251a6234fa9b6cd5d09a2357a9b5c45f12b14da638c8f0ca6cf3fd48c85365929a479c4d8901ea6c72e7c5da5361928e167c45f935fa29e27cc8c8535d8e3247f29adc59b1e114d6622f84b708b14d5e38c85ed23f94d5649f8877127e17d42d89176a6a716547bb5351928619dc38b9200a69f45e44f0916e9d67465475991d6a69b14848bf534b893a3d329a4c94b0f26245484853478be245ea9a2c7570e8d4d0e78b818f0d8d4d0640a881312b541563a79054a67f029c0548f06a67b4ac412b894aa677251c250803f23794ce68d4898b234d4cde05380a925a94cd67bb8f08a66706840cf92baa6634bc4890532f8a76151c8c4532d88a20dac7978f3b1ff14cae46588b311594ca601c80d101794bce28d92f2a64f051c4c2814ca64b252c129837b23854c8e89f92cf028d4c869899008a56f3f0c39192b6a63f06740cd92baa63b128407b931d0266051298ec4a101ee092c98b8144a63716647bb5319928607ec07e8fc6a62f04c47834ef3a3de47347798eb8a62b252c29580f723ea072412690aca627166c7bb531187da0fac783530f80664222986cf07215a4c12985c8910806253a984c8810a7640a2983c0eb020a472a970c0a725c1428619480a721414c16075812b23954c0e46a88a2a60304242a2916323a2473413a84d108a14bfe8cc89a323354bf64a181fd25f7021c8d450e7a1ce251a91cc5e924714be64a092f11fa14bde0ba803d24253f1e4a191a112f642f2832c94120ca3f1a97ac52125e714b48c052c1852a02a4960515d87e24572844c21d21114bc6114822b12b14bbe01c909aa22b03dc2568255222a270c21a52ed8492476a975c033015204b48dd52e984e2476a815d02b129d4b9e079814aa5b3406496c814a9c2f385c70a9204a5cb1da44a152e38342067c78352e1843a01cc05d52df849a476a96ecf3922d54b6e3b2874923c94b660b881751f914b5e08191caa5ab10041ff8f06a5a712b407b92d1828626440a252cf82e205d478552cd80fe47d2965c94704aa12b48de52c9917e436a963c51b0a214286044807321414b1610e80eb02894b0e4a7890b11024602960c035026e46ea95fc61522f54af61e3886f12954aee15382a91e0d4ae6444888b1e114ade7fa871f1f854ad644492b38f3647ca958c2590f2a251a957ccd919b6411c6618cad19654ab64a2874f230d4aae34b9186a553084c0e352a788c214d422d52a5818625dc05e52a38a8a041c22852a181964a7e03d80bea1f3345c67990f8a53b334c671529b9962331294cccb119814a5e6478ca2a52b440463d529398ca31ea881cc65190144168829102a5232f1c5ed523f978e2f82921d2411761492e5cd8bb09f2b2e6c5db4f7b9ef62e2a7c5cf8b16cd3e4e5a68b669f1f3e2c5b05249969a2d8289dd0f72276324287bd10121ee31f2880d10124923e3c7c98c2ca20344046335249a4923e549258bf2a493491c9248bdca48f49149238bc8a48b49049228bb2a48349049218b9ca4833dec9208b8c9ef73e0c7bd8b769f073e2c7c18b629f173e2c91f8b4ea1db0c3c4088817060a43b289ec6bb030e44f2947c9450eda185c39d528d90fe1692945c87f0bcd4a2646e85a2a02324ac2dc4f6f92521b2287ec22d03493dce1ec804e9f033e047b950f19f022b8c87890fd15ed3e2e7c08f8b1ede2b92824d049202149369269010a4a341249285287a49a4942942cd371a894a0e69a8d44a50334dc6a1527f9a6a350a93ecd1d1a5549ee68e8d28a4f333ac79a5277999a337a93acccb19bd49ce6668cdca4e3332c66e526f995232f2936ccab197549ae6438c9aa4d3322464d526799123272932cf7d18e13d465f38f50a4c72fa47a85261977e2f4a92fcbbd17a549765df8bd4a4b72e4c5d35259972a) (ReplayFast.packedGroup 6 0x3db487f94af26dd54ce877944eaa6300e4a97c175029d3ca63bb8f28a11707ec845552d807e087405c552b863654a62908510aa4f11447278458aa4b0ee4054930eaa472504356867723ed548646688d32225547e4a7853d032e483a89ccbd122722eac5da551d92923d3c4d39060aa370fec97455198b2e3ddaa8bd0f127563c32a46cbc1291a2f0aa8ac189031a25628a9d13f22a63c2aa89d4af1a4954460989500aa1f12fc228550d897e11628e3c94b04a6471aa85c6df2a13247c48151c79296470c4bb91c6a9f31b5c36f94f8aa0f394417b8f0aaa0b094c78555038ed244caa7cd4f91285540625094faa9ff1b5c4878902a9fb3c5c1c38f0aa9f700fc0a254f981d207ec84154f7820a1142a7ace2f08a953ce07594f1843a0722a77c79d08a153b645f88aea9d708940e454e9878a47d2a73cded1bc646e2a72c03b1e15538ea7189449c6f38dc7a154df8442537aa71c767255953863aa80390179537e075949aa9bb1d3c3aa81469fff3a9c7768ffea9b731d44a48c93192a44dc6309292a9b314f42a5918aa9af251c01f84a7237953564a683b9063e4d92759d1d71d663bec78654d38176381c05e54d196de2dc40c394cf831e3c2a857c649215d38ae0a28e2b028d533649f916f13be45d2a65c1c91c5a0732a64c5b122dd4bb6189827125d9396e72d8f0aa24b012c8928948a98f34b493f92871e4a34c469f90ff249e40bca1e54c588c6094421a54c39c1a381c0e354c187722532a5fc1b9036e10daa5ecadd1f0152ee28e93e29f4b25347d29370a973185c2d69312a393252c03f91c90a5626dc8fa54b78a4247d2880c94101fe05c48dc50f99e363c3293cc94d1fd626cc88f533da67a251a926d2b1288e47caa07c94b281e47727c6c60f22e14db69b68b5d12822d249e68f8d16ca2de28a6d14d2499391e7239278a7274e4c72390f89ed745347b5503b9c8e40ea929d36d24a544169c79104a1f74db49c790fb220232027c3d38f1f0d491e9b690fb248e2f827c2d38f1f0949969c792649e834db47a054b5a6da3e327c5d0fb26da3e2a92ad36d24a943de9b6938f21f643da94ad0fb26da4e3c94a5243a6da43ec9215245a6da43ec922513ba1f64db49c7913b19453e3e87d936d1f1d52ce87d936d248e2f6a7bdd36d21f63dea7c1d36d21f63e0a7c0d36d21f63e02920d36d21f649045db525ba4ae496a92cd25724b14a1e8a69286a09345348245251a29a4942883d14d220d43fe8a690fea4fb4e4c93e527ba72649ea7b6ce471ed93cd67238ced1e6952c69c98d18a95f4e4c68d54ad8c22184c78454ab90e2464a958d2b104b6252aa54c6110c263caaa53c1072395529623e9081114d528e7838f57294309c41b5549f928a4a3c3b68f090c2a45aaa4ecf0b2136094c21c549b828a37b40a5512fa25e2512a4ccf0b2136094421c549788fa4204453549582124682a49c94b1e1252143c59090a92341745e7548f916222dc4ad548d8e6a1cc4786548b84e60daaa44c0c112da02faa43d1dd13e64762a42c823104a3c22a41d4732903394c785547f807e0874969547d92960c447e49018a1db322c8768c8ca8f70ef401a80baa8f3251c01a92fea8ef2f041098bc2a8eb1b7c7f4547387060e244ac547185220a5c78351c9929601fc29591c8a8df253c36f891f231151b6997854528d71b7c4a1511f929a0ee488f546992960ee480c511da23a2532a33caf10ca22bba7a4c94b195e411c7a454659286151408491a4a8c7251436f89450ed21ceaa30c9410eda481aa2fc2e905d62562a2ecf9d04d2463aa2dc07f01024242a2cc0bd12ea0302a2bc07903fa0742a29c0f728a5515601f83c521113b0e2958ec2a8a700fc256814ea8a325148b691870c2e4022a27cc771292325c64c944da28a31fc62f8c689fd725341dc8feaa897324c64a914518be4a4aa24cf25249e40bca1e51fba3f627ac89954478f561ebc7845445917e2292a21c94d23d64d9414e933ea8831eb4454543f929a0a549c8c3bd200340047f95109917222b292bd36d24ae44249e68b5aa2133d0488453939a264c2c68a536d962203e4589514da29a25246af936d28014e3e9c793931295391e7239391128d50f66ce8f9aa87738046ff80bea87345845a4543784e650d625e8450a86700cc24e943181ee0512a17c9410cee1aec8fb542d86720cdc05d542b808a00c48dd502b929e14ec815542989a212fc45352e782e24b9aa13d3cf264a3c2aa12c9491f4e3b6c7e15423a436486406154219e7617d41b7541f89a212fc4564ea19d763a84784541d84e60f3c1ba5357a6ae250aa0dc91f124a480aa0cc0332375505e7568eb522e54dc69b8894c9d3f3a8474f9176a82b253c48f9182a827247c2a38374a6bb250c2f5935ca8231934327895aa81f2774829540d9292250446a85b11de5502e49f86490bd645f2a04c031008646eaa03c4bf092d4ede45c93b6a80b17bc81153a5923a4e92a01c3cf129223549c3540191aa25028a7c9471182453a9ffc24d27f54ff64a488d50b6247ba77bd14f1dee46529fdc26f23b54fe601b91baa7ef426c7f35377810a4dda9fac6550ca6256a9f9c94d05424fc61e79130a7df114422c826b27db38cc78553eb92821ab433b8f58a7d33cbc7ac5389a712475a9f3cecb23bd4f9617a8f0aa7c714f42884ecf8106)))) (q (q (ReplayFast.packedGroup 6 0x3f4aa82d5051f9259d47855677928a1d448b25675a13646d2864cc8b21923232b39cf9717962f7a936d23f25223e5c88295ad18d649a4a99926cace30c4c783566f9c623c2ab36d4b11a4159ae1b589b706d9573e07c8144a4db329c9368cb724e2331c7238cd92b9e531ab34c0f308ca10d2b33d1f51c16470a7cbd2551f2d441692a91049f3349547cc5263a4aa498a7a8d2551ea143de92a90f6a52b495494a513ba4aa44eab32c52b01ee10d44e18436acc71514043836ea1f343e47855661a622426c7f7565f8eda4822b2ec26323b5596e46a88aeacb33894711814aacaf19cc8d58edf0d5538a613992331c521142952c039254948f633c923ca6df49545d2926117723d449d9936eacab042422e56539e5e19e4a878940aca30dd4702836aac9f14ec2a3918aaa673214a99564d928216c483e564b910a55f2b24c0f508ca10f2b23ccb3199249dc723927f250e3c94a1e902f249e43fc69f8d312a265624b22ccd9255e590e8a08cbea7672f3c89c9143276559064429122ac7f0c9c901563da796421c78b909aac7714ac0e4563988d211ac7855637a102224c9858436ac6b250c3b395651e1219e48185633928216c43b68edaac63322c40b8c8cac5f41745e55355a6aa1dd449f562d8a3247b29f2cc8b191a3cf49f2562ba40e47dc89284c1231958a63a5875912b5589e3f48eb8ac4b559cab65435a86a12f4b11ce2908b55886717843eac3f17c48bb561d9116412ab0dc1092a1d58660ff81f912b1585e9ce95dea9eb0404a7a5615897a48c2b09c7490ec6461ab08c8b3119a22bab07cd2127b1583664590971919582eb0391aaac134e7423988aaac0f3cbc33c8941099a1142b02c4cd2bbd580eade9188ac0314bc28d918aabff1e3c42c91dea4ab2fb41128beaa4fb49f492a95fd16c9495692a8b7cabfb2dbc5b88b5d132a2d6aafdcca12b7a327aafcc613263557de95c937eabeb156caf9c31b26e157c6297890b238957be4a4826706ea395c7ee55ed8cae196c78655eb8a5e139c8c555e983260ff4a5355e780fe08740e495e5932e071a6f1cde71bc60532af1c9450ece45aa7d0cf07267e3e82af0c26523b5577e29e8fccabbb185430b8f08abb705dc0b98958abb322048048902abaf17648bd556f820e1152ab4d5672ad255bc90555d59eea133413995d39386114aae8cde51be246baae7d5892a2557365a48f9316f22dec9e68b5b24913d6e7ad8946ab9703c40c3814aab931da43078746ab8f1da4ae2c60f0e8d570ea5895c199aa335c8a08cbf253156fe46a88aea24b449449f55bd86562532addc3bb12b156e669e9106ab6f2f041078bc2ab6b242cad755b38ed245aa92ec53b08063dd2930d26124ba2f045e18bb9175a267c5d555b18a5e242ca8f55af929e46044f891849efb185430b8f2a9f0f459c8f1516995ba45a47c054af8b5a4e5a6f6c43b029605146f6909a9e6b3cd4a57527b9e6a49ea7cbcf971f0d3d067a08b7ca4fb49545bf54afa95e49f29c7d4af1a4d3e167c2938f1efa31caad6cf8518dd47ce7c28c6c9edb33a47b6533da08e252c84386c10d7a44d29cec4cf1292236c9ce55839b92560aaadce8f2ab54936748888d213e493499e91f2a6134c2c98453ff853a0c649ff5509903e5422966c94b0a564b32794c8d31e5153863a894e09f1b25143b68f8cab57247c4a18549292951d6a3a8944a8a70874a2955a991aa252413984cf08a1569e4a683cf051e47a276ecedd128556961f593fea73f1ecc9cf5387879e4e1a82ad05512894b6e96d8944a56b209c95a55a38daa176c95f530782564c1a96fc3eb04e24b7a895c53d2255562e14f958aa90f521c4a553e190ea4f829afd35f128d56861f5832504e2437a725ce4b1cb2114a97fd2ff128d3d9e0408f669f27494c7c9559f86220f3c1398372ab3b0c44a0e51fba3f6250aacdc4a909462562accc90f2305565e48f9182ab2b0fec1fe8f06ab271b5c8c055918b3a475284cd09923b5563e485894eab1b1e4c4a3558b87f64feaac4cce71ed93f2e4a7888f1f95561e2d8907cab0b3cac8c45583a5aa4feaac0c94f103e243c3689414aaf3207cabc557f903e253aabec66f23555046a08916ea0471764811557b9226464aabccf2b2a13243c3689508aaef0fd41fb8f06aaeb42d44524e479c8e49eaab9d5592aba2562ab8cf831ef6417c9e68b5aa24b44942d98940aadf37fc70181ccaadb01e4887503b99aa52c6a588ce5207555aeab2916aa6734ce44a155699c1638440e655679c0e38340e653df8d624f7aab2c6dd0db63c22ab1cdd51ba64e0aab0c769127d557e8b689ef23c54dd666393751ed9557664590d31919556e85a878d23e555666468c8b05f20c24aabc949226e251aaaacc8b226e0ab44a35393991626d464650d3a1a60bf44a4529da53a4e4aaa9c9452aa31d9c8c3554f928a45b48f18f3913de469aaa6cd2f1a3e34828e6c5b12399552e4a287610e9a4792aa4c14d12e2052aaa3c94522d627948c351ffa3fa27a48ff554588ca04049e15543854a0a644a487b1128d55069b580c9019e426aa9fce571e1554f60e48e09039d54ee4a18bab228654e65da8bcaaa6f12fc22b89ab2a1954d6295807f03a54dbe9328be324d63e6481f8f8524e231b47238c8324f6325c93f8ca7250e32dc7928cc7287a33648178ce7249e) (ReplayFast.packedGroup 6 0x5c828cdd19d12e2466abbdc51d01ee12b4abb8436aef312b4b86577788de11c4785577584ea0daab9dcfc32e754fae4a0876727d54ef6a2c8039277a5222800d00112995dce243933b12995c9e10c822328e5570665a8cc32b825c9c66a50cfabba3c242d68f76a753031c9d452398c2a48e296bc19f25ad432e86590ceaee3088c1e4962caedf5b148b5576dabba4a5abb5cf092ed317c4ad152978eda44bc4f6916ca52b4a5487b92972c3f451462f5735927e25044a497350b6221dcb0f5767abba3b12bb2c3c123d95d8e9499296aec3251c1de91bcab27253c4879592ad9f2f04b678bc2aebf251436f9552aebb251436b91e2aeb724fc43b85f522f95d6698c908caeaf03bc8e5534199164d0464654ed8f5a53b2ae4c6df2b91436678790d8aeab1b8cba9c67923553eb61938facabaf1b74aeb573f96b65cfc4a053d598ee25244a38c61228a4f52ba8c6792c95575e2f995d6ae7f3e3cb9f574f8db61b7484f9565216a4ace3c692b2ab7349fca8995b8ae9b441ca2453498bc24d22ba5c86d0f264652ba4d61923415cd6b9a8948ae8f383c7855745a7963c2cba1cccf070e3342ba0c8b90f5a22bab9fd05f28725a7aa25cc77129231ac63f944aa17b07e485e55b99a62348469f8d2f2b725122a7ecccf19a24f2ca7e9086a80b1764a02540b8f2642428bcc6bb0d863c32af4c0eb2bd14ad63c692b4a30b152c29e9184a15f3a6c74c90af22f22764a05573d97825b345e14ed5928225242d8876d10ee41f47798ed5213d5cd684f97349d6b0c9c8144eab9d563ad4904534d929e0c6c9a6573ba6be16748735523a85e548c0a55739820246cab9bc0f72e455cd64a489410b6221dc762940cae674a5494b5731999e0e14668572f928216c486351d392923e9c4ec91d2ae5b16bc83e572b8b5a4c6ab94c8111e195c9e8238caca49f493c81757258a26145c4ac57238a5e242c21b50fb864e4fcaab8c22523c55a66b6a95fb2d925a62936d6d52bf6404c6a38f9524962f2c9365647adaa591a9b7d5fb2daa4dbab4fd6c92d3e55c2a63d6d5298d4a5eafd9296a4ab5b24b4f925521f5491eb4f96c9248d49beafd926ea07f57ec81f4f8bad3e3e2a94ad69f2d924a52921d69f2d92490a922d69f2d9249127c7d69f1f1d52ceb4f96c929653deeb4f96c91ef53e0eb4f8f829f035a7c7c0505fad92417a920d6c92d3e490292dd6c924b5495eb64925717262ea2792d6d51e4940beb6a902eae4357ec652571fad922e42b8ed6c9171d5c6eafd8ca6ae2f10ecb8b8decae3314bc28e9180ae2f111c97e5715842e05cc0a55039917222043d69038a69321b49a4571381ee14742205057a0ae45f27e2c94910ee16b48f750cfa19e3f147fa5711929e480c4cd917ea6d31c5c9b4570f81da472ab86c0f70a3a10da89dc87727f94cee4a383bd267543deb6495fb2d3e43dc94b96d722755126b6a925128915c2e82e8baaa5cb065c972916aae133c7c4ac5707979a2e5c92557058c524652b81c8bb114953ee45c8947210222eca7d5701921601fc4a556ff8a8a586ab7ec5b11d8a3bcab7dc20b12b15be64a085b111aa482291fd23f1f2d5bde797907cadeb250c8b18940add700fcb7556f38dce223cb0156f1808202e2b77d08111495bb64a7890d2b255bae07696e9895a0512b73c8b911022292b72d183140e580ab71c27106dd5b867ce92feadbf250c0848fc6adbb109c21591f4adb7251c25691b6adb303dcb1d546b8a761514a35894eadaf31d49c98c76adab36142a38d86a4b35b245c89258ada72eec89c50979f86425c4a484bd054209cc1e7918eada322fc45556cf8e3a08144a156cd8426083c78556cb929a550c8b38ff7079e43444a452d781da4b5ab64cb852d8a2e1aa48c943175a2ee4a4856c7929e146c18d917ead8b2514370819912855aee4a296bb22d95a1e4a7968724095b0e21f898908755abe95e8946a87b2e5c92d925324fa2e445d1926120ba2ee45e7926324ca49ac81f927117c63e648f98c83192e329c65b8cc719b2562479a927f250e3c94a1e902f249e43fc69f8d312a264e3c68f94b1118e5abab60cdf11e1559b66618d2f19aa59b2b4ccb9724b6417492f8f5124ca49ac81f927124a649f45c88ba317722f3c5f18f9923e6320c64b8ca7196e331c66c95891e6a49fc9438f25287a40bc92790ff1a7e34c4a89938f1a3e52c445d96af99aa57346618b8f19665abcb4c8ca4ad7f1db4a2856bd8a825a22b5dc76d127d5ae6a898d30ad6f253c2a09020a62f04cc98b56b5a5224412b59c2550a3610fa94ed29925395ac61b9897b06e94bee2a092faad5f2e5c82e8b9f2a715ab628e81cead5703dcb5356a987de14749d356a7843a515ab52c94d23d226cc8f351c9878a4722b51caf115de197c32e895aa47703bc91d56a1a90a252aa5ed4bd2d3f2acc8b38ab4ad3b2e845da962ead3716c443b8802ad332f7c6498f9727a55a5e8f98c82ad2b252c43685e121994e9e24e93a6ad27156c4a656918f661ed4784568f81ee579ab46cf072d1702241b5568987de156c19393acad0f271485d5685864e2532b41c6d30daa3c22b40cf9d0412517ab3fc08100fe4772a7bd2d504e653da8e4c94b04aa4722b3ec2512222262421f55bb876256ea87cc38710c243e2b3dc0391bce050ab3cc041007e4752b3acf0b04a6)) (q (ReplayFast.packedGroup 6 0x1db494b86e9201245b4b4885ab044a229ca4b965f1db63da445996c328ae3b8c33f84631ede3c2a734c94918ea1eb489b9003114e5eb4a4b8ce11ae222cc29596c320f632b47348445088e118c97e8f0b2d76132c7bc812b025a057c8b489591eae5b7c1e59731037a5a34afd90df18bd57eeafd96c92daa50f2b5dc9412c661db42d896bb2df23da4771867f1edf3dbc9a15259ae564e74c01894522b22234447930b3042250c92c96c5132e24fc07b89430a8a5774897957122d6250479c9075242a519404392cf1bc63c2a92cc93f3042250c82e8b49296a49f492c8bad24be2f5c7a89803128a5cacc0c80f7273a45649858ee1303e347c2a28cbf2e3e49b49ce9159111e2234aee930b303203dc4a18545293e1db4374916d2d22089445390812e2d49b64a08b5d26da12dc266898d279a132c7bc971d129245a44ac9573174a52443d692492e622f8c80188a72f5a338482f8f991ae242042958ba11f0a5c5c65681bf172e49b26f1cde3209d5fde63f97d8ae5760844a6894f12860fa428e951e9f8f15143d6954312920f3cbef582395e203545775003afce229c84097e0b043600c4a298210dbe606407b90031dc2607c4a69823096e133426589490f5a50a4840843b2fc611147e39821128a600c9ce9823099a25248ac94a92e5624fa7e3c21d302e3f1c095812d02be26447ab814300725fdc84d83cb2432256410491a2b02f5584b1e5823928a608436f9803273a4564447888d12821d9c8b595dd127d50163d6954327e22522b1ed16722d5607e07b84ab0a4e10da770c52308c210e2801d39d261645627e3c21d01ee052cb8a8fc72bb55cae3d6972b200557beb83905d1795378627e84eb039158de8b3916ab0334e744409158b043253c1f49821300625144a783e90a7635cc65f8b49296a49f4b8f9259273a351cc0c915917ae25346708327202603dc28e97ad2c6e483ca8f87ad0f6a550cb62819d1c3a2eac4a48c772fb609cc26683cf283a37846ee894116b659441b591e92bde3f743b395e316ca3cec437833b29a20ac47708cad16f2317cb8e8d2d303e347c21c84652c7a5012c0cc94f30060fa429d939d01ee1474c0c894d241e608cc018945273a605c4a084cd12921eb4bf35823afc210e48409823033606742a983270a3a03dc9ce97972f5a603c3d692e912923c1c1e7942b2fed608e4a084cd12921eb445358219d6a2532c0fc793112a528475d9090b03b00cc783581ba59e576c1e59650b033253c28e83e90a76253419383a3241e4ba40cd933eb02f60548ac97e71d4e3bbc4429565293e24fac0ac76722b25f9c8b58eef0f6a5592b26c6792c99604e1c2838b12b1604671293c2add300fcb744eb5929e14ec75a580f9cee0e541cd93bd2fee60360669540b0174204b615809841e46cac02d36b1f8f55041d993bcafe7417cb4f922116dd50169f2936ea007223480194051e55601e7959158affb336472395892a26531abfbc44508861194bc34f79928608a47bc5801929a0ef499b9000aff7251c01f83bd2ff65fbabf6cbe31f3140968129036b00724fc4a3894d3006568407b97ed2fc66004bfb894f128a4e7445188a72616223c4468f7d2c6e5b0c22397fd129e1da436f916aaffb5ff4b62900925fa426c01e98072fe6057c96981b51f8d5fce4a0876d2fe616ac9169208affb250cb6184472ae25ff48978941099a04b4969930d12920104c025807ad865f8c22392fd21365ff497b97f31281601678890ceb00760049ce97e6b0032534bf695432fdd5ffe096930caffb250c07b97e3028a5c5c01b90acafef5fb49ce97e12fee5f9abfdd2e128e15fe6366875123c95fdebf695432fde2532bbec55307765df2bfad5650ed2551ab89c3e921365c4ab56c0f72d595fc63b397f0afe70894b5d57f1aaca551abf7c947007e5d82bf6c4ad128d528685a88aa9f5314ec7838fa929415fae7128454afd32de4b8e57cfaf9e46f2bf3c8a7140a228abf2d0b511555a367ab968cafc7112c22196c2ab6b253c44095b4afc30fa4b8650438a42410abefc2731eae4fecb46513da27a2dc2b45c32f2d155f762569712afb73ea4ac18f06af93550cbe457d999265c82bebc079038d4e461479390afab5d0cbe9caf115de4e0c43097d19e3657b2be7c2c3236d5f36069917caf97550c84097c9aec22532be3c3012c315f16924905ea2bf01fc8af57c3aa865ef2be0c19b033a3c1abdfc52f20a55ef64a6832727e15eee0539376a7e34fc44a657b9808200fc8ca5543aa862532bdbcccf19a25d141c583852a295cee436973aaf6b265c8d25777aeee34eabd9c6df2a8d5ec60e5898303995ebe82f8ba0af5b4564bd5d637114d56eeadd919aaf531db4ac357a7a0be492a87ccccf19a24f2c87c50af8bd642babd2cf6b2f47455c81757a198d631fa87cc86721f15e7e13a91ceaf3b5bdc8d44e6d99265c846594e679cce39b40a5579b99160bd4646544ba8965c82a05c90b2815545eb9e8f1d2a2d5e665b78b7129a23c648bc570797425c1abcbd6c5032e250cbcac9452f271d9caa357919f2e2e845ef9707975654ec5da9706af1f330c81d578d9216240abc5cbdf1f2d5e2682f8ba117695e1e1ba96511cb55e1687f9448a337466c4a34f5da24a3d72bc1c26d23b55e066fb9398aeff14cc28a90baaefb087cb1653d5a7aa) (q (ReplayFast.packedGroup 6 0x3bbe4a28f650d9a13344a0894d0ece461cc38980331024e748ac90030dde1ed43d9893f2ed217d47be96352a3f0fa428e951eb02b1b5ca5496769ecb62049ce8f65302a0fa428e943d088e110c22297e1129a26f47778c5f310225149ce8d47099a25048ac90032a861ed43d991db2b624564bf89797241e601c804954729524f7486b55b1ab622f5c5a494b524fa2e5c5d184cd16b62d9456494bd24925c745cf8bbb22725fb48f9925724c23e243d68c771906499c23284632706147407b821d30c633843d987b52a862504696901307d2347c9ce9565302e1d9c8b5893f15ba3b8c7be97f31e26431c6b9951f1e0e4494b83952528325e2c656813b18d2513c81f8b6f18fe5c7c75e92931d5956c64a1951f2012223ca4f893e9ecb25243d690029d5b5c84b2350118f5a1ed4b4886191dae186c83e91f720223ab47b253dd9e724f72c0ad881302a251275ecb97248a5ad4b8594b2b02b4e744a6915926166064c0a97e722b22214b4888830dba3b8c49f581592861474a8f4eefb0fe2514c40894d0f2622e4c0c939d22b2229c9858eef110a1ed43d687c1294225242668941127e1854a4f98151d7a56c2c44d167252d621e3669792b10b1484a8f55b19286547cad885212121620ebf397cb0f7242d2c40d39d2006550c4a3894d095a5fbab7dc5310a2a483abe3d619060e5f1ab40d681040e517a986d2d52619575e30895d6a1e72f045e190f32df55f761f497dd0a3a110c907587f87d25de2c3ecb492d6a52cc9d5913da27a2dbac3dcb6f22f22dc2bc2d38f1a62404c69f92852f0940de4a683cf206d49be2d39208a7f70cc49fd4f859e1a3edc8f057ffad8a5ffaa7bcdc71b8653da972d1672d8a4b92812d025129942be857893eab931d5cae455ff929621a4aff5263a4c63e127a8cf511f09499693192649f133d449324f259e4a3e227c8cf251f215c6eb8d926eb0f35c6c65c571fae3632da7a0cf412e3d49f693e971e9f332f947cc571d96f65c729b7d25726dd457e1dc915eac573d64b154ee39dc62512c3bd5fb12895ceeb9d8946afe35fc44a25875afea2512bb6d76d12895b56b6a894cb0e75b148f1585db0ba2532c38d84d128957ceaf9894cb06360c44a6582db05a2512a05d40b12955dfebbf894eaf931eb4be45043a086253abfcd7f912894a5e94b8944a567207495956f3ade6253a89dd13b12914bee97d8942adcb5b944a756bd832e5af2afad5f51299597eb2f8940b0df0dfc2a28311079e021c1398376aab73a2caad55839b8a560a926ce8f249953e6b6294f8b0db0f9c097849d280d61aeb6281a2a20b08943ae5833b066251296bc3f725ad5b262a996c8aefb12c4bbe57518d9e5d429a4d349129558268409608a7ff0fac9ff54b98f5e52e29cfc823273d4b7e18992de9ecb44947b25825b04a5c1aae0d5c11e915a76b4e9706a5234a448824fc59f8a5daac34d691114d619e37e86fb290d619629095e6b0c7067403981c8b0c30b0c1629130a1bf2bc457790df2705617e10e93aeb0bb0c6c1dc9364aac355848f25503928617d4a81585b8a3a45fac2cc26123b5615e0cf81a128e1615609592c4b0a704b4c28c12b1e0d52cea599104aeef5ddc69c584fa1ea380c8d0584d8ece1b348b54f97979648fac12d8252d395f1ebe3908aae6b250449f876d2e69491e9238f96b09747544fd9196b0931504bac58478fae1f0c45353af8a3a4ebac22d05f1f29610e925979920bd4a46921905d2521455ea898d211a6234bc69f8d3d21fe455ac20c4cd12921eb486787c928514deeb8d937b2b115c26b989709226960fe20b841d307b052c4b68148a6db4db4b8e583b80824d7ac1cc3cf27895736ae6971cb06f461c4f391e2ae433254b90583584e23c1ac19c60f0ed25fe2bffd167267e45c470e97feb0630a3c9f8582fa156461ac16c60f252d60ae3b39546b053253c7959592b04f4c2c1f49592b04b45a45e557df877a0afab8bc54504e60f3cb8b97deb01f0a8cb8bc29d2d1949b64a68311076a47a29c8d3911299378e83a93c8a7f351c49fc57fda4e2331cbfe557182023c2ab26c9410eea59329a1ce1106d940be4409108afe7417cbf98b70afa32bc457797d12705455e8248f6b1e4a455c7c4902f1f3550f621f898508715b569cc97bcad9312ac28b83c1044e47b2afdc6cd1dc55aee89292ea9edf00fc25683bd28e20afa771d5dd2b65515e2f795a29ed31e3c40291d4a92f243c4a750258f5a550c8124e69929e0c9cb4356999e364f928b4d14317595fce5a497f2ae575cac88250df9e3a57b296bc12b25ad58beb1789429f8f37e405d57cb91565f2cbf357ff844a5baa770c6f50dee476292cd38f1a615caebd39290b04331844a3894918ee4514bb1572999163234b189728a9b714cc7eb57c5969225045ae93cd2f894e4eb90939329b5600ec019821128a5cac92c8ee1127e2f5c4a181971ae2065470e96c5273a4564696888d111e4c2c07b9013129a2eb465f8d472bba527c8b589410ee21d94266898d025a5ffc4a48c751f8e3d5c13890df226e229cbd68c5f22d2338445e88b30a5606cc89a8cad2d313b8649f92592e564e74c01894522b234b4c0c80f726163b84c0f888d111e404cc10894d128615145d68cbf1a8e57745eb8e69273a4564447888d2bba4c2cc0c80f712861334aa28941293e) (ReplayFast.packedGroup 6 0x4994bf6987d1e0e47ccad59525190654ccc3c8cad24ce5c6cb235861a0063ffc8b55119aece62544a08943128a1d9c9ce98a9129225342ad916b1d82400caa187ad0f725fbc4a390812fca61fac4ad895223262a4bb390b130c241eac56d3ab28ee44f2c30c94d051e61841de919ab157081c0c191b2a2332524c4a98a92ece42c44a1939d0a76253499d893f2c9a44641f49028b12b625425e98a9273a5d9c86b90b10a760fa48145895a0f62504bb3894907d25de4c5490b10a7640e4814536faf72030a83dd07b31525d9c858853b07d240a2877cdfb06d541ee4a398a92ece250c9ce88f7104623cc8ac84bd1292629c49f57679282250c4a287673152253cade86df129a5d9c83d9637077a569a83dd8a9129e251441189430dbe4e744a498a7127d5c26668838b2e115d9ec54894f104a25044a289430dbe4e744a39767129212f4c03928f127d62469f28f192c195d9e62f89473152253c4128941128a207c65f8ce1129a250c36f95bd1ae21d9c9ce8b49296a2d6c5b28bab24fa495c89b9767312212f44d482cf05aa351cc0c87ad1a3e601c45390130b5e420483e8edb20f63cbcc0b94bd29fa4e6c8f48feb24920f041d98cad2e3a45245d293dd1772498482f93b32d3a49947cc91f324d240fc9388e47298e544cac48cd9198e5c7c8778c6917ae5e2ac48c941128a253cc548825128e5d9c89b8c5f103e32fc67089431ae21d9c9ce8b49296a2d6c5b28bab24fa31d4c4890390f5a120cc038d1f1a8e229c2d79013210234b476d907b297a53f4924971d17ae4dbcb328cacb14f25042d890c71dc55d9e9ce930b138e51044fd9302b123251cc54894f104a25044a2882312861b7c3b3939d312245ac8b39767090e601c7448941293e24fac48c825312224fabb3c8232b7a25043b38ff7127e40b42d8964d2ece5032c4fc3bd2b4d446641288f32231435e4799158b15362a44a7894d21ae0fa475a573b928e1eb4b9d58a9b152250cc4f98a7210262549ce8941128a1d9c36f915920d245ac44795dd127d62a6c5384ad128d5dce3cd913ab14f627c4a198a726160fa4a378944b14f629c4a797732e19629ec5397732e19629eb9b989f1286505436f8944b14b252463b91452fed6256c4a89c708e6253cb9b94150dbe2512c51cfb70d82444a9fdc29d27f550c610e9430b1172314c45589fb13e2512c50cc7f1cd9627e4a19803312a253c36f89c708e65cdcad7888d111e2504a4f893eb13b127407b852b08815edeba297b7313700e40a15899a57256ba7cdc753230d5d962939764afe724fc56e97f29e4b3c947cd588d9f866232c4bc9430ece1b34a085355928224fc2d89355218e5772c4ad5d707de1274b8653c7ae8a5edc9e355d7abae12fcbb9d5d708fe5dcac49c5ef22ed54ae0cb952aa2d348fc8b49246abf316bcafc5773abae12f44a49881129a2504bb990391d693ace7648ecb290d62464a085b131215cb6797972c9d9b3b347599052b123431ca23588fab5a320a9bdcc9726f55a66b4c960cb11b16a47d3588b91864012a08c9430cee1c5ca08537392923f0c9b985a9272d3ab64f19030a89f3c7c4ad55cfab9e46aaaf4c1312bd156ae63b894918d656c463f8c5f228a5f62bb9d7732bad45c611291709f7f067c7df4f7f83423efa99dc947052a4cea7c8cf911efd45c64a286cd0ece45c2b45c5412d153aae7558f0ca82340c44f19350aa7754ecbc555ed95e257b457755bb8d6e1ae44ad501d81f246aa74fc93f0bea21dc74f90cea69b4d344e4901cabb327248bf587da4965ad4a3b987ca61b0a4414b930cae6b39944ac4fbba5d63eea959c88325653e363a88f8ca56b51c480f574f9f02492273dcc832f9f325cb8f51db833a4b540ce819b28e23c1c7dc91daa91b0c9ca464fbd9f723ef280ec31b2039575eaeb83e93032620475a894caf9700fc1de80baabaf4e744a3803f2bae2204be555d7929a2514aeb980331025f3c73d9803273a251c01f89452f9e2524c418e87129a6204ba792b49cf7250c29e939d128e00fc4a498831d1a065c73d916701524cdcb9a9029260e3ee273dc947273a00fc4a498831d1e3a341de94591286065c4a3977d0a7a0ef401f939d2fce5f2caa1930b29ae466c7f9893f2df6399473d95dd12b25cd44c68f78a56b251c1de939d2fce605caa19000a3b7476c2269028af9f251c4a683bd007e4e74c4097cf210222ac9858eb4abaf25144a3803f3006575c95a894d12920ef4aec55d7928a251c01f9803273a2534aeb8947129a0ef401f98812f9e4204918930b1d69575e4a498832bae547c4a155d9895a5f3a95ac90b1102542c4a18197128e2534bbe92b50a7a4e74bf388ab2a861ee480495d92b764ad448595d91236245c45888b7127e183c3b688770b625042addc941096e132c4c68f792b7656ac79c9546ab77251c0ff97c72b754ad63db92b4a91b14ec9025631afb25c84b189293291a5ad2c40c48331015c1e62f95b0ab874a6cae155ef972e2e7c7ca95eea1af120cc4054af8f364e7ac20c9490f5a4e748ac888d111e3cac7b29841295d3bbe6648cd89ecb25244a0876d227616c43cd907d1dae5db2c40d8811eca25249ce87ad20053d967b29881273a13344a091591dde2234447976d127d3bbe4a68eef2a3e250a9eecb6f03162dc2ad8d1032fb25c8489b8c772525))))) (q (q (q (ReplayFast.packedGroup 6 0x4d409b83cf1eae124c898590581de3c1ab10d621086d640e0cb8942b2030e3c1a958ff9e5e3f3a826c9470f5a413271cce391e614aa603c92a8b1fb04244a155c58ed21b7cae258fb877a4cfcad358f9a0124602a1dd43b2ada383c1b65783864a5e0ac7bc21d2f9563d604498ba9e7b0b9c79e58f3832e2eaac78d03f24e163be4a6855b2f795f5666797d519a15a0617382ed2d0163ae3b498eab1db422c17b9618a3271d648c958eb8dba45aac74d33f203d5a06c6796809e7b099c8c755abafb256acbcd8f3d2e7a5ad2c6ec22531b961ae578865d15dd616ebe0985aa1fb250cab29502a37309d422d4e399c7246e2a0ad41505422532a0ac3e7282955a684595691e1550568b19414a477064c91d542ba2ea279c8b953bb80f2482a720cf07215a48ea997c041101a4d7ac4cc94f12166262a0ad415127d639e3ab94acaca704147ab5415929a09cca0a894f12861b7c3b495c5098e0f3cc0b93d72ca609441de92c12ed64c2411293912b4e55b42ac85551eae031c064810531cd594ea0a8943129e1b7cb29981726125f8ca3182250eb21d2c7be932eb1cf4dac22b532f879e3fac26393d704e650544a789430dbe4ac4a3795af217e5c649978905123a50dc83a845b020a1084c738e4106523d5c9dd911d2856097c78590fd30d654f2c73c273098e116c4a393d7079e47a4bc383c3008e3d547fa87ad2711594e49f9415129e25341e795bd12861b7c3b4963d23d20ef42638947117e50544a789430dbe2804411894d27ae1da41e7881f2b7a4ac4b1e91e92612518c77183c31efa09cc263964f08b6582cbc3868f008e403c7aa55c58eae5712b0ed61d1116593cb295597929e1b7cacb58e5a116033cb0c550d82125432a56d4ad23c5637e72a98dea0c3011c83050bd845242f28c9c86b2325638e06480cf1e1563860a8815d2359637e7248452ab33253c36b9598b1bb5794a7558dba67e47a2c6bce551c92635a8c9c9092325636671781c6b1af042422b58d5b19e071ac69c7570c1e4832bb5cf0b1f3a011c17253d99a5a404c9ec4fab9f565daa88ec13722394e269c48946b1a31d3c8c358cf84220834785530783364c1ac66d3cd2fd138a629d8e28b1971d848c358c981fe5432c63c19d246d631603c80c2b1875594771556980f255a2c60d12522ed62fe1128757017562f610c80c4b177250c29e810921e952564a1853d29296126c248942aa732e7ca9c978a9e8b1da47a25415a82a2532c5cc13503360414bab54f78a7653dabe6d42b1e0d5dfe07f8465278562be0fd98aea2af32fcae092af29623db48ab51dba11a5dc602382ed2a39447609a8f06b15f03d484154158542156cbde52c180924b02c0dc17b02fe3c2abf1c6d70e9e4c22bd5d5bd27e14c268f189e7230d5d9ebb3894cb1032f2c7cc5767aece1334c4089490f5a251c2569308ae0b21b4b82507ba616228ac40d39d310241ec241851d01ee5eaa73bc1c3035a3f5aa6dc51529b56206bb384cd273a25144a7907b0906620441288232fce229c84088a3111e4c2c4a4881f129a56f473b97672d86607c10e97e301ee118422284633036050c02090cf127d620683d9767310212fca0a507baece41ecc5784cd129212b4bd64e17911e61a273dd1f31cf54dee8f9951319064deac57d39d315e41ec84088a6b167081c8d955f78cea19acafb50b1aa7a3c2a83dd767099a41eaaebc60f2ff13a7e49f87691d3d41ee4a4894d26124e744a28943127e1da4bb3907b315e575c4a690b130fa62cc4a38e17223a40b41e589472fde0a5c1de803f127e132c25b821d1d6a5dc48ed98552ff64b54bbf92370c1e01cc4ac8f3b2f9a0312984d5430f5a5fba70bc53b22ce4cdc70b9205044a5b14ab058b3a73a41ecc5795d7316642c445c93091159385e053803f1c2e51c4974933e9c2f04ac70b8144b16f00fc1de80bcb16b1d8490058b3afc241eaaebd07b2bae5f82c50ccc318d66282c58c5f523f962be25f9766a1a30ecc1e596a4a0f75d9c266894920f6420425697ad285141eebb38943128a41ec4a794151046209440f894d2b7a4342bd6c7ad128d434607b84cd1292132c36f939d043a51fcc0b894721a24564c0c97ab2616223cbf185230a4e10ec83a84453036050c02090cf127d50569ce8945129e250c36f976730061334a0a946f129214bc98580f72e6e12b44a387ad2f5941ee25f9766b0fb23cc451513991e64562b4ecdcf2d395a564ff9694ad3b37346e893c8a023325cb8d50d7995a4a62817c7ad205d4846908895aaf275ad48a18ebcb0c3253c1f4853b1fad3bb675e92431dd961fe89b8c609ddb450cb5a511982e25522beec7932e195eaebd588a2ab1b56348ca50038f261f92c46d88d129162a610e9500af070a74bc15895929231d489b9762aecf250c9ce89452ece6254c5496c50dbe1b6c36e90030ab62532801d003129a5a44bee8946b1535d9cc5490b11282250c4a28767273a446425e90032a86560c776987f30c23c4c44291592c122534bc997fa9ddb3bb44a089430ece58dc6a38b49296a2d6c5b28bab24fa495c4a38c5f21ae45643d687b51ae625346708c7722d62f5cbc991871d823ffc5649011044a42d478990c7297a34b468f862f0c6a4924809851d01ee2b74bf98af12c6a5c74b4e8ba10dde2e94bc58bbb22722e5cc31926118d2) (ReplayFast.packedGroup 6 0x50aea15893eaabf557c4a24ea985463aa2984d3091289547ea8f894ea7f70ffc9fd576990425da2cb1d963328547368e68948b37b37446e694d0b377375c6e994d0b37315141b659b7928a1b5c3a89308b36b0fa48954e9f9d3e3c22cd9cc610f96317a962c03f258966c601f92d0b35f3ce43b490f49f9b4e742a28fccb35b010405d59ab844a1d449e859a98a8a41d2cd3cfc92d614fb621e93ed0295584eb098944b34b22fc45359a391026592cd0d18f1bd24632b76c8812dd9438e2a390e2ae0f5c1c4a35985b30a252aa36d46d129d667e9ce88aaacdf3e747ee58f9b1f2253a890d1211bce59ba7eec9491fba25cc8c756bfad7e2512ccec8d529d9666e339866b26fd4276295824d21396666958943cae9b34f46b8974cb32f116c4c78456b32b4aecafa59938ede4f82cc8d541204d4d2e1f7934aa6273c24b4895dd262538267048dff2349663e129943cb31b07ec0b891b2b31707ec90a598981ee14acaf296d8b13b0f9c785909b04a6627280ecf2f20394fb6a4d93ecb30f252c12a92ccb30b09248fa548185422522ad9c9450dbe459cad9580d81f2071aaa0d541301a031c84d5027a54a4a7c84d57b3af66251298dc6132636166481351ed8aaa47b2cc1c94b077201d4cc19489238a383ca40598392960ee403a91f4b303274c8c855d7abae25127bcc943032e3de2cbfc1972c32073a702ce111c0a07dacbec27508a5379e8908de71e6165ee8b689ed22d565e610e80f7286226440a15977932246bacbac07d06fe4712cb7d96f129d4296b6286df0dae42944a15973917200fc4a354e99296095403f94e8a45309c49145971a67e51ec783570391025c0acb7d597140e51bacb6d2b9129d426684c8f069df709bc9144f5592920f3c7aa4ef59dea3bec8e7596b999249dc723927f250e3c9492790ff1a7e34c4a89958932d3411c66c59678a5e14848c5596591722292b3bc9450c1e59dacb1d7e922c25732b11d62308a165861ac8cceb2bf156c4a6595d9fa244846f393eeb1336264785543584e650d2af0c2452bc13f4e78582511fa557be4a286d725594a1665f92af2b1234b468f95131a624a148099156b04b6094af7595bb24a5e2aadfcf2b117e56facacd47729a16326785909b3191655e11280beb2ab335ca585953a7a23f22be3c1fb03fa5f1c181830b1e1565461789618b27304bcc9c594f80ea5222c93c17102ea4b3c1359926a3f7250c3b491fab29b578c4a0594b8ec61dbc8895949842e073a84ec0f721393f5e7eb894eb28f383c7008370b28b1b3cba95943a4a625045ae8b6531994ece5cf949117764ecaca0c6b502fa2502c9fd1250b623d52c9ed1671fed64ee24e80f7259e04bcc1e5939893a4b9ac9bc25506a53d6e4378f5aae733c2c8459738b26b420445f814ab267427c86755f79d1257dac98c3cf325f09ccb28592daa860a3cb7389469c7344942d88e38b1ab148cc6a592b810a3c1ac94c2472a35649ebc39072b24b52f49298b652fd22e84920982520bd648e1fe83fb267d648613883fb2dfd647e2338fe6a89334fc87f9448b23b156c85f591b92824484a9392ce9dbb250c3b48edcb2334284af492bab22f05d401c9326a89f21bc1dc8eccb0272174c098865289d5c26b848cceab23202cac85915a14239028b4d24522d152ce5d694b2b22701cca78591187ce426c9d3590f8c2a45aa720d15d1c814cbe39092b6af9b317cc4a57238d9a45aa8dfcdc11f3e01dc8df546d8dbe4622b60d3271c565b02ac5c94d267e0ee4188901eb1d363a44a6590b9c4a38c48d25433843a50cab85d31120e5491e18d9602af0b34b4bc2505fa97a494c5b297e92492417caf78b97248a491cb85923ea3773cbc13a8450aebb4f6488352c1ab6e437ac77d8ef05422532a0acfb32efd3f5e29e8fd6b1df63bc4a794150e9e4b04bae5899a13609a422d52c1927e63bc4a794150e9e279c960882328a14b067be9592b21b0f3c02380491eae5e1aa0ad4151299587607a8465087164264a7890b3211641e79594eca82b505449f51dba6323cf48ed510d92860424886560bb15e55a2a0ac3e722c650529a2c76d26895d9624c855504465d92a0ad41531de253ca318942a82b0f9ca0a54f181ee53c2a0ac93f31de253ca0a86df22c6250aa0ad1630c1e279c8b398ef129e50544a1960b320e5874c8683292581643626398ef320e250cb0e9167079e43449f985550ab2643413986150c2e62648dd99073216562c19492c0ab1763bcc8384c732160f3c4a193d70c2a185cc4c9415321a4fccac5827322ce253c23c8f7d2d864604a36972306d65e1c07797cca377279c4a794151efa4b0423c8fe928da01ccb618225265a452c105936aac17251c24d83bd22523df47f490bf044a151c48f977f1f3a0f3c139943aac3b63bc4a784c7117e464c4a189e70c2e459ca0a95bd10465eaca428a01103e562ca288f1331f60f3c9eb91e9078609ccc77894f2c3a1d2ca0a8f7d08f242fcb2796c312322474bc3960b008e1a3c8268f54a5835054bc18273079e131c45f916731de253c7be946d286e0414783804925823d5417291bb0f5a4cbac86c943129e3df4a37590bb1de250cc838617129e505426395bd2f565214500881f1e260f3c9eb82732c3a09ccac5916708f23df4b61964f06d65e1cbe6cdfb2f99642695c9180b20f)) (q (ReplayFast.packedGroup 6 0x9c4a8d89472642697c05380a91e0e4aec7ab992904e2251449f89410eda682c79781011e166994d3183cf349a6682d31c941349a2522990d437274211544a4909b084210642d8912f0f5a1224990949ab4172514d2f8941127e1db40549a0b043a5d94053854507ce021c03c81fd34c6459c0c980ef33a60742d31d2bb1eae3c1c138951b342a698c7979a6712821db41f3841b332e4e7425e95871291699e07b81c6b4cb4e7425e95871291698e138807907ce4e8422a84bb0842550420d81c724160864a395a0bb4be25148b3893f128202a47d686d7225d3eb64a0876d0a8a0f9c4a78fad064e156c15382712a365c4420d9a0b332e11544a4939d1e5e561ad30c9450dae1db4b1b5a5f814e02a4c908e409f5b253c2ad92e31f5947e6904870323f16976b3e908ab4b725143b491e4a9ef1334a7b5a59975a4a42d2bcbb9179d6956cd09786b4a7252463a91372fed40ae4a78315205569467018e1106e1693e5b78b710d7e1b144ad5a4d91aa561ab72d5bd062a5b92d25d6912dcd669e18899a69e7b0f3c79e5a49879e59bad23d1252a8609cc1e784cd0fe64632a55c75b2955417e5ae89411692417ad22c6df2315690e297970123e9690645d88aab47f550c8ed8946a2eb24fc8b791751e7666bad1ed46b2c9d54a629d9528a06b40d44a75a3ba73a131c4555a3986220c9c19595b5129544867d6894e9bcf250c0848de7292a62ec7019120aa073cbc0f49502a067253c29e90329f7b3ef44a7530582064c12d1bd30b08ee5bba830c9491f3a1334830945cae975d2c4a35a35a73a228ad19d08132e646f2cc2c94b00fe1484cc25a31929231dc9f2926aa47f490c82e923ea1eb43d48d08e03259d4d3e9a7893eb3e367c44a7505fa79a417ab37c949051e59baaf5c5472bd568be07b96e8ab0f561c4a05a21862a6882d16c51b1f815966b2c93f6a68f223c7958ffd268d68ae297851b23014b2e4a383c5007e4b2ad14c9430dbe540ad13c24d2f054c964a58311264961661239858acbb091cb2e5a25a5d210649be552f807a54baa53c0ef294d5e16ac494b11e6a5e12755d6331d55688e78494472bf141ae8358944b443252c28d94269d6f3b148b78eb71e1963d6c7a8942b43f089401f80bab43b040422c5a1b98fe58c6bec963119196866a5e97c4afa75f4c66854499a624a04a24595d9282042425f9921010e4474cae54a38a8a528ad0bc3bd01896856259845f332d684e6e68dd100725b049525a1181de372cbe0851d2a7947268e4894ab41f41d478550cd9d923b2c8665a0d927e21dc7a25a0b897a0fe49194fc18a763f027e6c8d5128209c47e6556b8ece55aa81ac53b2069682649f85b11d91681e1f4936b087968161f38489332d4b1e18d92c6b40704147f35a01928a1b5c3a79309127d67fe984893ea9ab207ca6a894a9cdf25143b498d18d9a6342874cdf31cb243a4737563f929e155cb1f51a59c0238348d2517b927e16c443b87750bea45cab50c08100fe5a848bd59fd9282132c08495d0b3f75b149845735a9a6456c97f4e6f9cde5cd2cf8c88133e152b6a568944a2434484cfcc0ff1e1567de09798a8b3eb252c1dc947cb3e767cc4a75909929e208cc8459f3a57267c64869180b3df42d4ba059ed80723e828aec2a9054e457495d598fa0fe663acf5cf2b129d4576082915cae1f459c4a683b9200140de4a682a1206d654eca991c4a2bb3c1c8ae970eb3d305c4079814eb3cf14bc275918ab32b66544a653f787ce4fdacf2c94f0a360fa47eb51dda3ba503c04080bab3c73cec2fa91a8b3c314f41f49544a8bb517478557b5af6a43d2b18d7d92c62204464559dfa962411c66a50bbad8a1b5c76150eb929e2204875578d923e5e32959c7b7256557664a795d921755e3640f88812f1967761f4998f9e16426ccc759db9e5e04248995849a80a5b9ac81d90330915f7695897dcb3b33cac9d159d78a8a5a32cead3112ead674e112920cb3a3253c1fc855b1d69475e89285b12201672e2ac99cab303251ccc091d6b39f04246f359cd8c1e24face5c3d122153b0e10e8ec2b39303cc0b8983cb38f253ca4295929eab09cc9515481a9023d52ce2c2733371670eb2489a32c39670625d936a9d333a6c74c95ed127d481682e93ab12853d2e28e8f4b129d4cbe7548940a66b3c242d59334b24b40b416a8fecb08361044a24f419e822dbc93e94b51692264c5b84f6380823d8a8edd1db12913d967b28944a89f0ef4a27531ba636251a986c10926195c8e3b49722ab7f1eb4adf5169a2d2417aae3c6df2b8d52ee0cb94ba9ef73decc92595b9ef6656ac15d82b128963eec7d894cab5756ac4a4585bb0b6253ac73d8e71289623674a988cae0b5c144a356278fce589aab0d1672ac165d6cba894a9e073c0c99751bf833a46fac96c2a132595646ac889469e7b3cf44a457e3afc6251285ed0bd128563aec758944a68b183c9a254dba9b6253a7a2cf45127d4346868894cb1a7634c4a258b9880262e27c6cf8d12895dc6bb889489eff3dfc4a7534da69a253a7dfcfbf129d5236a46894e9f373e6c4a25815b02a2512c26d84d1289621ec438944adf75bec4a75885b10a253a819c94f206648128c0c94f2316280c8c051ffa3fe250acbdd97b128966fe480894e9df70a3477d4ead92863ab490051939192464a91dc3f32475) (q (ReplayFast.packedGroup 6 0x23cc47b894d35fe69e449f9afb261169e649f894d103e25241e79a79290a6bfc2a088f311ee209441195bd128a5774d7a9309032e4a3c8b5869712823ce4c779a3b288a68fc4525a79b5fe23cc47b881f104a56f4d3c9aff11e62534d7d88f735f169e649f894512923c4c2a0894d032e4c24349869723563cbc8509add288a5b549cc88ab128e13e49ce95a9313e25048b39817280269e2d7dc6972d7a436ad7cd309127d6bfe4a188f311ee207c41295bd128a605cd7f88f711e6250cd7c95bd104a2514d7d995f129a605ca1f8947093a0fe474495bf29da25049ce812f092e14ecd7e5aff9292627ca228946b5fb4c7c9d65afb928a436c9558769127d6be64a19af591ee208c771893eb5ef51c4b9a57c3b1ea51c2bc9c68b240d49169229792a88b25341e79add288a22fcaa197c30f5a5a448ac84f909e24e74d7b894d1e2613c427c9add2efe6bd2d7bc94120ee56a4714844934a96bd69198273321a6ab2be6d7cd128d58c663a8c7f129258c4c528c5eb5e72bc432f8aeeb5e300fc7d059fdaa8225044a1822b021267f48d2909aad5f443cb5780bea37f371c8df5aefa6664f8ad76c7672f656bae4759546b5d3127498b8496b5cf01fc29094f3833653cad72d691274552ce9d18946af275e4ca594ff3a3d213ec7f95ae389f213fc80f54e9a9d2251ad70cdc91b825f04c89584bb096251ad6fc21d01ee074ac4fd89f12996b764a6832732be4fca8f7c6370c6a47bad6dc7c521996b663759200b5af4b3c8d68f0ab5ab38d48415ad392960dec8e35acfb59e4fb2d68cf1525c56b3e72a8436b59b065c9d65acb928e00fc9559ac9ae6a03cc96859b1844a03e434899b0a8033ce48b55617ac2e5002d63cb5d1e82495c9b68ba524c22504a5e97c517425b4cbf6926324d65c6c64b8c8323e651fc62f5ac5a5621e4c99d5ac3929a0f3c93c5ac1997e3d22d47da8f129d42de29d90b6b57f0c9c7e0594fa67e653ad5ec93f0b561db49a75abb928a183ca315393a79a2502c52d8a527265f62d5cce1b1ead3eb6c908facac7701fcb1d5ab7929e14741f481971fad6ad644690daa5271484caf83f90a215c86bec97212dae4a4ac81c2e705da640a90cd2190171661e4a583c5330d6ace2668f52b563250c3ba86791f9d6abe1379604b55b436c45295431ea565be4a7882932dd6aae4a2906731de2502d54d6c51e721c048465aa7929e1474c305aa580e663dabbdcdc904965deac5ad31f2d1147c63c891f110c20e044a54f0392863c0cc5a8ff4a3db14a410f83b723d96a8e14a855b092d6a86080846508a951064a286e7225d5526aa4814b128e420424e9440b53f5b148b3912eb53b4e7489287f51ea56a6e1de95a6b533459c8b55a97aa8647a2d4ac7250402250ad49cccf10ba3342a94c3152a516a469ce84bf2fcd3cc64a7881f2b3165decbb8f30b51f0fe48195a75893a69d2d46cc771292499c935961f23e56a2e9cc99a0b51309447855a87832251caa24d51328916a1617999509ea725241e78f52a1b3223486c57379e32644286ccf2b111e436295bc5b1256d62c648f98b09da3252c76891d925625cdad41c88121b56a0637492beb4ff251c01f84a1077a0a5489f5a7d92822d6c8b09a66b4f74eccbf65a7992920f3c8ed5a77884e10bcbb057a9af522502bc1c94d07864d928d9d12505ae3fb26fcc4b309762562d3ac3ef2fb969c636d91aaae7f5cfc92551a79286021cd2891a6a1c3550c840847b114969aecd08f0aa1e35e1c22d50fba1f62532727c9412256577c7278de6ad0b09a42319996a60f1004983580982e203c4c045269877263a2933d26724d25b5c64154c9a99224fab49d6932d095e465a4893f15ba3e04ae697912f8a43c4d358add1f025734bc889452f8a438449f876d2d8a45aa878cb97032e2e7c5eb894317562ed4bc58bcb21e256dc86f969f2f2e2b22870d0e115ba3e045a495cd2f225f141f4894534e269d456497f324922d6cb4f8aef22ce253475497c11f7237e405980b523665e0a6fcc94d053a0f3c8f451b3aac6091c9c192cf01e64c9c968815b0832069c8d950e195ba3e045a495cd2f225f141f4894534e269d456497f324922d6cb4f893f0eda5b148c39637309a08944a690e1128e00fcbe583bd095a37e4968947101e65cd2870c9490f5a23545788e990eda5b143168631239a20147e190e12fa219dccd49030b4eb24fc3b695d6a1fb19e487e58f3979e63cc5dc5685a05a5a14d345a73a97a492295bc8770c8d3da67b48946a0c7154c2ab89589e0720244038f0320c64adad38cdc31b965f029b9c9490f5a4dcad37c419084260f2a81c5472a0569b60bc86aab4d7065c4a1562fac5e5e2ad34c94d257644c2ac3ce491ca60dd2d33cb652fd1624e49f95dd31263c22ce9cbd72fd9698e98583f911495e460cb8bd72f21666e7448e8d1d221b9cccd59298a5662ba8eec94b20a63d6c8ee5321a4ba2292d24c9491baa375cd245a0b9baa375c6e8851b33b95cd605e913f2e69455e9688143030e5be2bced3392f3965a665f8caf19663324cb4927b1e923db4a89928122ad4a969ce84bf24113f262d8887b11b23fb2c4dc18f31353d0e7a18fc90436033495256c1817a534cb604fadabd23c1ad2fd5e9128a24fcd2f894101523eb4d05821d22ce029c2a283e725763d5c7838f152b42) (ReplayFast.packedGroup 6 0x524e10e8ac9297a2d24bf9924916b667dc0e097cb129961c65a494b524fa251436b8bd72dbe3184a5e95cd1c9e3d44bf6901d2f2a1d9cc38918722ce1bf437d86f928aa24fc4a298710dae4a3c7be8615328a5a44a4987d511494e2e930938aaf3b3d4480e97ecb06b1eb49815afdafda3d429c5da7b1ea1435646a90d4a2234c2c4409110a03b2e94a4856dfadbe2f5c7c456dfadbe2d24a5a927d1c9e52f4ae656dfadbe49f4a5e9252b597250c5d6905d24bd5b7e92b96df174649845eb8f88b49b69344a04e2da59e053a8cecf8124a5423e5d28ba12da55f0e4409122adbf2f5c7c48e4f2dbe52f44a28b970d9a538cca14de792862eb482e9a56acb70424aea513992862eac8a19a56a253094489456df975a250c92b905d24bd393e92b8ba524c161464a2987d8ed2575acaecf41172e495c5d19260b5ff252c18d9986b1bf4ffc99f56f58a5e1474cdf5927927e23dc4118945324e5774b7a8f3922d5392e72598df236d5bd6c9394851e1e5bd4412909f104623dc9478ee31282250cd7f995d25c664847e6987cb2bb649ca428f0f1046209447b8ee3251e2504d7f89432dea427c29d98f531766574c3e939d1f9a61447275aff8a0263d496a592787d25bd447999272102127486d5927b24e56f44a29aff11ee52ec4a1876922d5649ed7f8f13128a5bd440f853b11ee56f427e995f22d6510479c87691282250cc5d8087324e6bfc4a694411282251447b916b0ed2250c08484fd1e7262ecb6f85530aae14ec1e5836308a212dcb0c5927b24e44e44a08943021263d429d939d1f9a549c8d7965b1bcd44e689c987d2166250c27e96df129a3c4c29d89472f8647a4847919cacb737747835aff928a5bd429d9aff11e623dc4a695bd22ce183c4f393db2cb613f427c995f21b64204716894511e65bd4b2d995f21b6420447b894d09d613e427e9aff13ce459c789881f0a7623c4ade907535960e4485983bd30fa251c9ce96e7203a4e2c9d09afd32f140767f3901d08796b2e40f853b2cb613e483a894511e65bd4caf90db210225342a9855709d613f447b860f27b6279c8b38f1335fe56f4d6584652a8202fc05e803900663c2c9bb983524356b2e9be9afd25a203e48d58f2f1fce4e7489c987d2a866b2a716c941349a16c446a93030cf244e4aa190b3352e250c4a3803f316e534c8cc913f1be63c2c8ab8e2d29ea0d8cbce538b88924e2cced5afda10200e401999731e0e41e49bb8f0aacb756f440f9aff128a5bd44118a0111ee23ccb2d894135fa436c84096cb28fe317ab65cadd2d9665cccbc56cbb5fe2d24a5a927d128a183c56494bd2b9a2e94ade881f1046280447b88f32dea596cbe28ba12da6495c930853b12820fa483a96cb197e2d74d7e987d273a4f5c9c193cd248260947cc92632cae56b49338fb121b62344465993d18d254ccb8d9037128a23ccb7a90db117a44dc68f881f0a760fa483a93d72706404c6a393cd1a5a6bfc47b8ce1197e56f463a8c7f2fb261e46639277255e391cac4927f250a544cc4a8d311a7e43fc8248f252f463dac9ec8d212962391483a938315922d2489a8bd726121d2475e4e4599aa330c6598cad345a146c5eb88f32dea436c8408ac91e2614ecd7f8b4911ee253475e8e45033a54947835037a8fe251a9edc225261164f66a38b49296a49f4a5e95cd174a2e84b6996cb24ae49848b3853b1a5a33844a697bd327a5c3c8008c7507a232b456e83bd0782251c62f91372dce22f49328d1f24d6404c1f4907527ae40fc9c19241304a3e648f98c83192e5c7c66392771c8e49fcb2b8c6918fe5f6465992af19865624a898d311a7e43fc8248f252f463dac9ec8d212962335466793db08be5c22b2bd79127596bf64a6986d07f214ecd7e565bad96279c8b38f130a7625342d888d52606596cb2b83f9206e50fc4a3940d22ce50fc4a3903711aa16c4b6589e7129a121c25f922732795036a06849525766bbc83a93d72d7e08949e48f19010a3f0ca0197751f4d6bbe78992bb092a0fe446a853b2df26934b268f2f12863f9ca939aef26661194c1f9377299d50368b3943f128e40dc46a85b12d96279c4a6993d30da489eb879227280650348059adaadeb252447b88232dea56f44a496071e2656f440f88f711e66bfc4a29443353614ec4a68949079e09cc1b584fd09f213accaf9837227208949ce845b2c465e1c07b99a12f020722b03c3e91f615bd6a4283e9251e3b8cb7a4fb1929a0f3c29d8fb11fee64f4ad994412de93ec614e82a32f824eb2a21c9452b7a207c29d894d12920f3c139836b1e7623c4a218f131f6213e4caf960722c65a2c4a0939934c2627c4a39139273a41dccd096232f0d510e4a288232b7a207c47b94852bba510c27c928f30ee5bd27d8cf130a7625341e7827306d63cecb6a808907d2581e4a1960723f5510e4a683cf1e1e4a3cc3b916b1282250c79c93f10a820a7497192d72732510cb46933f1f62099c07e922ab53725344a3977d12920f3c1479a9b1e721da43b68943128215040cb93193206476c8d3966f2c12134c133908d25ee00f4ba49198b5372534d4c9a9aae930f3c1d891db09720564ba4519d928e5df42a08557073a5f1c8cc919d007a561c84652e9a5aa4ba2915d399053a3aa41e785412d1a4b8c9158ecf05820b2c05880b735ad48be082922eb5ff)))) (q (q (ReplayFast.packedGroup 6 0x4e8c5a45ab5a4a652f45a4998b34f95fee88195b12e3e32cc9264e1f8dbe250c36b96c52d5552fea5f852f0dd21b9ccdf96910a56252c40f894d22ce63dc7b788a51efa24fa7b7c7d10faa516aa5fc6e90dce66fcb4896e7241625348b386d70dbe250cb62821d007e6a94c7b84ad01ee582c0e78251297e10d49858e5927463dbc70f9430b37f66fc49f5af7928e12b4d52803f043a0ef4917998b35ed4d265ad9348a49b34b4cb59646b37f1b7c36b894d24161cdc39c916712861ba437396c528a23df4cdf9081104e46144a4911b0f362504926922f2ff546164a3803f043a0ef414791292e6a5fbcb05852f08164614aa2551daf9e5c7c90ed6d718fd66fe7be920b114a436c4559543129a251c01f8949077a66fc17392feb37f1b7c36b89471292253401f9167077a0874a6998b70e721cdca28882712865b148458f0b01e2073c2979185337e0f3c7f959bf929225344a199bf109a211cc4f9a9d06c245cc8d480cb2ae1482e4a691670dd21b9c9058941243a54749058941129a1ba4373919f1292446c7be893eaa3b251c01d83bd28b237946f9893f1efa446c88b91992c1254728cfc6e90dce5a4439b87390dae5b1449f94511efa41a488d821d27464564840939d007203dc76181432cf6252c6fa939f04ea3d3e7a789b1233d4876307893ea41700e439c8737129a482c4a4893f28a2185c7be99d9128e0bb41de828f23325824bb859d98dd21b9cb4899d920d24204cbc520b8dce482c37386e9213e25348b3893f0c1e00e490e9ab52102209c3cd924d111a6a7c6f991b7274665e2905d5dd127d6a7ea2c921d877a0ee44a394af12955dd6b2383e91ae144a64a382e7225164febf69696afe724fc4a2827307ce5fccc9f909b0a8a50dc797965b128212f43b6894d05420f3cd2699a0a18312748605a15a1423c1ac9fc079129a24fcce8894d079e0a842a2965b128264fc0438f1907ce50dc79782732fe66854bba96c503ba075490e89450eda5184d4f907d1132227c9849547044a5d94aa0920b2d5e030cab694730082468c77b9178aeeb25144a683cf05421514b2d8941327e0f9ca1b8f2f0eda41f444e97752d56253448786d735ba564c8c095bd32615dd64a5986f12993cb6b9a8f2d00766a22d77c3bd1299489e7959302b1cf3a3474786e931cd50361dc9088b4bb07f484d9a5c9d7b0f9cb6154b3aa860a3ca5955fdad8a3ce48b554bda97a5fa4b8e95fd34e539160df81c501754f666fa8de9060e4bc48d75647995a252c69696469ed741e47e95977b2ee2502bd1d0a128e1412613a91d0b12b12b49095057927e02ec062860f0ca2415a81bc1e503ce3feaa99c6cd29c564f601d92fe9f635ad4a6897a6acaf6114b39978b20ba5732c12c3b925995b2e9e697e8a4db0f3c147926ca2cb4f34bd34f3d92920a3c79e58dbb1b62532af3c52b2bcd59de4a58311284d5fce25e9996a493156c29d98b530d9522e29d948ab147214cadd98a2a11f61cc8865a63929e14ec8215951b2a20bec84558edafda6a32ca8d95131d9658ed3997a6ab9b2eacbd3513392861d9c899505192b258648284e5b887a268c21c56b3ad66588472d57ad92862eb482e8bb531015296a5284ad2f593f1e6fe8fc69f033e04bf4971d2bfa5d3a9a4d19d16ca5c74d3e8b492e9d5a56b4a894aa7273e4cbd78b4922c24e4ab4ac793122a5a549a4538ba4b64e2ad7ecf95355a498489c9afcb2873e54d56926129226bf2cb4d96912953e2e8ce8f8aae3f3264b8f5879993261e2b8dcc992e35499e64b9878ab5b56b4933579dab5a32128f9d1f324cd524e8f98c849f332f347cc578b979a5e2a7a0cf41174548fe7a08ba4a4af3d0492b527da4fa2e8ad56d27d17493e5693e9256ad3f5a7c7ca524bad3e492a7c9d69f174152f6a5e8f92a4a752f49294f819f023e4a918d23135593dee7bd923ead433a1cb50515d825e4572a2ed45d12914f564c689491ea604149cc52e99b924ba2ca7cdc9329d49a6934894cb1a363444a2556baad62512ceacdc733a94cd6aee9334a2d33dec8b455f78dc657dad32c4bf34c968ce45c9a32b43f1d44d0f5a439216690aa53c193294d68b618a9a2cb4832204d2059099d1e6422a5dc3e9297556aead593d4b11b3a4cc4656edadda253a917c12b245d415e82b893ea3674e748d9577b9b8a5dea7e4cfc91291666e445999aa57f17bc36e92bea60b064c9825a119b866842c92d39d324957e63d795f89d8b3b147554fbb9f762532727c93f1c9e524c56494bd24a661c44a796df18c25e74ca195cd32c61db43a792ad22da1b3436a86d322ce250cd31894d0ab650fad31c8bf2d22229cd31939d22562b747c58af115de558c068909aaf3b2f5ca5e925324fa5e74366908f0e9e4c22847d47f1c9f524c56494bd24a649f44a08b5b16ca658c7278bd72f3a3d4436697ed29c6423c5a492492fe5524ea49860f127d524e5eb8751292659dc56f8f8124a649f4bce86cd22c959de5eb98332f3a3d04c168b5caf3b393cbce5493927e60b4ca18add1f0161c6c3897e3127d61c6c389a18af8b4db45ae8f41211e52f4be25a1996ba3d049b68e4f17ae3d44bf69a19211d40764a4828f1ea561c6c3897e3127d61c6c3894bd2b9961c6c388b49296a49f45eb8e4f1ea25fb480e908f2926459cc265493927e524c4a286d72ced) (q (ReplayFast.packedGroup 6 0x48aebd198e8b4c31d44a5791e4af033ee4a5d580188025e8cc005ab3b5662522c1bc7ad348e2522c22d84527216a6eb908cb2ad972d94b6556c7ad8a1b5cb6354438dae253aa2ecbad28ba250ab03d3cd2f5d58864a3828f05da64f2b33d6c523c95fde3f587f52fed3feebd797aca6970a842ad934aa1eb250c7839853020643d47fd51c39296146c2568255076a470cb33828f2c423e74b59803d057d3f661018fd89e9b0a847a654cf8f5a5b9ac1fd7d930f145e645c90b511493bdebbf9898adeb1fac3fa96f4afef3234bfb4faf9f5e065ca4a566784aa146cb334e1f92960f1403a8e1ea89b623ca26544998d254727d5c5ad1f555176bd7945cac8b5ebcc22544b98ee31aca2599d918fe61e466392772c8a5122b2dc5452cb56ad608484cd32ed5fde63a97f6a9670a84a595a2787ea689a901c53b07d2480abbad7e3129d52bea578769127d52be4a1894d2a3e66dc49f551daf3a5472bbbcbd72721644e46588b5114d5bd66468c751cf5613e3b4984ea387252c12a851b2385482e05494089c3f252c12a851b23e96a7e23283e9020214f422a5aef8a764b5422d59c5a61612444515727a102436a7f0c4ad21023f844a34e799e0e4c5ca1959378a5664daa1dd39d097a228a862d081093a2292a64c76d29913af684d8ebca55b1db49568b492979461685f992712055c7e4a18bad20ba5caaa26d7cf289a5c7ab04d05d2a7151765da9391a0ba59ca7ffcd2d24ce591c663904724e63364a24ce472b125122cdfcb972cad55c69339646af3714dc29889589f4b450465f8cc2aceb5924b3a54b780fe52da9f3c49d33915a4e25f93f6ab170fa483a510fa21e030cb5780412b196a1e6ea8dd31b9a08943a79568a7bb2dbc5b893dd350e53428d6c175008e46b29f5d139172e4ecaa49cc6929254d364a797c12699543e10e80f7093a51460979530a33f1474caf9abf263e657cd5f819b2d7a250ccaf9abf2492467ca2889491e2a0674be0950f127e16c44a28767064e251c3d5995f1e2a4facac598e92d26252c1e199270f164e2484b9a0927cd543e98b9432a33f14744a0945132be6afc8cf819d2a1d467e1fc8941097e4f5c193894b0772509ccaf9abf12823c548cf995f263e6afa8cfd19f1b82371c6fe8fa4a33f4474c5c919f2f81543e4a383f90a76657c9cf82752a1e041495d986ca33f4cfca045929a57661b2c12d82512955146a28995f128a1b7cc0b943e9f1b251436b8f8ca8a35af44a1555798d6440ac6cc4531392115ab38c3172ce138d671a98d8a497492cbd395632279595625f9654a193253499f943eb42b5494d0a4ec5927e16c476294c8ae531274a4d52f7825e128497b5aa389426a8aae0ccbf2b8164be29d992eac1b5834b948947228a25229f2d3e52192555acecd011243a5c6ad7bc0a71f4956c64a6933735c552fe23294beb5971b7c36b8b9724b66b2c4a1905d175a1ba437396c51a8e1ce439b8bd72b62252cd7b894718be5a447c496e733b225045ad8f411bce1514bf691f3127e51447be894d19c24e7c8349159223609d48409929273a252463b8b9f2d560f3c8cf9697176a426cb3984532f3655c2cecc93f35ee251c36f87370e72250cb6294510c2e253478a90a133b200cc9178f06b4fb52f4d3e8b48b5ef6bdc7be893eb5ef1ba43739af72a865a4484f894d129266fc176993cb37f66fc307893eb37f1b7ccdf86e90dce6bdc84f8949129a5a447ff954322ce1b5cb6293911292250ca2e9609230951761de894904e6250c2a283cf1e7a463ca2e90c505d6021ca1d8e792e4e6712c9ec3bd32796bded7b88a3273a66fc4a6894904e61b7c4a185452d8a0f3c1478f3d3342463c86282eb28ba021cce2893f22ce183cd7793911cf25c9ca1d545db342517484d94bf8202114ad7bd1670dbe250c37486e72d8a446c4a0893f0c1e2534a3f93a335ed56c636b96c51d8549b6936894cb37f66fc307893eaf3731dc4a490131a3e5e6cb42901107d235c4ad88c5f18d231fcbec98792c8e094cb3255b19baa375c88b945cb37f1b7c4a199bf0dd21b9cb4886d7172e2f5c82e8bad32522e7c5da96732b625ad4a5f97a7353e2d6c0848e1f1baa482c84d87370e725b14761922f127e252ca288f7d0c2e207c78a939f22b2676413a939d0066114c78385472dea644aa5fcbd70dae1b7c4a1905d175a2e5c56499bf0dd21b9cb489929173e2ed4b3995b12d6a494c93e8de72fda52fc62f8c692f3a5b9c9058e1f1baa5ddc78e8dd724b66b2c93191f31a3e338439b87392d8a351ca579161279a2502a57cb491d864f344a58cad128240fcc3d8e992136492c56f94511efa4e7ca57915904ea252463b939d27ca31fcccb97cf2fb25dd2c94d4bd169224fc7be93a2ab63387c6ea86df0dae2e5c929927d1bce496cd658bd72fda498ca5f8c5f23e61ba437399bf2d225b9c68f920b19c2253484d95b11ae223d41f4851d276e2292ad8cdd52eee375c6a38c692f3a440cad8971b30f2591c295825322bd387e36f86d7172e494c93e8de724b66b2c5eb97ed24c652fc62f91f30dd21b9ccdf96912dce347c9058ce1128641745d696c51a8e387cbbb8f0b29a264a4c578cad0a3a40fc6b89ab5173e2ed4b398c691dee387c36f89430dd21b9ccdf969124163c2cd4f998b16b53bdebce972b2ff56a7e49f9a731efa) (ReplayFast.packedGroup 6 0x44ac71c822b0e9211844ac8f212009382670486151efa520cc1491592d924e74d30912b1c7208ac9b594732895382636b893f27b6243c4a6912525ba43d4cbb8e09234a3cacc0195a30bb64ac431c963d29125abc1dc9090b4b351fc4a359f384d6118c2295ac9928e0ef401f97a335915706790936aa8970f2c1b8510399c2404c5649253169252f4d5693cd1a5a253449f8d47197e250c5d591392206649c6b893f32e462f5c5788f7d35fa5fb456e8f932a7651fcad6894718be60dcb73915918d2347c34e979d33b22d747769707289644dc7ff51038dae25344a1893f0ed22b249298b49297a6ab489c8bab19c2243c9e691251a8e32fcc1393b528ae520c98493f32e462f5c7cd874915e23df4d7e97ed15ba53fc9188f93123a54ecad6947f128e317cc1b96e722b222cc6348d1f273a1a7489a979d33b22d749388eed1c8e5c1c8818cc7250a5f341e782730dde4cb2a41d125064e0ca4c1485ad12924f547ba5a6f82124d6483a95df354241cc265980334de05d40b992cf2906598ad60d5a12dd70ef401f84ad2dd64cfcb60527787d63f32d1bd9c9210268dca1493d6a34f2f0cd4a8bc0b063375c6ea93e49d273a4c74a960c9c9f3a6c74e960cb40337346e793e4b0935dfcce493d712924e747f05a2192960fa47149a20addb253488f80a734d16336c66812f2bb357644a796ed2b7a6124aec99f1129a68045eb93cd169232fc4a7890d0dae22048c596ed2b7a35c4564894718c2393c49f8add3062252463a85ad0b62469c5ae97c5191a5fb4935969720224fcc578995b18d231fcbec9879198e49dc63a8ac932b631a463f97d9197e5fb4b4b9879198e4abc67088811a8e5e14d6095c12afa67ccbb1870534b167ce36b99f312854fce317863332f55bb6aec96eca243252c7db915cb403253cbe197032dda2524aa195bd27e163364a695d9319a253cb7695bd325a4fc2abec6d72afa5212c66d8cd224a2534d00912135896806d00894b129a0ee4aec894f319a151408493f32b7a449449f89490b62475cd0091c8a3af251cc0c91d720ca05d49e79427081e4fbad62d0a11f596806aec894f1102633408493f3129a24fc4a485ad121a52143379a0132466b144a388b907ce5a1c44b5a01abb2253c9f99a01319a253449f89490dae22042d6948527b63c4ccf885452b7a533c86d8947210265cc1de908d31d24c8c138921b24314fceaec96eca2135f3cc3f9448b19b63344a695d912864424d1c93f2a213691c13984cd079e253c8929a39221264b48c65109929e22043fa91093062251ac66d8cd127e25242d8894d128657644a786d7224a5bb487595bd0a8e12fc8809407110216b44a1890d0dae6b1441294850cde592cc0b8f2f287e251c45c99ef112e0f9cc8b540792960ee4bf193db1bc5648e2508295287e648ca0358cd99c2494c49f89490b622d745b298cd355a44e42d68c75279a25344a18f951756450c92f95d9129e1b5c6b88d472f865bb4cf88b49197e69ccbd78bb53102498ccf9894b195e411ca409137205e49ac81f92712392317cb7a8cc719b25e14d6097f718d22f5ca9d5481a8fe251acf9c949290a3c4cc0b94cf128e0ef484690009bc70f9c9e78de2b2df253c36b996f33e567c64a786d733e1440e62f9707220661e2ba0d7cd25314a764a58caf208e4a72c8bc467322d5766aec894d2e8225247549481034269daa40d5d92e822524a40894b30ba37f47dd5481a24a2534ba09481224a57644a6974121de40744a1893f0ed25da44a388b9224a65ec75190b5246163ced5698f333a543be4a4853b064e6acc1e794f704e643bc9cc501dae822524266894d224a4072c8bd39d1fcd5d06aec8197129a5d044a583270a76250cc8b894d2e82252c1dc8e45128e1eb449f83272bb25b1427694cf27b66a44c0b812f23ae01fcca95917a05254941ff934cae8357640cb95d9129a24fc72283270a76250cba083e920515d064a387930f5a22e429d96c50a02680444094cf27b66a44c0b9741025e475c3f59917341e4e148c88dd5257a010424e96c09c8b5764722894d2bb26a8c49f85ad29f539160cb8942a9f71da44a683bd007e5b14c0b93db22d640047e38615052251c485a98531c2a53ec86d4fbba9ee5b52d3bd2d5355e4b8aaf0d5e11e155a1e2339536b0032534c00948cabb35764b439307129a251c4a198010a7a0c9c288803f2f4669daaecd687128e2534193803f077a5764b438947127e253401f83bd224a4c1c9708fbaabb35234aec93371c89423601f83bd25c251c27ddc94d28e256cc7dd51a78fd21facbf354e3af5e3e4c7c78b4929c62d728edd9bb21bd640e4a3803f078a095496589ad2db566164a5831b078a4c1c03f9985267e63da87ad2dd34c2228a915c94d07fe10049155aa3897e6a8ac7ac53b31ea43d2d51c3f93545581eb038bb4a6331b34ab05377b4e65ebab43d68712993f06b8c8fc0aebf5ebc7c98f8f16922d743a7975ea2bb176c4109486ad0f4494c1b83270a765a1c44088b9283e48c41f483271f82107c29d937d08b2041499f958b0862109cb43986d025e4574d009377259e60f2d51c12f3545448615492eaaff34a44be65667acce183c49f5667acce52bcbfc53f9a7f24b52d30d125273a1a74cbb5667acce183c49f566792862534a5787512cce69841f486d72241))) (q (ReplayFast.packedGroup 6 0x1eb4ace8946a6631514084935926065c8c8958461266156769ed96eaa663576c99850dd84e24374b4ccfcd11455c8e9ce88a2b207550c8598ff2aebf0f3c7f55a0387da680a9f9d3f32fc624fa9f9d3f3128660cc49f53f3928624fcafd86d727e624fc4a187692ebe252cc81894d06220ee49e797232d324f949ae80ff0a8e5752b91d7232b3a35c48099047197e2d24a5a94bd17ae6bf48fd9aad22725fb4d468caf207e49c463b8d4726f6252c18883b932060f3c45c9a9711494dee68f8ce1313e391c62f937b298d5d7e4a1894d127e4fcc139890f28ae57ecd7883cf0dae593c1b58f3b23f6338456e96510ed22d24a5a8ac9297a2f5cd7e9aad22725fb4d468c77099a4f346a38cbf2026575479780ff020a40c479f90df27ca59bc38e975f128e317ca9d969718d2404463f97d921de243c36b964f2baa3cbc45c9a4b2baa041407f8273099a575cc869230b497564cabe8e89349543be68f8fff1ae2575cc8690ef27aa14740399adeabaf0fa491951fb928624fcafd894327e647ec4a6893f2bae5c8cace8d71195e640c8238b49296a52f4d56913917ae5fb4d7e93cd197e60d45ae926d34e6317cbd791f32a7640fc9388ce127e632bc1e790472026351c65f926d1fd6317ca248cc719b2562479a94c72a2664b468f5723a2ce5c8aaced3ff1d520f3c13984cd29ee0fa4b64853b1c5248ccc6f8f072b3a59ac22f8dfb1e86155cd1655d7927e47ec4a683b927e60f3c188827312861b5c48795fb230a593ca0995d532620dec1a080ff020a3c2cc6f99ab261147ee9f9827312861b5c4a5890f129a0f3c8fd893f0ed257ecd78964f2b2657541b588231e5e3cec81893091dc61bac8d555fb911e2234afd51fba7e6252c4a683cf121e09cc2668943064e649c1f4853b1c5248cca0e836b2f0e3dd479d8f172c423cbc3d6893f0ed247ec99688ef1232247438a93692656439482257fda026347c63a89491a8e5ff29f9c94327e624fc3b495d6affb56b4c479109207e5ff29f9c93f2fc6250c49f93f3111e2234c3b53f3a7e6252c4a1894928fe251c8238cbf306a2f5c63a9137358e49c46578ac924a62d24a5e9aad22725fb462f96972f9e331c66c93cd16ba69ccbd7953b18d231fcbec8f492f0a35c429d958b07d23db479a8bab1a8e533c86d8ce121024a1483f97cd27062b7477657859a8e3384bc253f3927e5f8c9f95005976a3e4c8ed97aeb5e30c9c19595aea8af2094a2b516fa05a45ba9f9cac924a62d24a5e9aad22724f3449f8949121e31d45d589430dae351c65f8bd72fda4c24b9182250e921d4c7be8ce1230a246448e934127e6347cd7887ad265660d4802913516ba6b1cd79927134e6391cbd7953b311e2b74776924318d658c463f9879198e4a14be6803f25a56bc649f86d7261208944a3803f25a54fceb918f7d21b6420436b894d22ce4c2411294cf32e6251c96881c12f9562966358c7f314952be28e99c2ac931474b245733b0fe5ccac65c7493195440e36b893f220652bc3a8860f23c9440601f83bd049603cc99f9734a20724fcbf19102a09f1c148d59876a2072b249298b49297a6ab49e6894d127e449436b8d47197e440c4a58caf208e413cb2d894918ea16c45ae9a732f5e5b4c9ed9101025a04ac9f98bd715e25fb4d78894718be60dcb7391372d2e347cd63927121ea5f3c447888d198e61dc66c8bad28ba2b7493d9243252231a4d0d97cd2e0d43d6b738d1f27b604241dc90131a8e456487a939d34c25bd48b3822b198e338466c95891c8e544ca638d712d920fa47d151018a8a252c1dc8311279e440498599a930924f22b83cce125093e8ecc8912ab5e30ee4ad09af0a09f2534881894b0772411c65790131592494c5a494bd355a4f34696893f0dae351c65f8943175644e49ed9817209e04b409593f32e462f5c5788f7d35fa5fb46708add1f2654ecad6903f24e23e8c4a38c5f306e5b9c8ac8c692892347c9ce869d2f3a2d7477697072ff665a46b897cd344e67b4d10504fa7b6250c8929101111e22347714fa3ab4200fc7d19852a203252c1dc8311279e5a7484d9231210267249e4942733ea09acaf580752e1641cc019840d25a151f6b4e894b07720c44a3e901902e203ccce49101242a413c73384ab099638da881d013279a2d244a68ac9127e351c65f8ce12206596c4a48c750b6216b45ae97c51c12649c4128d711e564fcc5eb8af12fda6964c1b96e7226e456468f9ac715ba656cc478fff2fee31a4a3f8c5e9c132b245a4893f2206596c4a485b116ba69ccbe285ad18ea151436b93db19c252f49e6894d224a351c65f982733523824096812b27e62f5cd0c8f5715e25fb4c7a86d726121d4c3a498272cb625242d6810928ae3cacc1494ff2d9251fc4a3983722b24cac9ce9a61200a44ac114822b2b8163d65d6945d2b5a623cc7a86151efa459c56e98292462490c94896c9210231acb1899d918fe61e46639275255e562479a9ac9306e5b9c8ac9285273a5f3489599fd316d63d60968109224a1b5c8b592dd0c726984ad18f2b305243d48ac9543128e48a497198f49c13440c2a28109304e4d64cd4893f2cb625242d685b10dae4f6c4a6984935824f244a38087306e3824c1b85450212609c9ac965b129216b489286d70ed2515c795982929fe48c48ac932b2d9222f49ce9a61230e) (q (ReplayFast.packedGroup 6 0x44fa861d0c335264cf273bc94f0aa6145c901530d864e2532821c03f077a183c084894f064e15040cb90a100fe08748219307261a4c2c1ff933731b60314816865122ea39dc89293f89cef253c09690db25aa420473b92d0b0772354bf35ac1a7e62534a8f9ac0b3935a744a393cb2e865d1487c92cf3392202c993908130754cf6add933caec30a44bb056498a3a59247e95ac192866b04737893eb5836b044a19833127d3f1e4a783272b425f04d535ac1969252d4a5e9aad22722eac4a191431f2a497c9f9894f0a7631d44a48d731a8e32fcd60894718be44dc932926b1f8e347c1f490132c8e4084bc898f3311e31a48088c7f2fb233847ff564798ea2eac4a19143169252d47ca925f297a6ab489c9ac118be49944a48947226e49ac656903f1f8e404c68f93f3129e25341938d731a8e2f5cbf696972f9e3384b2397d918fe31a4734d791354d3f1e4a49ac1128e250c45c90db110a220cc3b893eb58325344a186cd302e4fcc4a783270a760ef401f958b095a568449f876927b660bca699ac125a2614c0798fc71e1639a4c3080cf1be603342ab841d085a5c948d897671c3d568e9be97c0a21331d44a4988f22115d8601f84ad04965d82d24c26734914fce9f9965b2b4547ee193832b2585568e49f97e30dae24fcad187512611568e5a494b51f2a4f344a495a3128e1eb489b8c5f127e47ec82393f318ea351c65f8ac9297a6ab4930894d06220ee4b738d1f33e6558c043837f2cc64f3c90f827526022b7481693fd175a52446708f9316ba3dec93297ad2b5a623c634901118fe49c4bec8e4730f2331c5eb97f9250967ce9f995a3128e25243d696e733e61b5c49f93db23f668dc93b939d338a529483f8f0b007265e293bc9492b46251c3d686d7127e4f6c9f999f3346e04ac09691fb129a0ee42a2810924ee4c2c9d0845925de3e8293bc9492b46251c3d686d7127e4f6c9f999f3346e04ac8fd894d22b249dcd0a59f38a8a0424cf999a9273a4c2c8ac4f71882a3dc2d1bda372791568e49f97e328fd440e98893a0b46768ccd4158938ed2624a8fdd1fb2fc624fa8fdc93f336e25244a5893f129a4f345a48cad27e6151436b8ac9297a2b748fd91031e76022404395a32b7a649c411882519c235c49ed98492616223c4408f7d3352427cc9992cf00824c9cc29949f2b4209c47e68b5d128e6a844539a7311664e0cbd79241328561262a281091292436c840984907d64c44c29803333924b449e4841133e65f24d1a58499292612486e9852a20725244a59103104a42e478780331e56436c8409978a17325349f990b921424c4285cc6d7127e47ec9f98545021242e47be92dd2f6942e636b893f1296440c9ed99271ae23384ade91fb15ba25244a68cad27e64374c2490a130a5568e9f9854502121b5cc1395a333524b3c85c888f111a64cc02093db264e614c7e693a126fa3f84c01842125a142e6c13894d27e61b5cac992d721723c1cc29803327b64c9aca1c94b324e35c46708b49296a52f4d569491195a1b5c65f8bd725b64c248b599432fda1d4c3b891352eed61264a490db33522d24a5a8ac9297a6ab4a488bad1f2a49849e68545197e6124b4e9ac127065d144a38c5f1f0660d445c92651ff62d747bd97fcaeef5ddcbfe5103927e25248fd91031efa4fcc2a281090dae4b74bda5103a7e61514084894b304e4d64cd4894d22061b5cac983272d923ea41e883cb266204b40199a6f04ea0d647ec9895264e251c10d992526d644aa998c94d21725b24193810925c64434114933126d6057c7f34fa992962534ac9832727e64b5c36b890f0a8a609ccd4836b243e09c499f8fa9025a00cc9ed9849246e4f24040994701853f6696781732bb64dacb928fd8a17356847e69159128d48de9939ac1259e251c1c694869f534b5c193854506d609c499f8fa925c648da8fdc93f1296243c9f989490dae47ec9ed9301217202240f0922f2bf656f48c290db0e0a4204ae7997ca1731b5c49f894b23f61da44a4963d2b7a4fcc2a290b906d609d4b4c95fb0dae24fc4a591fb27b625244a6890f27e6461486d87052102573c77e90a126213bf649f894b23f6208c4a499271ae233848a18add169252d47ca8ac9297a6ab493093cd27e6440c9818efd11462d74be2939d34e64f5cbd7938324826204931904eb2fb4c4486e8f06a60347ec41193f3220640b4afd876912924e9436b93db121e1514084918521b624643838705210245dca1595dd235619a407c92d1007e251c3d6932b22b222f49ce93f51f864c048e889c332f9573e787812d0066573ca425699a1666a5a827c94b2f8a450cc4086d7121e461448e8769195a32fcc3b98cb1f36413cbbb866f226a5ff28fdc7691292253448793f322061b5cc1395fb230a6bc4ac9870723f640b41e883cb22ee4374998812d30a602248b392d735e24b8c91b8f06a3f74fccac992d71292609ccd491fb010e076c96792151e165a64ad99902ad33022498196991e0e614c0219036a3f74fcc2a28109304e4d64cd48949129a243c36b9af12b260dac90f92d704e24cfc8fd92d70a8a6bc41b58271267e5b2490f82290456077c0eb9473242a3c2c91b985327b65a728fdd903260647ec0969723323665dc7028ddf09fa44c28fdd2d70a8a0dac138933f25c648dca515331a1ba2534b6499a92662) (ReplayFast.packedGroup 6 0x57644a4893f30ee14f4c7b91e903760d9c99c58cd929a6b04cb799f1336a4c1cbd1819712925f9c1de98cd01524cdc99f8fbd3466585ac66d8cd336a6b04cb799f1032e57644a492b3127e5da44a698772fce232c01f83bd10ee042429e891531ee51640dd99e3234250ac79c865d0cbe65ec30b98572d0642d48c28f9b1fe168ce71e9a32b0030da413892e322194e5e4a4887711721eb44529179261622142d699330f9a4e5ac3bdac132de4accbb4894d0d9a6a4cc0b987727b642d4b2090db210222e4cb992d1128e0704be559b5abb26b04cb78949128624fcbb487690bea21dccda893f12861b34aec9ac132de2524bb493db129a1da4b1e803f2f9607047379a9325a242d4b9359b5928e1eb48bc86170b5a45da914c7931172245491499b4b0af0ef44a1900130ae6002a95d03f24e548ae10d98b6b29f653c78351758c4645d2cc2cc69330a317a821c2d3059a47a298cd99127855766aec88812616252c4a69319310a250a98cd5d9110a220cc3b893eb55f0ffcd5755d9929a6b04cf895d912960c6c1dc9307296e093499f55d9abb22534d6099f112960c6c98c894d358265bccf8894b2bb222e418d83b9114a550c1e791e8a633627c4a34fb399663bb4bec8e4f2fa1660e4a5831b0a360fa4aa099832786485438e8fb2b3c314f42668ea906364b5ccf0992307d25e34c4c84fd1d9d57664a4996f358267c4891893f129a57644a39319208666dccc25043927e25244a59ac132de67c44a690433309576698c9ac133e22534aec894912960c6c1dc88b90f5a507c91584eb09f244ac03f842323e948ae4a6951f26336b04cf8894d12864c644a3893f30fa661298cd96f129222e43d688a4abb32534d6099f112960c6caec894726320ee49159ac133e225344a5853d2a554c66aec894712922534d60996f33e2252c18d83b912861b3498c91e7205a24fc3b485f53546247c9f095c723fa633438d8715224e6a0cc17865f291d6a8e4a3894d358267c44a5831b12924c649b8829705224d327a3cb4929794c66cb7931935815766cb7894b1292533c8155319a2ce4c64d0687512bb1449e49f85f528554c364a38c5f261965be4a6996f3582156ccf8596fb2de6b041fc99f0b2df61b4d60894d32de67c415484bf0a7a44ac99992d7083e449abc6cea91bc565be4a69ac132de156ccf8596f929a65bc4a19ac10d9a5e34ce8596f9286252ccb78f47127d65be4a48943358224fccb79ac1129224fc4a6894b07726a8c4a387ad1d62459c30795f5319a0aa4153934d127e250c366891f1dba4162758dac1127e250cd069833319965becb785ad0c2e68327a3dac133e225341dc876905426b0418d95f323d6459cc3e98cd1e8d416649f89431292683430a916710ee17d4a1587690d9a4d7482c8fd523a23ac432d879b219e5224789807533294926d298cb29bc74b54d578f06ac971b4cb2555c78ea2571c4a153e18ed64f829cbc949272e474413a9616b247253c9ff92e333c95e1e5eb951f2a7547ee8fd894ab5836b04bc397e3127d4f9e11599caa453119c44b51a5a34a4a7ad60dac1245264849f3894cacab0f9c2a2826b08c659529f3c12f28666452914d78724525f8c49f4e7b98be251c4a48c75226e39ea914d22935824f9c0979922a7cf2534d6097870dae4f9c4a583b9062224fc4a187691bc555f6785826b21e14f9ebc3890f128e6b0425f89430dae24fcd4995fb27ce1e4c45c957d24926b02abed2c3338e55f43378f2f112e0f9cc8f53e797ae250c8a18bab169252d47ca925f18be3e24bc386d7127e4ab4d5691392fda47cc4a39229121e57ecd7894052c9e4614c198ac90ed234b4d60812f279a32fc68f83e720264f9c24e90751e9a33849c1894918ea44dcb4b901131964924d6058cb9ae2564cad998cb27b63e6c82099c92d8249c46568e472f9e331c66c95892b7252c466a8cc31966694c634953b15ba538a914c94d2452252c188945735820ef44a1893f2f0e1b5c3b48de2a4535e1c49f8943121e515cd608295306604bc36b848d2bf66bc4b27922920ea5672a2bdac1129a515c4a583b906225e1c36b893f12861da46f1c12f27ce4f3c9ed916b2792378c7be95eb35a5515ebc3893f1286515c4879ac1129a15542ac8ce117ae2d24a5a86d7255a6bf4d5691392fda317c8f9894730661da4caf8d711a5a04bc65f8479091a57ecd49991d2b266bc4b278919123a41d4ad9901327ce4e0cc6593db1f364f1c9e49931129231d489b87ad20825a5c80892712d8232b4be78cc719b256248188f352a7631a4d298cb319863354a5895b91a3e4e14cf788cb21c940c6c198ac9279a2b74a7156c1877220b441596792d81648ec91894ca61b31a4d295787929e5e1cd60930d07f214ec8145787b582253c2ad894c9fa344942d88fd0a55b4ab49b6568d8ab62532b95cbab2e554fce40287971f4d6b06d6093f32cb6250a9f9d3f31cde24fabbfc27333ad4fce9f9894f2efe1504d60894d22c653dc13983ff079e3aa4b46508591064212bbfd3f3129e14ecd608273099a250c49f87690d9a0fa4aeb95d52efe4a9c797894d079e0c9ca0e8e7706d65e1c79d90310e3a3eec0ba845f0aae550401c91ad1cc2256410d969d02ae468a7ddd48d1bf63eea933d267243a61e2d49ce891d1661dab75c947007e12b4b75828f077a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c2489595df0e921d4c2308369335e44348b592f11efa3c84a7f932b1fe14e6e994951f129957ee994894d127e3e8cd6095fb2a3d4b5e4a698330aae4ca496b96c9064e04241f4853d26b224fcd6083bd2b425e8c99f91e906ca0f2c1b3939b20e64bc491587510c1e61f48475833a652253419394baa04b2d24a5e557b8ea622f4abd5329927e4ca44a187690d9a58da994c53b129a4ca44a383e92d926b0449f89430bea1da436690250aae60cc73784cd1d5253dc7ba95d71e5e676caa08ead108220f4ca786f10de6521a737c943129a40949298bd70d9a24fc73792ad35fa4ca462f9aad22725fb48f999f1064e6b047d195fb1cd231a4bce99d91ae6156c6a389472026338468f89492ae2250c4a69025127e6b047d195fb3066155c29d83e92d920ee4810821d260e06740d89525017e3c1caa0937caae3694c89b9570ad372354b4d594f87724ffcca750258a7625341939329128e0fa4d60893f128617d43b486cd1f46409476e8f7530ba5e0c79799db1d5a210441e90e323b21bb49844edd929a251c1f49ac11d6a252443b89430ed21b34bb48edd2af2247c30b85ad26ae4d4c7ea55fbabf65422994c93f128639bca3f522baa8248ac9b54ef7899a3bda7d1cfa3128e6bfc4a64fa39f4625344a5893f1d520c6c1dc83e927fe4ca4c91853d25ae4b8c36b92c72f1a637ccf0807533564c22994c93f12963e8c4a19833358217d43b486cd07d22534b6483b9302e4f6cc2e85572652247c27899db26314ca6cf8894d129624fc7d1932912861b343b49ac10bea60ccc0b8add30ba155c9ed8caf169252d45eb8f4735fa0c6c1f491c318be6ab489c97ed23e640fc5649a0b202634b49a58d47279a146c6708d1f1ae63ecc56e94b535fa6ab489c97ed23e640fc5648bab128613348098d47279a25341dc8ce11a3e410c8bd8b5d2e9e5ebca9d8c692f3a5fecc398eec9f6731dc7d98b5d312e65ac4a1983315926b042fa87690d9a252c9ff83e91d525b249e68bd70a360ee4bc8953b245e483ca718f071f42540c5778039330565aea248c6932d631fc65997d93122374c1f48e931c9e4f949b494149f6752d4d5691392fda5a5cd7e91f3207e2eac4a18d2d2e9e5ebca9d944918d265acbfd8c7f1f6561ce9c19093a1264852994c94d1cde250c28d831b07d24ca27d1c94b0a36253418d83e91f4624fcc3e89430c1e1d44cdb98731fad3e8e7d1894d1296506c9bb99f1127e042429e9a0b07d225243d6851b06360ee4d609329254244ec94b82750f36459c30b95df353e5a0c0b1816127b646949e452a18a7a4b5c4a6855b12965b241f483b925421b5c9ed91b3204e0e8c96f933ea3671b5c9ed9ac1129221dc084853d33e20fa44a5851b287a44ac22a824d308209d478891b330a601fca3e5027b3fa409a994d7e3032e3f5a7d1c94d1296506c2ad855726ee24fc3b486cd2d920fa41dc9ac1302e45ac9ed8615254261047d152a1b10a2532cc8c24d30a54dde6578949226e31d4929894d28362f5c4a186cd127e57649569afd24d640fcd5691392fda6b042fa87690ab6351c2ab99f12d920fa4696894b0a360ee4c0b93db22d618548bd937709e2247cc2099db332211628bdd17b11aa4a849948fe1331d4dde5a493cd16ba4ddc8098caf129633844a68d1f1ae65e1c8849985249265aaa0dc94d12960c6ca0d94bb1285506e4a6894b063652ec1f4894b0a366b044a6831b28365b1c49f87690bea47f437793089f173e2cbf455d98e9e4c22cf8dac133e22534aec99b530ee599c4de893f2ed261f430791751f5e25242669aaf2452627c4a35175b58267c44a69877336a5764b33893f137a042429e917512921334d5791e5129a45d44a49ac132de67c4c3b893f2cce6abccda95d92ed226f4b4a83b9272d47964a383bd007e0a3c8f491e5103a556c1f494eea3cb183cc3e9ac12ed2479474498cca2eb66d449f860f358267c4c3b987d2bb25da4084853d0ea24acc43b91e530e616b48ba8f769f5f6b0495987b923c9599ed6099f12cce66d28f2c5e10ea22454d6099f12d063c248f2866f1e723ebac3bc943336a61f449f59b5b5825764cb799f1336a1334c3b894711726004084893f2ed248a4990539791726b04cf89179114a3a2c30b930b272e47a4cbd96051e720b2cd5a8e892ed948a63da9691216a19bc9145801b582250c49f9877128e5764bb486cd336a1334cf89a93216a6004b48866f23560fa479790b6b0036b04cb7894330ee251c49f95d92ed26a4c8bc5877b36a61dcc009aafb5822534cf89aaf25ae4cfac27cf39309d60064a69ac133e266d4c0089bd313d6336aee976d32f63ce4d5a82c725fd4e5ed6099f12616220c44296052bba5db4168997b1e726ad2c00dac1129a67c414797bcb0ef250c3669817129a6b04cf89877137a627ccda5877b36a6b04cf8894d051e5ef2cdadac12bb265bccf88949336a24fcbb49877300257644a499b5127e6b04cb792b32ed267c401f9397319a27f43dc909f2942620cb41964121024f6c21992d0b003251c45c87ad114a50a48bc930b2bbe3c3c30b997b1e726002c66dac132de67c4aec8949256666d449f9769272e25341de98772fce4c1c0cb977d2f4663342ab933922ce4cdc99f997b2c2e38f479c919b2f8e525299cc94d358267c4c6689bd336a4c1cbd183bd032e) (ReplayFast.packedGroup 6 0x4a1e6a39286a29b351c8a65011a02249d2b8dd71b24e940fe81f9274a4e340449385273a02249cab69d71b24e53e4e7c996d2af5f5ebcb695721ae4261e2b99d72119695f66bec8cb4a52b4a54b9957f5afea2512925d24b32c54e4e9c999bea9bb53744a24fd19fa22512838c10120e145968b2973ea15f42bc49f4f2990f23ca27a7cf4f12915d86bb08946a5d3371497455f79d1a57da9c9cf8b272555c69319280b3b35fb49c59280b4e3221433c9a70a097412c78457f1b0761edcbf8550bb24e2204485950aa36312dc18591b0af3b0944b894e69af323bb27c5cf8b34f9675e13983cf33ad5a4e6e98dcf01fe5a4ad49da9325214bde97b8f0aa2736054c1a596392822d74cb1594fb34238a4abe4e6f997e411c9bc59bfa79a66facb1d3cd32c54a7665f929ca09719e4825508f929e423c8c454ab920e2314a55598d81fa6632847ca07230561f6d789930a8bb5f3ca2498311c9e5e64a2e522ba4a652f4d568f932da65fb4a2497cf3526656a978cf931769443613984cd08a54d463b39350abbf2214452539b8f6a2292cefd29b33bd57ee8238eeeb31b03c4cc65893b12624fa9dfda95277d595e5a48f93172e595c82f52fd9b9a250c6ea92fd13165d62d44c0f70a3a54f4d4497789f47183cd2d5267928a183ca6e5441a882499c89753e7898a4f9ac58d8b1128542be3078769215d4ca62528437087a39542368f0aacef250c2a292fcacd3250c78495650cf23ab28d8c45f094646c27e8c7692f656646cc89664a64b418cb9cc4a5340d65066eb99412e715ec64a484cd00920a8c7a95ab1b562250ab40d6812f6165260fc9948b2eb252c188852b32ea4c9478551e39986680473654dd8eae557a926d6c520d56a26d4480f5228e396a933c6e922355dfe1e795a12efd574e9ce95d32b5156ae22989c308a14eae4a08b9724a649f4d3e93b317562e7c5da894316b62d24d3993ab18ee5a5cc568c6918fe56ac93358439be2050aab7c3ed2add3ec6cc48942b5631b8cd5851158a564452a8ecb9727965d0ca8e8fb0b15b2e5cd3e8b9f16b625045a49a73315956aead598432fb154768d395b729f941c60fd9070b4a71eb4c1d57f1b0761ee4bf85843b062393cc215a93b062393cbcc50f79db6421ac52d8a519655a7ead08f06b08b03d42329738aebb348cbae574d9a7e5d329d5d88128ee62047cc93ab227a5e9abaecd2d250634bc6a092511e4a5d74927538f9a464e3ab2bd8ad2cae6114a1c969eae6731d44a4973321ed5bf64a089492dfa24faa8cc5af2a31595e9c898ad97562ed44a19673315a595ad3ed25334f95416a828f0aa92348fca4856e3a7320f3c8f456719e0e59c4b715103a2063c1aba6d5132e994c366568e7aaa0b09aca824f2992363ca2c52d8a526196b1e45f969111494f3e9278f24b3e35fb4c4754e5b066251288fd02d223d55b6a2c956d29c943fe6a390fea85b34fc8834f9f9f3e00cca165361928e1eb49b05a2ba73a11627e2d2b1296d412628e93b6a6e723549b94f6b895a3daaa37d30b07d251ba7fad3cd34cd48969a38f24b0834204a144e9399863a4c7364f8ba79a3e2a96dcf5b203d3eae7ad9052a50331d44a4926b30fe47cab8ecb652e394e3e9c78d32aa27544c940561b9992336a93accc724e9497e6638cda9f2b3e5492f525ba4b6497a930cf9524c1495e92b9260b04f496c93052879ae24a1a928cd7124a1493e6b8924eb58335cc94352d79ae649429a3cd73249d3b167628940b2a7654c4a5595188ca396c71193c2b147213cc515af79b8e6bdab50ce8d2d414f9e2a193e6abb357644a253f3a7e62522956d2ad128945768ae894aa407480c4a754c9a99224fa7f0c49d1fc152dea5b894ab50b6a14ca8593db27a251ac73d8e712894ba619692e8b3ab370ccea55f79d2257daa8cc6132a316926d248948af6b5ed44a15533aa662512d76daed12895a7e7c9969ea3db127c8f654a787da529ac84ce8b32115136a2691089f2752f47c95833b066596cc19893f268e4b5c4a79ac1103e3f2cac998271e62151c446961b2ed225247be8fab213e4b6c49f92d7129e5f8ca3f52db928e6b0448d8917129221dc36b92db261261043a992251fea4122b0dc94935825da484f889d2c3609d47e25347a68e317c4a39a2b007205d4d0099f1195e24fc96b8d71129e33849e78f7d24a64f3463a90130dae347cd608bd72fc6409494b8b49355a2d74d639a732f5e6a4cb698c692fda694ca8e8cb3249a351c097849d29b94f3e49f92d7279e6b02a6ed4dd23c54d1e4a599f1095a0954b325a2ba4a63e544a49a2b128e44dc62f8caf279a6b0449f887718ea67c4809983325ae253c36b8d7119c2347c5eb97e3204a2d24d5692611f1249ac81f934726163df494b8b5d34e65ebcb6997ed1cf66a4c6349a53196649346a3812f113a4b747e88fed04ea5bfa9a3c93f25ae4f3cd605a939efa5f8c8128bd70dae5174d499a5b0df64d1a9e7c94f0dae460437e9308b457252ccf88255095a253496b98333582253c36b83b934564c2c83f831133524f3c7855a2b929625341dc9a2b2cd259dac19dac125ae250c49f894f123e1b5c2fa876923fa253c36b86f30dde46047be9a5aa5af4b5c4a3894d3066156c99496c92cb6252408483e90a7a4d64d608fa3127e5da43d695fb27361b5c40f84fd3082)) (q (ReplayFast.packedGroup 6 0x874958905328b645649d798332af6604c4a05045b00638a4abe99a1306a2504a7b8ea911ca247c139894d079e23bcd7894130a8e27c4c3e9add043a5c847f5989f128e23c44a58ff31eb641149f8894509f213f4bed98032e2e01cc49f8e290ed255f49968f1726d24efc8a55721b02e2512c3ec8e511de247c2a3987d12995f3ec98894cb51f60cc4a24ec58f323b12af9c94d0ab657cc9999a8ea64f00e40c79326a63b087401f931ca9ff251436b8f2b2c263fc4a7f52ada6924ab456f561faf42587ab6bd44d2dae5f3ab0fd83f2c3e5c827c9c94d128a3e4c855894f2b7a60cc4a083111296564c7e5888d2eda24fa7c9c94d064e42aa9aac94111aa4acc9aa55518d9a5542ae6cb49128a60cc5ad9a732b9a69f44a08bd71f2664fc9155a939cda6a4cd4d50ab928e2514c1989412156250c366876730a26a64c4f57e3ab1239a67378e949c9f2eac4a18e6d353660c47278e68b0a325244a290ab12861b344a3983312826144aa188d5129a0a5414b893f2c9a3f1cd5bd303111a527ac28c949128a60cc4a090ab12861d9c3668947129a24fcc289ab7095a5fbc965c947007e0ef4c0b93db22016ade4a286cd2bb142ae4a29833128242ac4a786d7356e42ac4a78947129a0ef4965894522ce5f8c92f95931efa24fabf1c94522ce5f8c4a3803f2156253ca1686d7306625044a683bd129212b449f876d0c1e185430b8f7d27b6489c88b91012f916ade897893eaaf363c4abc57e3a156253cbf1893ea15742ac4a2983312824a5c49f50aba1566ada880c947095a5cd48809156a157251449f86170c2a183cc1989410eda459c29e942d128e25341de92cb0dae243cc938f7d2fc6461c88b82252156687c8f495b1007e534c81695a7129223542d89227095a5fbc89f919925620d0c6f991dd1e163bd476494f52c4e5e7aa74d52b1dde391cac4927f2d726b0493a94e8a85b50b44a2983312824a5c49f542d928a60cc4a0894d128e0a541de9167203e11e4249855b129e1b5c01f893f2bb23e349ed93271c5650b2a74d3471e4958be4a2983316b62d2456e974f269225045eb962e9d2b4f4c65f8e94ac5f2eb4b1752cba59653a44a752cb929a251c4a58945306625049659117111a223cbb6893ea9d3252c28d94e8a1e31514d5090f0b03b389407d981d264d4c6601c99a1072a02f2cf0d7a1279e587c73658df817602f41a283432a8250f292fd5bd2b4d3b7663a9697195a32fc9e991092da6391c9d3958926f23b7492f5439b1e25f3ca1c52c7894a053a822d04512955b864a383bd007e0a3cb70592381ee050abb9c9411292235449f977326a95cb64a088d51e565cb47f35adb928224fc3b696fca01725244a085b1239a402cd6d8ef2aa135514a5f930b333d3ede7db8659222543e6aa190b32001541678c9504a6bb493c8099274b43b1194d0e4ecb9f6e4772d04c93f0b621dd4368871934123b2c2f5935d23c2247487c4ec79d8e3b2c37f542da9a6454aa7ac10129ea11547198142a52b0cb41259582b02303cc23298110285492ec7894492873391c9bc94389d2b3a4c74a925ea87356249d35a6b9e5e574a9d3cd2d2026544a871d7cf21c54dd6c3f9374a04320f465f50f992324fd2937c9410d6249bac09c8cd11a641dc22f9812a3c73cbcd26525f997e32b44a5937924be478c87c4fb59f6a454a912ccad28923a4c81f92249d2732b4a2493d3195a252c9bc925f1d26421acccd09b33314a6eac4929b20416b3e24e80f7359e4e9a871d6071cda438a9cad5453131438eafd90e2a5e369f45ad89411f1e4bc2b17d0052c5d3e4ebd78f9333764e5272cce5934d54e569ca90dea5e34bc4a1c9788ae7f2d6cba7973f1d32492a802d005272a5e2289ed0052ce544b625e912ca2cb6684c4c566daaae6a6cb36578f997e411cbc7561b95ba656a7d2ceef1f4a586a8edcf8f23b5401656e8f81200a24fa8edcadd127e5e9c8ed9164b14332b4c50894aa5332d6c4a08b4925314d4e9a996b4a53340eccaa8ccf19a24f2c94c8867227a4a52b07d60f285962869bc925f2a3a628292bd5cd24ad3f567a09256af1748fc92b55cd9fea48fa9c8d6cb247d650607a8dd31b9e426cca05645ac8a4e44ae6978aa6a760c4d00973ca4ab562492a50ffa782562492c8e4721fd6176ac4937924be5474c2e5357975a250c82e8f949d8b24fc43b8ec4aaf34de487152559e6a4952c3fcc7512925e84c3f51d9a5e259ca810d03b2041438e72395892a2541be8378940a79f555cd4d56d3ada6590cb8d5513ad72544c9e75783b49e218cc3d58a598ea62929e7d28724ea4f3ad36da6d20f9523696a948cac672354b1958a39f6e1af4c51585daaae6a6c6614edd9e2e5d12810d6b9278243fe69e928321fe4082c3fd83f30fe5c82b99d7d930fe5ccacdfd83f1cda66fcafd9224ac0f411cb694f8b9f16581a810d7a5229a3c927c8d14d2f4a3e42883cd3d220d66fe823952ab0f3547c9f5504baaca412abced79d1e15489672395892449495692c928335823c949a3901324e94896b5c951325ae49d49125169a2d249146359254a203251c076842922015106a208944b283373c6e99940b5ef25346e09af69feb494c7fa9a7cad974d248ce96caa1ff350487f51079a82441a928cd3f24a14b5e69f92d6a4eb34fc87f57a59a8e5e92d60cd473581) (q (ReplayFast.packedGroup 6 0x3be674d8f1d1d2e04bc5ad894d15920f9c8098d1f16922f5c69692cb3222426ca688cad0a5e44b4a2d8ef931ee1bec75d8f672f5e17949458af125121d7c772893f220a4a3c7808f63201d5cb609783e71a5a5cb40978b5b129a45545649765093a03dc1f390131a3e08745a48cbf1baa4f2cab1807932625e64c7b97af195a0ee47da572da596644484d852f2e32424475d84892e59548e0a59523097e054cb8a81552a6e672cc02552393e225143b3821d345e03dc8b4849d028a010480788d51136612ca9197192e6e3f0a7dacfef24f24a7cb0dc3d12a815ebe6708c5f296a52f4d56926134e65ebc93297ed23e631d4b4b92711c8e39ec9bc95892d725d349e0903b198639b4b0d93d29f5b1c148508fad1eb14b1610e8947007e12849628e2b1f6a484a965c52b32213e9ed478b5aa7d30f9c9fb98c927d145a64a289f10ece461c8b59169128e3e9c8b48947129a6bb44a289f10ece238c88b90db21024aacbf792cb127d3e9e7d388ed1d82436c88d90810cf25d4c49f99b134993e9e4a289f10ece45aca5595af1efa24fa8b4c94513e21d9c8b598351efa24fa7b7cf6f31ed49169229169314a5fcc5d5507da0fa3cbca1b8fa6aa53629c49f54ab929a52ac4a383bd2a5225044a29a8f11de62d4aa18feb129227c4c0b90f90ab613f427590db0f721edc840893f30ea4c2411296252d1213e48365689a10265cc89f912328b24664b4492d0a0db251cce1973500764bd287cd8b51fd643e44a454abb16a3fac3d68948aa5362d47f589492a5225144f89817077a23944779af1316a550c80f89450ece62d47f5894911de27c42ad89fd0f6e461c86d84ad127e527cba999b12e5d54a63d68946b16b3fac4a488ef316a4c0c49f8941128a1da4c5a88ef1fd625244f895292556436aa94d52928fe251aad1c9592bb6129c909568981e2456ac5ac9f1316a605c4a258b5aa52251ccaf943ea5eb12b4b24552993e22514c0b952900fe27c447888ef25ea247c18a821d316a151cb448941351e568ca948315316a25341dc88b9127e2514a558feb129227c4307906d2a9618a4315904120063f143f255a3929a0ee4a9288b927a2507cad1915f1bd603dc1358e5530c66bba6f5d3d1017e3c2c6f5956704e25f02ad1da8f299638d428095a2ad1362d47f59039129154a6c5a96e7316a54a445c80f7129a08742a3995f287e5a244a58793128a3fac47288f113e20f0c8a8944f232a5ee424e919f25a22504af1999b1d415a26800931f2d1154a6c5a8feb129223bc2a3912332be54a44a58793129a50fc9c489451296464c7f58949123a24644f8880710124104b148761230d4e269c492bd20024c7cb44552991de62d47f5894922460fe4caf9529033a066ccca58b591de23c448f89f10a8e62d44a5831525e64274cc893a3252662e40ce9994a13b62d44a583151fd62524477854712824c0c949819d0336667484e58b5b16a0c547f5894911de151cb3898b511de27c447892f3123e0c542a3999127464a4cc5c819d332959c64a09303252606740cd9994a13b427473c599187d241d4d47807f35ce087407b9ae13322071c1bf94c31c0659c4a60803301896646c9d80f7043a4b3c4529081332264d2c5ad0131a3e2f5c7f58949226e31d447288ef11e2247c65f8d2d123a24644f88cad129a62d499592c9306a2d249b6894116ba5b24a5a9aad351e4f345cb9719043a03dca3f93b333b2317cbf68e7b207e3f042ab8de101023384723927f1e3e0fa4bee908111493c7e848886b21ca3c7cd39964527a63a54736958919865ae493a914d1e4a5e9469e93c120765cc4b9c97089f8332b47f5894911de62d49648b49296a60d49b69aad12826a3c5cb93b317ae676448f8cbf28fe5fb473d903f18be27c447883e90a8e25345ae88e535e2404c68f913718ea34b47e09acd2f222eac9e98e951cda49ec661927f19c22f5cac496b924ea3e4469e93c134e65472c5ac94d0a8e657cc5a89450ece12744a68feb32be252447288f113e2151ca1f9ad5230e08948dd886b0ea63c04d70968901ee69d40cd97b91d9a64a446a942ea3772394477894d35e24344b64849d32be251447889f10a8e46ec78f874935c25c64b4480f72d52066cd0399c134d239fcce551bb9fd623bc4a49041237622644a68feb129223944779af132be3fdca1f919f11e227c49c391e7078661f4d3a91d4a377235445758b5928262d4c36542fa85e050a7d3cfa7237641f2c3ec7cf212225143b3916b1d423c4cba992bb0dea6b8628e9ae09fef23549c38ff6b5ab25143b38feb129227c48c9955325561d2c34a9741a0824d7aa8eccbf20766554a8e97409c5f38bcd6a4feb928a3fac48f9add11ca23bc4a69af1079e61f413989f10a8e52ccc0b93f1313e13e44a388bf2592667cca754e5a9ca54cc4a04feb91de3facaa1943b0a8e23bc4728273129a6bc41e7941313e261f4b908feb05460a74c1997c1303e394c785803907d24eb4b6490452bad607e1f4894d1fd60a8c14e97c1123e23944779af10a8e27c4c3e9721079e09cc22d957d007264b4c0f9045275960ce1f49622a08b0e542ab821d2a824ef4062979500e62504a7b8f069fd7247c47288ef129a6bc42a389f130fa6b74b90989f128e09cc1e7941311e23fac9f88ff31296154c27e84f90aae3d6c4a290451296) (ReplayFast.packedGroup 6 0x459ca3158c9927e63248b39462b19324fcd5d986d12822514ae4894b07ce151c83a89f1127e632403c87691fd208943a58759335a63dc4a387ad117e5d02ae4c9f1127e61b44a089450ed201fc1dc95c91f4e45a44a3969332ea01fc9e882251fd165d6cba91931fd21eb445f82250e9666b4ba051699f4e572403f98f69f4f24fc8b39462ab932514ae4893eb0db25143b389f130da45aabc4d4bd26c65e245cb8fa734e53e567ca926122862e5c93e586db0da45a48968e25043a374c6e7847b090e1254b2c4e25b5da494c8b39169129a247c89699191756087414a8947226e317c1508c7519c22f5ca558cbf1a5a27c42a38e251a3e404c1f380f7093a586c4a58cad30da2d24a5e9aad27d64984bf695712d2e39ec8088e4711aa1254a4d97452e5a4de441195892d725d349e0903b198639b49e9904b351e683c5cb94772a71412ec53893eb0db45a44a6912d052a251c4a2999d1efa24fab0dc94d2eca0f9c03f83b924f23fbcb0d80be9c4b45a44a6912d052a40e44a351d9aac651dc8ec512d929a45a44a2876713e244b47128947077a61b48b3821d094269fc01f91992a8e456ec5b94d322b54ae6a5589f125726424825586d928a1d9c4f8916aa00309c4b284e25928a1d9c4f8916b129a45a48b38e25200250fc1e1986d13e2548c4a28767123a24647f488bf0e961a54826586d9c4a5c3c4a5916913e261b446a972f00725cb44119528ae5f38948b488d5128a03dcc36821d2e1e252c3b3893f0b62185cb979209290a4304b964e25928a459c3b389f11c4a4a2caa3894d077232b41c883bd22d21564896891f043a40e424e976501ee5edc5a490131a3e44dcc118bd7295632fc6968ac92b0e66f401c967b28a2050c5ad8df520b65ebaac3c547123e45a44a683910726561c24e80f7043a0f9cca380b32862050c2408df12af9561e10e849d01ee25143b3958700f2030c9de80410772252c1de83c31e3264c4b28827511aa1eb4c468f691e1a19dcd3685b1127d4ef6249814aa51745a481c849d01ee25342ac894522ce5d941f3928b1fde6734aa093bca51738948b4821d093a03dc4a291670ece252c49f85b10c1e185cc21972d251623b433c88d5092669b4aa455879e16561c75e5843843a00e4c2194589c4b24fc4a286150c2e56fa896d12d207225143b389f1128e38944a3912d01e208748b489450ece27c4a2988ed104a208c49f928f1ece3b8aa29d12d295656d2712c94b1eb32514aa3981728a93d9e82586791ece67dc0c38f58a25b374c6e7894d22d2151c96583e72136252c896962308aa03ec71294530a8e45a41f3912d2c464e746e98dcf2596252cb4989f11046629c49f5453ae5a251cbb083bd28a64cfc74b512da25a25146eb8dd31b9e45a43b389f10a8e4fa48b48dcf1ba66444291909b129a5d94078844f1e4262ac6fc53e9a7d21a34aa9512d84e245a46e78dd33222148c965894b129a5d941f380f1043a25142a3912d1c4a060c9f78df91df25cb44a396e92a221204864512d923e45a4b498b5b33762d24078849d1ba6373c84d83e70876151c89692cb195a404c68f821d304625344a2876717ae52ac65f8d2d13e23d9c0a1814b2aaa4554aa38ac92f5e658424991309e4327c4a919169128a1d9c48e89191e42405495285b1127d3be64f895bd302e4342c11c94d22d225143b3854715e22bbcab1982301a6034449f8ef923e23be410e893f28ce2bc457780d12ac625348b4854730d658e481c894734fe0ef4250803f1e1638ac97080f102664c5caca8f6704e25faac35cef9043a2bbc578893f0cb661acd7994671d3225348b489f1239e3c14793928f33ea57b486f942301e262a491086c71ece1b2c4a3928d3116425c80c8f6310d6465ac54cef9127e67d486f80f1043a519c2d8894d22d2151cc549169129a24fccfa95ed1e3a27c49478af115de0344ab189450ece151c80c928b0cf269949f458a9928e0ef4c54803f33ee3d9c09992e123f238cc71295953455473e49f986b35e625348b4891d12325a8c46791cf1d3a56ecbe89a7f3116410479151cfa2d23be449f95ed21be203c46785b115e225143b394ab13e2127410e90a9128a45acc0b98a70c6264243cb894b3586473a8f8d91107ce5d9484d85231bf2116c9fb826b1e5e64ecd2650199d32425c49f95ed0a8e252c03f83b90622252c5788aef01a2034cc11956307ce406484d837d23e237e48dc59f5927e27c49478af115de03444a69169128a3a7478d999b2fa269fc945894b00fe67d2945d4852e593d9e250803f0285508e958879126753be649f9af30b622bc457780d12ac645a44a28767123a24644f895232d46405446792a50d563cbc9fb5523928a1d64aa9587b90b2216cc3d572dae5a03dc8b483e7043a548c43692bd128a52ac4f8893f11aa1eb48978f7d302e22bcac99719276e6444a6193bc9d2f12042429000ae5b52ac4f892c2aa4725143b389f12a4645ac49f928f0c2a56faa91d4ab13e24b0ca915431893a50c2a91c21d129a45a44a287672956247c4f8854707ce03dc24e97652a8e605ca9189f1128a1d9c8b59169093a03dc1f392b1086e5c647be893eaa47548caa3918722d6253410e913717ae32fc8aa972d1d3a3a5c40290871df201e4c9898f728460104c255423a846030c49f8275328e16c481688d5239d)))) (q (q (ReplayFast.packedGroup 6 0x2504bca8ac91eae4584c0d9167127e33845ad8cad1a3e31dc4a494ab197e251c630925f228a5a5cb2294392faa3e3a7abc94513e24a9c2a3891f30da594c4a0981b22ce24fc6708f57123e0c444a5928735e2243c297986d12920f3c139854701ee0874beb4f578ed22f5c5ad8add233a0c444a5928735e2243c5cb927d121214bc65695bd1a3e31dc4a494ab197e34b448e891916923e049d9938b2fda6a347ab8081257e4fb47e8893ea7db2b24ba793ed05466ae45a48b5b2e9e2e5c8ce927d1f024eccbf68941202609cc46695d3353a5a8c79792072cae430cc595ab9a2b25b8492f99bb2c893d5e48f831112964a1cd78890f043a03dc29792a71a3e2b74c368949295632fc2a394f1038e265c7ab9aed12825ec4d5c95d49eaf0874192894904e63d5c7108e1b1c3a1144b75939d22b13d5e5d58b9717ae467493e8b491f024e2c9d997ed351a08741888cad12960c941948f5732e25ec462f8b5b315a5d3c670985cb2a32524ca89159273a588c8b253ed86520f3c1398f5726226544789969127d965464a399512dc1594e4a497b12ca65752953c93f30da252448f83cf250e09cc4f88547097a0a841f3918f33424a9ca1a943708b66264d2a831106520c94d78894b0a5e243cbb2807935d20e842ac8393128a43a49ae9aab31de02fc4a082252aa54d7673c8e1b29e16ba648f854730da25241e784bd07ce50d4150827308b66954192832935d14fb607788a5043a4edc84088bf08c65f5c9f68e192ba6228abebd3432fad56d64a482732f625c2a92fd86d18ee2524a55891f128e31848a283bd2e36472492f95b4a50f27c4447888d1dc624fac59d44d2af14d0e7019342aebf5d7c4a6581b928a1d9c8b55959a4fa4eccd2b995934cd375e6eb8dd3303662ca941d25925064a1c9ae8f24b44b0facd1259f9b26267e48865a39ace65c6aa49d31120e95c6e68f9697197e5c6a8fdc31123f557264a5824d30495f8e1f3969320ea5f8a86bcadd127e2e5cb2296731f1e4b068d392c0b2ab6554bc790d6afc75024785571ba7a660fcb8d8e472fc64e9ac36c9f130da25148b58769127d61b64a2986d0c1e24fac36d16719c225345eb986d12826a3c5cb8b5d1e8257249b693b32fda4e2c9e6821d169252ac48f8cbf0a8e69ccb2295ad2926459c4a6986d1282572410e888134720ef401f9aa529a66154aa187ad258a5a2486d5855877a087401f94d3354a2204c2a96e701ee67dac2ad2c5114a4204b44985528e168e64a69a3930da57248b3821d295627c44a387ad321201fc1dc99ad2b1a5b9c4a0894d077201fc10e812f25b164264a289f1295661b4ae49167129a251c3d6893f128222e410e894b32125774aef95f728a23c6403c9097270a4d7c95e99aca8a3151ca2854939a3e51fc4a38c5f226e1eb4a4998f1283a151c48f94ab17ae61b44a095c9351e2e5c5ae8f4126da4eccbf6894519c2347c9c593cd169269ccb2295ad28fe317ca498947226e03dc809894d043a32fc696908125a200e40199661025e586cc9c9451326a32b4ba29477127e05e4b6b92710ed23eb49bc8e4717565624bd396b92d6a59b4ba65661b51e03dc10e92d10072347ca3f8c5f31e2524c9e68cbf2cc2524c68f821d172e32fc03990a117565e9cc2e8cad208e5b64b3292711bf60cfc1298e472b3e5cf49ba93a6acc359849e592711c8e4e9cac49379341e5b5c1888cacacc303dc10e92d10072426c019947f18be347cb3093111dee4df476e9853214d5076a0e9a8f28fe317ca4980f72026347c5648ce1279a08745a48b971a5a04bcc9c849d2e525144ba2961b2ac651dc9388cad1c8e5b5c9bc95892d725d349e0903b198639b456e9244a83b5074823807f0772662493893d1335a2eac723935f2f4e4e9c40595892a2e4de4b5a9557307d5076d478cbf195a61745d5965b33163b72d07c0791ba603dc10e9a0f1ba6383ca61941d0a563b72d07d93129120ee476e5375ad6a4dd2c2ed4932dae40fc723985d274d4b1609792c4ab1b251c45c92c31056563296cc94b2dba03dc96c545181ee0874c9c83e7093a5144d0758f1b51e03dc80993cd043a2e5c65f8d2d129632bc823807f33125124c788bab1cde391cbd39589274e5ae41f3849d28a25d3483a973d27825ad49e7978eab93253449f89452b9227c43b494631efa4aac86d55c9ab9232b4c368b5d12826a3c5cb8fd517ae3d0456e96cb27665fb44a2894b31de55c448f8cbf31920ef473d903f127e251ca5c913718be25f4b4983e70a8e41d49c1901318ea33843b49463357618545648f8f27264f4c74a8e6d2b12330c79a91932a3a40ec5d58e412e89632649f986d31925d04c50943f2b422504a049765128a27c43b484bf0ab26aecd01911d261201ccc835a03b40608947f45a03a7a201cc78381053406539c82058a1923e61b44a098c92e8239045d59a012d260f9c2a390752706404c5ae9a8f172e3f545eb8f4115ba5b2c9d997ed128a57244a598ef2ae231d4656893f19c21da465f894718be39eca5c903f28c66aec30a8ac91f1e4e4cc5093d32b1239b479a8cc32a3a464a820d54128b1641e11293d0a8130aa409b94089c83428491d99211c82447495d9408a32734b493f8945128e464ca55891d123227c492c92511fd2641c792874b1196493c82090e5220e4e14aa65741927e) (ReplayFast.packedGroup 6 0x3f4e7858fd33082549ab5ed6bd129a657cc5c5929921622048c254b7a96e4712c5cda8f31726b84c9456bdad7a2512d58dab12bb95af628e96bd1286250436f995f129a43ec1939abf263e25248cf9131205a24fc94785b131262354863503ba0764504a8e59c59b8637141549268b59f0874d675217909645dab6dc9450dbe693e3b3916aa0fb25042d888d52c663f0c83e578391ea44bab5ed6bd1299402e804894eacbb0c94b2e530d88c65504ab65585ab0a253aadbc0f72bcd4bde36f986d2265506609980a928313c0e7978f02aa03031432880baa81302a4a045a7f843a04bc4a39a7f01e25402d3fc94734fe4bdacc0d9812b6d37be6f78df3018943c603c81d11c22380c90f5a8b929209cc1e78f55351643c2808cf411fea4eca938c947129244dc63a8c5f197e5a5c9389011208e4c32b7ec93f12821db44a4940511aa5bf48058f7d115d61eec3d978310be693a8b0d16101ee251c01f9a2f077a251c25699bb16de53448a982512a865b6c4d6921712922354ce25a43b5ce3c1abc1d87b2f0557c6af88e533485476ebaf8948a96f394ca5b50df928e0ef47839471006a44faadbd9ad232144a684088bf2252251ab71d6e312995b964a786df348a5b94af850d7b51e2e5c56e96cb26c64f3486b4f9995ba5b2c9b1919d24fa4ecc49f98811f3256dc86f8add23b54ee6b48935aa1fb250c74890fca6b74d6c99a59a5917e66949dc9521290d4a1e30e8621269d43369ce88d5129258849ca5129851e44a2b7ec94112922354b7e52dba5b64332711c86d2d5d38d671780f51cb53ff64a7986d28d96916d22894eb3b34ecccec5a45b0da691271fc945231724fc5eb918b172e38fc5ad8f4112823ff436f9a7d27665fb49c5807f043a61b42958e352996388c943894d302e606c670928f1efa462485f94d5195e32fc823926d2ebe317c151829d325a52cc8f990ad1a3e62b49254ffd9ffa459cd614ffd9c7e1b7cc0d8940a9ab61b4a6a8ffd33ce6ac4baa821d03f660327f7c49d01e660f47198feea317462c71f89410dbe2234447949f127d462e8c58f9335ba0fa48ac8465273a48ca8c5ce3f128261b436f918b0ece1bf48c34e239c4e388c0e352878a0213d49e14e3f927e087429586df0ed21334d47807f1c7e4a1cd2495bd129a0ee467095b7172e61b4a6581e31756496c7ee930b1c4242fc65791f51c864cfc5eb80f507ce104ccc38409038e347c62f820f1f1248048fe98b1197e411c1e7975f352e52cc5a492e7296a45acaa399c524fa18b4564869b34ae2b74578905f2fda56b49254fddb51e01fc71a84cd01fe3f9a943c4e709ea532ad24d86d23124c2c9eb4e3f84e66a3c07f84cd2c46114c985807f0dbe61b4cb3821d1c6961b6c36894ca8c32504a309a6b2cbd5b7e4a38c61228a5b7c9354ddbb2f203dc6ed93111c7d61b6c368949349264b4d24986d1292247c1e7827313e2151c9438941099a3f74cd091fb2826594472b953f08ca67e2943c93f128a1da44f8963d13e224fc94789450ed22f5cd248add233a61b44a4891f079e4a1c1398c77295632fc696854719c25d7c4a58cad121656bcd7888252f565214a09836b2ca2627c95c982b247a57dc33c894718be4c245a48ac9172e08947c0927d27664e2cbf69a8d3032252413984bd3342463c72b8f0b286a11d424590a92b956066c0c99a1231e426c72b845333f25344b9e81e716b62eacc5693ab2e9e5e9c749903f2d6a5624cf08f352506330c81d97d32531572eae5962ab49369242a3891f30da252413983cf2ca60dac79d92a7127e4a1c4f889450ed257544a0981b0c2a4c248ac8225273a574c79781e71ff23d7c71196231c4e46346fb8dfb0dde07428c6c3eb01f63cbc8ac939d044a25044a483cf04e64c449cc918d353a3774903981d0d165d4cd634f5f8a8e247cc36894904e60f3cb29836b2baa25049539287349225148ac95d303ce4e7449f89f126120894c0d86152ca23d7c2a3891f30da252413983cf2ca60dacaea8941254e4a1cd2491592ba6079c9ce8dc11b8e3d840898f731eba151c48f986d129209cc1e7965306d637ec6fb94ab254e31dcb378c5f17ae2b74aea934916b65e2c7c4939112824a1cd24894522b2574c0f393eb2fda6a3449f89f119c259449f2971b2d2e1da479d8f2f1ff22eacbca8ac91a3e32fca599a951692450c79f9a7322793d767ae918c9ebf3d7c047901b1ec23c4c1f68e131c326b1cb489899218a526a7aed9a11eb95756b378c5f127e25143b48bd70a8e247cc36894904e60f3cb29836b1e765944a0992a71a3e2b748ce928718ee52ac65f9a8f099a5754b2d8b971e5e03fc5d58ff924fa4f947ca8f8924d656d46fb8dfb2a7e52ccd4a8b492d2e3e049f597ecaa7f3f74cd0953eb52b08748a596d9352a252c65694fd19c250e2adac9492baa041407f84cd079e09ccada939934a959be2a3891f30da252413983cf2ca65944b37986d129227c47ab566f9282575407f966eb493151c48f986d129209cc1e796532ca227c44a39621213669244a08f57b036459cc4f5a4992926924cfc56538a8e61b4b298941254e24fc943894913e225143b4981b26123d5c30a94b324be5b44d639a9d2ea619e4bc9525fb0da247c188894b250e6bc44878b9717ae2b748ce927d0a8e594c9a4938b27665fb4d4692a713e2)) (q (ReplayFast.packedGroup 6 0x2514d478941235624fc94b8f7d22b24e74b459779129a6a3cb5e893f128a4d941dc894b12824a5c7be86d72c26251c95e957b324e4564984952130cd5a2e4a48273079e5a2c19383e9351546ae4a693650772252c4878945351e250436b8943303646147be893ea6cb24fc4a489450dae6a3c4a099a526ca46ac4a482732d7a25344a29a8f12825de44a383e91e2a4a5c7be9159273a1b5c984876d1f1a66942289ad91e5e250c7e792f71e760c9c1e7948aa3572514d478941252e3df436b93090eda527cca2853d129a251436b9a8f1282527c78999a5129246acb5e894d128a6a3c4a09779128e0fa436b949f1e263e3494b8f7d22b22334469939d261208943b68f9b0c2a4a3ccd2961312923b3c4a2894929c237946f982731e9d3b3e9ca94d300663b3c7dc829d04de569488951ab864e0f3c139968b2dc54d9627884f326c96b664a4894508a2041c767939529c237946f98f4eb28b6a3c4a0894330da651433c9ad89d9f0894a69803325c60894a6980331f723b3c783511388a2252c7979927222653fc8d588691dc15de610e89452ef25b1436b86df12863de497a98af128a5af4bbc88f50dce1ba484f930312825f0ca3f52f58a3a582c6ea83e925e93de6b5e803b315e25344a2977911ea1b9c374909f2606250436f894311d61b5c47b96c5043a0ef429e81091ef2652496488a307d222949ce9617210214748d8912b2c5a1184cfe93d9233246dcbd192b108425d5c0e498e12cfe62eccbf838506c64702cbfc53d32fe418c885839727c56526c5789452d7a5de447a86e70dd2427c981947f12814f669ec8940b15f25344a4828f128a5de436f89430dce1ba447a86d72d8a0874b5e851d315e6524d7296212ad244a4ccf8f3cb2932514bbc86df12861b5cb62821d28fe4ebcca48940aef32534b5e83bd2ef26a3c7c98941334a6bfc44090d5222e25241e78ff2b5ff5de4d478941129a2514cd283bd35fe14741f4982f2ef2243cc939a8f128266944a696bd1f2644e47b78fe2b05f2524147893f1fe61db41e9982f2efa03dcaa08e5aaef32514bbc947f2c9241ac307893eac5b154cb165649929a2514b5e977928fe147410e83bd2c923e1c95a8ff335c638d4be19625111a223c79684f10aa6155c96e851d2ef251fcb248f87256a38d4b12888f111a3b8c49f52dd928604249ac893f1efa45ac96e99af292a3cecb0c959b2d42397c9c699329e5b14747c392b5357e253271ad6491f0e25341de8949079e3fcab12c94d2d7a0ef4d71821d2c4a5f0c96484ad1c6a3cb27c3d6bd2ef251fc7c397c32e06532c4a44f87929a2514bbc947f302e250c0cb853d0a3a3e1cd4398af0152029c7e994cb2976524c7854fd3929a2514bbc947f302e250c0cb81090a7a14747c39a87315e02a405395771fa6458ca5d54cbad7a25344a2977928fe58f479c98171286065cc5d8f3b021214f428e8f87350e02a4053957722ce532c10e83bd1dee1334b108de30076574445f87b520d23c4c05c96a11e1152ee6e8894d2d7a5de44a2947f302e14744a18197315e00ecb1e8f3931763cec29e80a9014e55dc0849359292a24fc8b39649043a0ef44a494bb0aa6155cc7297c701724b24a5c96a11e5552ee0cb851d357d59264a689452d7a5de4a3f821d2a865c0cb249817073e0e8ca5d8942ac930a4414b83e9295e5f0428e83bd2c4a59246e893d1236255b403980cf019a51c407790831cb639cc8319abeac930fa4a57851d077a5924a4c82ab01de02ec0399470a9972534a659117111a223ca4f893ea997532c4a2977928fe472c9a2893ea3970874d0880ef1e262534b5e83bd334a6b8c95a977928fe1474d7f810523960584a93914708c6426cab6803b1be624fc97f949f117e41a2a93ce5b08b2151cc9454cbb5c2253419399a5256a5de4a3f851d29962534b5e83bd334a407c2789ae3128a5de4a3f9aff2a4e020403f8079127e44bc98490671efa1d643a5906d12924a54ada54cb927e0874a65894d077a6694d71906732e24f44b1295e0a56b25341de8503033a4ad2bbcc941334a0fa4bbc8079281625344a28941077a24fc89790671efa445c7f9906d079e252295ac19b09fa4ad2cd2d167225e24fa94ad295334a5b443e087bd2a42477a94ac3e92d7a2534d7f8945252a64a4d20950b0a8e43344a1529587d225341de94af252941b6b5e894d222e147410e83bd2f8640f4256906caef35de44a0559b83f207fc05f93d11cbe566cd2e57c7aad25f1cc9e5779929a6bfc10e93af2fba065cbbd894330da64a2a05c941043a2534a05977912825af4d70894d3512550c147947112923c4cd5b893eb5132504a0584ad01ee25344a283bd00f265244a19aed302e6b8cc219648aef35decbeedae10a3a4ebca79979732e16526b5e8079281600fc10e80f7095a050c4a6977d0a3a6bfca9383bd032e62bcca4915307d25f74bbc8e5b35120abc22f967b28b65af44a683bd0f8221b43ea9843114a24fc8b39782a8b7516c474983512923f7c1e983cd20a1502eb5e803f043a03dc2568143129a1474d7f9527077a22044859117230a250c0cb968f315e53c4b55808122a6502cb735305a60a5e32a05c7c12815549ec939aff129946164a2986d0dbe4612c20c03932f155b61de956cb20b6b849838f06a52b3e7428e929525fe51e401d99052931) (q (ReplayFast.packedGroup 6 0x253abe1d7c3129d6a9eb5e9aa69da33b444a7502bad7a40aad14da29129d40ceb5e9032b3a35af4ce85035ad7a40d2cf2d6bd33c9664ecc9894eaf675ecc4a750a5a14a253aad9d5b3129d668ecd1894eab7f56fc4a74fd7ad7a3f5ac2dd6bd30b55716ae2894ea9b75af4a6d5861ad7a618270bce17129d3dfeb5e8f7e9f7f5af47df56fbad7a5beaa8fd6bd2a3d6216b5e9884b00f601c4a74eb5ad7a3ad2b80d701129d5adeb5e96b6ae235af4b885039a072253a7becf7d129d53e6a7c894ea90b52144a74de1a8c6253aa3ad475129d52a6a54894ea74b4e944a7539fa73e253a814d6bd2051483eb5e920ea0d341a44a74ff19fe2253a8d5c917129d5de6446894eac9f239c4a75889920a253aa69c909129d48b6374894e9c67208c4a7577b9102253a8bfd6bd22fd5c36447894eb08f1eb446a8fe51fc641ecc239081007e03dc10e814328fe0ef428e970d2ef64edc128893f1c661db4b7c922d1e1601e4a6998892fb9611e4a787ad11aa60d4c23888f111a24fca4f86e926695d6679c876d2eb22502a4ec52b293951ae29d946b33d6593ab5ed6bd17ae5de44a38c5f23561eb46f08c7522c623d4446888f2256417449f8add21fe6adc9e9894116ba59ccd4796cb172e4d8c7718baca1ff43fc89581972d7a458c44788f52ef2251c8d587ad226e39b4656807f127e6adc4a0821d351e5b6287fd0ff195a44ac0cb96bd22c622048098d1f111e223447a8d2d1bc231d4bbc894723561eb489b8c5f128a2f5c670893f15ba6adcaee894116ba0874d4793912d962e5c9c593b324d65fb4b4b8e7b2b865f349d793cd010263fc8959779128e5af48d587ad22c6223c47a9ab71282042444689452bba14f447994b928c6500479597b51e766a02c7fcb492e9e63fcb8f50ffa256065cb5e9163111e23d4bbc894723561eb403f893f356e250410e9a8f2db1570e4a58cad2da63e94ae190fea87b250c3b485ef23f941ce839943d1c7a3924c2993c8a7630874232961d02e241cc71e990530a64ec2ac5c53b2b1544ae8b1888f111a23d44a18ee3127d458e1f49779128e5af48d5983512821eb48b1912b2ef2251cb5e91ab306a25048b181970f5a4e8cb93512ba2564124a0f5727b51e662cb5584632e4d458e4a683272d7a5de44a391ab128a60d44a0851d22c6118c4a186df30da65e47268e492f06471acbcc53b20e55e0ec94943ca2c75de44a396bd235614743d691632ef2251c4a689452d7a46acc1a8941351e1eb49d180f70a3a250c36f986d043a1194b9380792a7a071c28184f51c225e0cc949468af075af48d5978311a24e742329779128e25344a2983512826a3c3d693a301ee14744a186df30da4c1c10e981721b6420445e984132f25f847858033256201e4a6199051f72572471e91851c4611444828f032cf1458e9db88a4ae4f3c2cb939840af075de44a396bd22b13786bbc89472d7a46ac6f08941306a5e0c49f4de187d237848b189429bc30fa46f089412f0237546e8853b1ded3786bbc89472d7a46acc1a9783127d5e06bbc89472d7a46acbc0894d043a0c9c49f89450dbe46acbbc89472d7a3784abb92c9117e41a44478ee2aaef6a3cb5e9ae1129a3aa4abb89450dbe5de44a391ab0f5a01e4266990504de3c548498f0b1dc6610444796ee9bc32534d479ae101ee1474a798de127324fc2bc0c941306a5e0c49f55b58ed224fac7fc9450dbe1da48b551aba3566b844a6894931fe56d44a689452f02250c36f986d2d7a46accd298ff00726bb4a06894b32521d9cb059779128e37341f49ae10a3a252429d83cf04e624fcbc1915932a256a49cc90e129663864a6f55b592824c1c0239399356563fe8d580f72d7a6b8428e821d128a5e044a186df12925de44a3893f31fe2504bc199a530366bb48ac939d2b6a5af44a689452f02250c36f98ff1282606c49f978307d21474c3689491e2a0cb414e826f2b926ac4c94853b079e64c4ca855b5ab6a0fa428e9779128e5af44a28f133422577484d93b720d156d67838033318a426caeb58c5a9866312c7fc94d127e0fa48d59ae112923aa498384cd320a3ee49cc826f30b225344a2978112861da48d580f735c2147410e86df21263c2ca9e84f508a263fcada5781927e46acbc0894b00fe065c10e93aeaf035e0427c96bf1282042429e8f7512915e06b5f89491282253475493072f015afe0cb894d128a1db428e960b2d7e5a14d5f56bfa3563b0ab05d6bd128a461cd65920cad0b25342ab855323561474bbc89472d7a2514bc19159273a0fa44a496850a7a1db40cb82252c165afc4759aeb334a0f3c13990772a824c62b5fd1ab0a3a5de44a396bd129a5e0c8ac939d07d22524b428197044a582cd0099bd1b9a5afc68f853d2a8a404cd4588cd11a6649c82e8b9718ee317c5eb8ce12d162eb492d8f8934622eb41128cad128a0fa48a08d2d032e41745cb8bd735c24ebc982808116b6521c7a0884f10a6379cb1497ed16925a5ca5e978934e65174b39971f2a566784bb18e471f4a4a6ab5fd1ab0a3a5de44a396bd128a5e0c8ac939d07d22524b429a8b324e065c48588b9210a1e4c9cd96bf20120894cd2949f2c16666c78b803901ee61947655a8baef2251cb5e894d22b24e74850832707d26a2abc1c9451efa5e0ab45c9450dbe606c7be9184a3575de44a396bd129a) (ReplayFast.packedGroup 6 0x5544bca9637044a637c49f80390b62629ccee93f31dd63c6475c91d2abe725341f48eb49eff3dfc4a29a8f128257cc4a18767129a156c18d8f9312920fe43d6853b127e6934797903504ea1144243970f1f7e44c281ac945351e2504af989430ece25244a6855b127e693479785b1063640d429d8f930f5a0fe47bf86cd07724ff4a12902d223e3c64b7691eb22ce04c470a847b090e41548b8983d29364fba7dfd02d35b53dfe4a49a8f11aa2502af9da8f1282252446a8949351e25044a6893f0b6225143b695f30ab60c6c7bf8fbf34d240b48bb8f3b07f2671481993332e2214f47c98fed04ea426419e8ec506dd57ce8b395f29ddb3bb49488942a4ff49fc92c9039249e347cb07560992862eb4b04572bb51e54cc4a0573d972e5cf4845972aab9357249d999f12871656693e995934ae469c9028b5d26e62522ae4d38b31da44dc93559ffb3fe2532c6cc26f31b159a63b39668b04340b4c1059ffb3fe57244a5968f296e25041f492f1310a250cba890852eda24faae4d9ff2d1e52dc4a0894b06366b9cd708ec32b9239d478354b79296146c18d83b9351e4c1cd70807f043a52dc07b95c930a651a4b6e81c71e0e38440198e2cad1f2f5cb4792ad128653947a38b49296a6bf4d478b5b247e4facbf68941310e2b24d399143129625143668bab19c2347c9788caf127e4014b3995ad1a5a404c871968f351e250481599ff1296251495689430d9a621caa88225302e4b1c1f485570a365b2418d83b927fe01fc07b97c12a6a5beca3499ab2912384471d8e632651438e4a48c750f5a44dc80b88d52606629cc4790e31dd64f4ccd991d2a6534ca44ac52ada58e67fc4a5831b255a67949ff92e2a55b4ab496399ff25e2252c4a2968f351e25041f489490f5a4c0c49f9ad1b51e25044a4876d252e1854d268ed71e126b44b5b52adad1e6a3c4a08e891d165db449f5551b51e55444a052c792965a3cd478941127e60b4a924e75af2e5492b47d9ff2056155c4a5851b2d920c6c1dc9ae735c23b0cb47807f043a03dcae496c5128651a40e3933f1e0e39d40199525018a5e547318e3b1282576c4ac9853258d40aecff902b12954d264a29443351e4d24956977515bd67fecff894b00fe08747e8894501ee42ec4a683b92b92609412990ad12965b9c71f50ad928666248569a8f2a6a250484599ab22ce44bc49f59abb3562512b73d7792e1a251485d8ee3127d38fe4a599ff129a6094129807f28d2251485d821d25e238fc4a096e7351e6622b73c94b128a42ecb73893f128a1da48b54e3f87722514c1a87672a8e2524c0b948927a238fcba356e7929667fcb73894d043a03dc4a08bd7330e317ccae8f8916ba2514670982504a60ee485d893f22ce252c295807f351e071c5cb8bab0ed2183c9e892531fea5cf4b66995926c662c48d556e7929a252c9788945077222e4bbd939b1fa2087403f99ff2dce1ecc49f900b336e250c8ed8fb11d1a527c4a09a8f26293ec697888b92ef64e6ccff8f091e26572499f59b7adce252c978893f2b66476ab73d6e725e1476eaa187ad23b53f464a5894d2a4a087403f893f1fa266dc4a74fd19fa23ec2cffc94d0622252acd5d9ab33fd4bc64a592f106222532978d987128d515649f8f9335ce087403f8947078a00fc4a2831b267e60eca2a95012a86183ca64902d31b560868b6862522f952de4a5807f0a420c6c1dc94b69ddf2f5cb39580b914e5f9c83d980aa49b064c0d7924d267e5f2a7cbcfdb2b6a45aa82ecd1f1292251c8a28c772dbe31845cb8943175a4174bd38f9727a660fcb698e47274e562477797d930422f5cb5a56e5b0da5b92ca6c94728fe65328d5c94b208e32bc62f8d1f197e62048f9924b17ae59cac44d8892356460aaf8c52b27a202fca61949caba34e7408495d0b37f4e0431380b8a4a301cc05380baa5af0ef44a658c7814e631a7b2da8f1ec962e62ad98b8ac6758cc4a0557b90d655ea956da8f2559493e92792d724a15af609d81391c62454a727c5470a7a47f276ecedd12954b6e96d894ab5276a4c72750e3a1c65af4cdf4e2fac4663642748e2eb413250cd04894eaeb31da4bac501196ba4042d5bdab7129d6516ca286d9129d6516ca2894eb20b6a3cc825005a97a4012ce2d9c5129943f674490fcae035c04af8894e9f473e8c4a25121a2423e4aa0cc2a9283138fe71f894e9f173e2c9784e77864e5af473b515da2ba3e4ab1fc5392d7a58faaf7d5ef129d6056c0a894eb0cf619c7c950cba1963e4ab0fd61f30fd6786cf098a4b0e361c44a74f959f2a4d5a98ec947263a4cea792c60f249963b69d9938b31d949d63d688bf114d51b6c36946c9fd30c9c4a28fdb1fd16b0693f9ac124ea493e9278f249fd3605c4a2546d9efa51b2caecb5d12826a3ccae534796ba2504d478b971e81493e92796bd268d48e64a786e9247164a6c94894ea8c7518c4a75111a222253a8c5d18b129d655e4a2876924ce655c7f456dbadb6253ac36d86d129d53a6b5e94e8adcf5b9c4a755f3ad7a57ca912d6bd24495236b5e948ca4ab5af492a5879ad7a61e296bd6bd25ad6b06b5e9ac0a88351044a758b1b162253a7e8cfd1129d3ca6794894e9f8f5af47e35a83b506253aa67d4cf129d4d36b5e934ca4075af49015acbb596253ad31d6bd34c5639ec73894ea1b343644a750bba176))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0e10e80f700fe3b0c1dc95f12d8a605a9d8da8f33126b841f4851d0a764ec2aaccf75129a6624b649a8f35c20fa428e95592aba4f9490a82072f364ec2cccc03933325ee28e0d989064e25327bada8f043a03dccc4851d00f2071c7018e11344a2534a8f930707d250c44a2853b064e480c7ba933f073a09c41bb4f75864e6a3c10e80f70a3a01e40e38e11041237346ea96cd2a7a5b14c6a94c312866b84a3f89471c4624fc3b48ead1e5e3dd49ac894920c61eb41d983cb238203148f4880d0082453c6ed53258aae5b2499254599d5a3cbc9ac90630766551c05f5a25b51e662428e894d043a03dc29d83272406689403c94c3038e38447019a5106de0e741c88271018a00ccc825a25b51e2534cc4853b35c20c9cd5396c507d214749d8958b2c7e480ca8f89432d92251410e93c91e1641ccc29984100725504c0b9a25127e0e543b4954728b166264a29a8f043a03dccc496c51fb6250cb558f81097e04bc24e83e73276635c6f64f81928a66247ed8bd716926a3c5cb8f811a3e2514cc48ce1217632b4d47947f18be2e5c5a494b524fa49845eb8f891fb6379cbf691f328625b144a1998b2d563b748a094492a56391c9f2965b274e31d49654f8195ba3e04b0452cba596562276eda8f172e52d493e92611f12379cbf691f312862b747c096091db96626d47947f18be2e5c5a494b524fa49845eb8f893312379cbf691f31286662c85d894d2862251c68f94bd2c1251a40979433358951a665694691dbb596c6708edca8d351248a08ce12a56391cb2d93a7129231d4ac4913725974f4c7368fa4b31350c4c3690bf2ef25c34771893ea177251485d9431351e01fc10e9989128661b485f970d2ef23b8c49f5431929a2514d47821d01ee252ccff807f1d86662429583b9317204bc24e950f07ce50c496581c72d8a250c21b94c31c2261b49589469248e5bcc7f497791136228494f97b90c5652b29b7ce2326dd655684093b73082426ad67c12f359d5cce65f89492f9a5ccc66199549f3700fc82b4fed927e25147f68f9312923e6c7bf894b2d1a510cd4789410eda57bcabd93db1d1a0f9c94794970f5a124c24196f9349a51ac83e93271e5e3c649fb557b9efe6a3c4a58fed1f362514b46894128864a3cce38f7d252d61c65eb8f8930e2317a7cdda8f16b625247bf894b1f3648fcbc58bd7128a25047c98c751fca694c46a87ad2af62d2468f88a722b244c4564893f0b621db494b894d2c6669347b28ce125b6185430b8ed7197e3c2469693f31dd661e480995ed1f92474c9fe942523de5fb4ab890cb336618c42ef91e1244a2b74c3d995aa5b76a3c4a08f931efa60d2898cf9312926a3c4a088d522b26054c43894d2a3e250a7cdda8f16b63fd27f6cfed129a0fa475a4fd79a3e404ca745257b51e2d6c92b4fed928a6a3c4a08fed1f2625243d6944326065c34d5b893e9fdb25247c987ad351e25044a488d51fda3dfc4a58fd7292e2514a21894d351e250449f876d129216c47c98f9b22622514a219a8f128224fc3b68f7f129656f4ac98f7d22d544c689892db205a4e1c76c92b10f166b6c77988092bba68247638f130e9e546c8508e78a5b744c481692da9fdb3f5c7f68f7f1296525c4a29443351e250449f876d12923e4c75995bd1c66431c75b85451f365ea476b916b2dfa123c24396132c2218c431b887310f6484483e56fdadfa253a759da8f128a510c4a0893f0eda3acc30a916a9d673dfc4a589451d663a2cc144eb39efe252c4a28eb71d1260a275bc945288624fcd4789410eda57748b550c7927e2524d4789410b6225143b694431286431c7bf894b1c6657748b54fed92926a3c46a89409db36a3c4a08945127e1db44a485b11db23dfc7c9902d270e3fb44028eb71f863acc77495dd1da65ea27ebd9d112994b6ed478941128a24fc3b689490b623dfc7799adb22ce4b6ab95da8f16b65cac5a49a72a6a32514a219a8f1282250cc3693509eff25147bf94431fae57ccaa34fd795923dfc4a29a8f12823f5ca21893f0eda6134b1e911eb09b31d45eb9a8f16b63dfc4a29349309a5244bf6894112923e4ca99999d2c5e623ca21893f225e1854947876d0b622b743d688d5115e22f45a49611306a5e2cab88bad2072347c6709137239a3bcc40399b30f9634b478c8e9927a6404cc4e983f2c0e5f3472397d92bf6562493f978f33be32bcabf94ff129d54ced478f7f128a2504a21970d2ef2527c49f584db51e25047bf8945309a54cc7be893eaa6725147bf9a8f1282554411294430ece2534c0b95332f6661b44a48f93207223547f083b91fae60d485f96032c024dc424a848f1fde684ca13589d97ae6a3c5ad8eed337a66ecc4e4fd792923e4cd47894111aa1eb47eb8f7f128a510c83c916b2a0a3df449f4fd7891a41eaa82c9491efe41e44a29a8f1282510cb1b894d230e0894af7954711aa3e4c81c8fe120fe60d42499a131f261eb4d47894111aa251493c893f270e58cc4069505212d41e64a29a8f12821db449f55f3b51e25044a2876d127d3dfe49f8949351e25047bf89451f260fa4af99a530a36253418d907912863f5cb6287ad2606155c2a999ff07721db4c16928f27b658dcd68803331bd41e64a49a8f12823dfc46a89451f260fa4af99a530a363f8c84090790f5a4c0c4a685570aa667fc1dc87670d9a) (ReplayFast.packedGroup 6 0x459c670821d33fe6044baf93cb00f25f2c62f91f3289254ac7239ac12d7256249bc8cbf0bea59a48ff881d2042619ac14c945252e18547c9861713ce67fca2194971efa60a48c399c722b2651471986f929b24dfc1399a6ab423604403c8b5b129a5f74ca6951f1286087449f9a11252e621c8b397cb2ebe317c6568b49296a2534a8f8bab1f2a2f5c7c48945329a405c63b894319c24a5cc438f470c2a185c5649aad30f255d4bf691f315ba558c9e58b492b9a4762d08c079129a251407b821d0a3a67fcd709a112a7a530cbcb92e501864dbc01992b127f63c1a8ecd1d91fae4f4cd495811b02225348a983b32fba03dc10e851d2d920fa484093b708c2426c01c81432c7e5452c08c94d329a405c453939d1c61454e4a6893f064e454c1e791e8b13703dc10e9081276e626c84d5153928a4b94d5357dd929a03dc10e96c907d2251c7c99761077a51fc01f84ad1282050cbee807922a65b84147818503064bfcc0882e92f35454e4a69761043a3e4c4a3947f12825f7403c803f01ee12b40a183bd329a0fa44a4983b295e454c14b8fc6b29b2534a8f894301ee0874b64894507d2550cca69167345e6534753894d128a459caa1951f12861474cff87ad13f61ecc4a49565216225043b391872f2a1d4c3a486fd0df61bbc8ed9767128625144a087672aca67fc1f496691d5a50448ae8ebf1e5e4484427952110a6393c8fe8eaf2786248c233895b31463c8abb3c53b064e0f3cc98948b23d238c479d8f5b2ece58d49588ec121215e564a6951f12862514ca68ea70f66559428e87ad21622504bca894935c25c7465693ff2a4a690ab8ec94d17ae2d24a5a8b9724fa14743d690b116b669ccb8e98792fda63b4a8f98ad18ee67fca26903f329a25344a2893f0c2a547c5eb851d0f5a42c44a18ea70f6655944a09795159262b463b8b49296a2e5c93e8b5b34e65c74c3c97ed289a27ecaa18bab01ee0874bf7851d329a1eb4858894113f61ecc4a6951f1286251475395651a5a185463b8bd72f2a62b48b39713043a03dc4a496af3086317c9e998591b8650346568b49296a2e5c93e8b5b34e65c74c3c97ed289a6b84aa18bab2d9267fc1f4983129a25e9c193963f1c625b8c25a9767076643ccbce94a0b0b32534a8f8bd70a3a65343d690b11286251475387b32aca2504bca98ad18ee459cb89940d195a2d24a5a8b9724fa2d6cd39971d30f25fb4a26821d01ee2524b57988f31da6b844fd9543175667fc1f4893f293e18547898fb91e0e34b4c2c93fb1df6534462f97a727a65b4c9a994a0afdf2f040e380792fde6784b5a8add2e7d5fbe696894d33fe5284bb38e30b45f251c7c99761077a51fcd17803f095a250497f81432fde1d9cbee8e7100f2454cb5e81832d5a5e5cc5b8e652f3660444a49101127d6046256803f302140fe81f96432a555e76b5a99e09c63252413983cf2bae668484d58319a5a67fc1f4983108c639b4a5097672465610e07b821d129a0ef42568143308638c4bce53539cda4d4cd4d54a199c267fc1f490131f4a562479a9ac10a765ae468f842320ee5282b57c94522ce6314307893eae276b844a6951f12862514ca68ea70f6655943d6894922ce550c07b821d0a3a5b241f48041007e00cc85889412f2a5c4c03c9a11298608441048fb91e0e5abca4493fb04de0ecc95891493096641486983cf231d5c4e3d6894d2a3e1474ca680332162250c4a28ea70f6655944a0803935c2459c1f49713094a04f4cea8949129a372c19893fb048e633c78582072daa5b8c1d99062b3ab3c1cbe099d4ae2700cc01c971321360fa43d689492266389c29d93c2a26714744a683e91e16091cbe0853b241d64168319904a16325241f490b0b3ab3c4ccea920f2d223cbc2a38ebf22656536aa1894d2a3e250c28e894507d265343d687b30f6a2524ab29a4f21622502ca6c0f7043a14744a38f93329a0ef4d17803f095a5b140a1953d2d7a5ab2d27da4f128959a6b348942ab0701fc1e280c4a23303c488c5905af3640a2858d989351e6b842669307043a42c44a68ea9273226f4c82826f2b066164215842330825c2a858ceb512995c2ed4780f72e16424c27790b0b3132534cc4951f12860fa428e943128fe251cd128f7532aa55648e08f1b01fe1194b0e9809256256444a484cd1d526364c8251c1a8622534d479989344a2514aac947f128e21b48e083e90a3a3dd4caa9ae1043a03dcc1087ad33324b449e489470f5a547c4a1886d1e2a3f8498d97f5127d4f26c29958b27916086d47951f12866b8498383e9129213347549399320a09bcc2c893f1e1656d42fa860f30426682ac8c94710da1eb4b9d9591201e3a6c2ee85ed0c463e12aacd559351e66241f4947f128e14747ba9955286268948a08d2d129a547c5d589432d9262e462f8b97169252d493e926117ae3e244a290131a3e4f34a5e978927665fb48f98ce127623b0c656955d1d063a0474290f32ce65124a748e6d279e4f4cb5a8c771fc6658aaaed9891eea4ec4aae93b123823dd4d12894d33125b24d479ae107d214744a2947f128e087407b8dd130825a7401c84a530a6638c78a9a8f043a00e4a8f89432d920fa428e98172d8a1b6c36e920f275e45fcb488e9f2f3602b41d18949235a541cac158e3b1c65e6c814907308c24c92aaed58b1e15638e1d998e30179)) (q (ReplayFast.packedGroup 6 0x631cb62983b12920c9c3b486dd0db664bca79933f1e2a64cc314916cb28f64bc05c994709ca559aac7d77b2b1e4a3c4a19a3d03fa47ec947894303fa021cbbd99ff2b1e68f497e95fd288251944a051fb929247ecb62914aa3f75dec8fd52fd9baa373497e96772eb2478a6e9d6c51baa374c6e689432f2e021c0fe854135524c1aa46c94d1c1a02a4193939b128e01e449f9337318e5b14bdd948c9c1b2534193939b128e3e4c03c803f043a0ef449f9337318e5b14bdd80c51c1a4f2c0759471203e2534193939b128e3e4c03c803f043a0ef449f9337318e5b14bdd80c51c1a4f2c07594712ace14540648e0f018e3804c7b983b12925df46ea8dcd0aae1394831975929ae415c800803f2fe2499ca1089412b4638f4c295001af2e4c1e8d48f2f34994cde8b3860f31ed631e9cd8947007e3e4c10e894d077a24fc03c98c7129a24fcc1d8949064e44bc4a09797325e14ec99b93071d6a4cfc1ce9000b18f03147068e011c1e4f2c075912f12824e6c4a3803f043a25341de893f2f2e1da419398c728e260ec4a480790a765ffc1b782711f725aec8b7592fa7365ffc49f583ba736251c4a68327007e08741de80791baa374cc1d95a722ce64bcd2d992f2736251c7c9894d064e0ef4ad380a922be029c8b3983b051e0f3c10e80791baa3734b62853b28ee4cdcb7d975927960734075852f2fb64cfc9588f15278a5594752934f1e8a20fccb853c59286021c9e2954f2d4e503c312883f108645f2d2dd12f12825e5c3b49a5b348e4d3c9c08625017164be4a68327079e64baa79c21d00f203aca7981d109ca6942c1dd39b128e253414783cf064e3e4cc1d939b128e3e4c4a68ea922be5e5c1e78327043a00fc7a9992b325d3d4ebcb8769128e0a3c1e78327077a01e46ea8dd32b4e459cc9784cd1ea617d489298c1269e20fc41d9381337e425494380b8b07725043b6983b2fce09ccc9792d7273a6a748c78999051e0f3c193803f043a0ef403c8dd51ba6569c8f5916722da536c9a78625275202e2c95d39b2ffd457e6e98dcd35ce14848af824932563ee29e5c1c7133207429cdc94d117267fc9cd893f2796221444198691292694c4a09797275e5b1477153afb0d23fb410e8079275d4e6ebbd958f273668f4cd187ad0f66252480591fb84e60f3c8fd91812ca161a69e58885127e220c985853b117261a449f93cb1106221491996c52046527c9975023b3fe0c9c1e7992f127e17c44108f11279609cc44288832bba1e4c45c96c50336065ca4f902327325f6c4a189410ed2497426699db108e6304d5982e5101a0abc79b8f5b2eb548ce1939aa6b0d361a49ce92331c0e5b1420f920e9c0f527c771979712814f2e9e58e0d1c02383c70397b91fda08748a5899901ee530a9e5c8b9064e24fc9e5894121aa6594ccf89492a86501413983cf325e463c2ab855328ee382c19393cb128243544a483cf325e421445c939b127e67fc3c980871bfe250cc6195652ea243f49ed98172c76210441e9a711c465efa705d7b91c160874c1390d51292421445c939b31865d44d42914b133269c2c13d51f128551de7018e112f714f2e56e919d11724e6c5eb83270a7624fc9e58dd51b9a67fcd4793cd260e5e5c5cb876928ee01e410e927d304e3aac0fe96cd1c0638445d59a572fda5ee44a48c752ae21eb489b9a532246507c5ae8b4926da5d3c67096452e7a623cb0f97a124e63e8c756821d00f234b46e98dcd06ca09c49bc933f1f7249540199a172e653ab61b792b32aca3ab48878f2f266e1142755da8f043a01e48a5899901ee071a7d1ce031c225ee44a487ad064e14ec49f99ff34a20ddc95982712aca4cfc88757b9864e14ec13983cf06ed443ecff87931172388c88797b91f4603141de9704a51f67fcbbd958f34895da6cff957f351e510cac9976912824a3ccf5569b928217d43b487ad2c66693446a8fc30cf25a6c3cd87992bba3aac95b575b843a01e46ea8dd32eb654b46ea8dd30f5a5d6cd0687ef27025bc48c8552da70254b2d38ce8d1d2269c4b3480f9255165c601f821d00f237546e99381337e54b431090909f733ee4c638f06ad4f251c7c981972d4e03acbd1853d2efa087403c803f1ba64b8405d80b932e24cdc06380c9066240a4c82855729ae129c71e919921d239acccb52d7928e4b5cab057ffb3fe4acc4a3821d00f24b5c01f87690bea415c8b39a0d0b5a55943b49636aac33e4c10e8079128e00fcbb080f72bca53c4a6189432d8a0314a9687692ac21d5cbff54db8aae5df4193945f29b65df42ab84e92d014de665f974526f16a160cb9a8522955126a24952aada760fcb6955e581ee0874af294f0a5cb67fc80592c2a9d34f4c736944d29d1482e14b920aaf2f250c0cb854125f95ef64a697bd137a627ab64d6c9128a0fa494b9ae10a3a03dc10e819b2f2e4b949cc9811342237346ea8079298663149db98d5038e02fc019845f04120ecc7dc9904a2df4cfcc6d950122dd58eed73821d33fe03dcd70963b2f2e2514972894d1f3e4e64a9295a52f814a5e94b8945129a459c30798292aa214741f48cad07724ffc98797c10a76483aaa8c94d0a3a0fa429d920f033a066c9cc8f93128a0fa44a6851d252e185430b951f12861b34aa886ef0a76483cbc8994d22f2347c5eb8b49296a4094d7e9aad30f25fb48098d2d0c1e) (q (ReplayFast.packedGroup 6 0x5f0403f83b9128a24fc3b49a6308023ee479d821d1f355e8ec4284012f456b9ece89a8f00fe148418d83bd249a6b9c9eb912311064c2cb2092ed2a3e250c78798c3127d4bb697697c134c56b9ed73821d007e5df496a8dc5015251ec09692eb24d2636cac1893f2232482c8928557205a397c32893371e165334a15824f3202250c79d95a3032e042485e52d5b51e01fc290831b077a087401f977d25aa37240ce80a7237e6a94d7b98db039a560c79d8557205a397c82b9007127e3ce43b49501128650ac08490a32c324494aed84b7235d4b5678392d525d94f5e926807f0a420c6c1de825507d24f5cc9b937123d239742ab8553095a5b0cb59954126d600ecc5e576b80f25792bb8c1ab035202ea9ebd47f129a493405493d7129a5dc44a680a928fe3f1cbe192c8aee32524266828f2ee14f5e84d93d7099a25247e397c325914f5e4a680a9014e4c44a3f93d72ed6518cce18fc72f85518e4a6893f0152029c9889167249a3c2c7e394633352250abb5d3d7129a02a40539311249a2524bb5906101ea03fc6eb94f904de115aa7cc0f5129a2524147893f0152029c988916728fe0ef4d47933f1e2653e4a8f97c11286483cb7d8fe90ed214dc2a9839d22da63aca2f8fdf29d6449405792ff210a4c4aa7cd4f9313d41864a68949051e02a40539311077a49348308f0b073a0e641348efb31d2041422b576b92920a3c05480a72622670c72d906101de0e6477d933ea7af253449f80a9014e4c448b3851d28c6250c0848fe6b13f253414784cd249a67fcb2d894330da605c85f930b04e60f3cc4f93d72ed63e74231825120ea0d548da52c9b312253492692c924c254bc9ce92751fc267a478890d9127d54be964924d2a5e426c9858fe725924984a549989021253744a15261a49a54bc84d92c9261603dccc49a8f172e347c67099ff24a649f49308e3d095a05047f08c5f26c24b849ce8b5d31fa3fd49d992651fce3cbc07f81091e1652744a18bab2e8632b4a8b9363310247cc7779a29127d3bbe65f8eef249538f6926952f21364b24b86930b01ee66244a6843b087a14bc71e894d1e2201cc05399eb31ee251ca5c893e9c7b67a493a939d1c7a63f47f399ff021204144a18f071fb63c3ca429182b1fb151cc3698fd08b138f61238e3d21263c2aa97d2c901ee0874cc48d1f129a00e4970952f2592639ccc4552faa5e4d1cd478b9716ba3fd49d9803902ea373cb86977901ee2534cff9275273a673c09f8bd727165fb449f95dd2972616ccf5900b1286582478895e728020424ad6946930a646bc62f8291049637a4bef59cf927e49d49ce970d2ef25774a5c900b1bc2250ca0099ceaa5f251cbb084ad077a54bc9289852b1cf639c86c893ea5c34b24b869989129a493481e88d5128e3f841de99e91e224b84cf5909f2a314b2610e9989129a493496490db128e420401f83bd33d201cc05392e1298a37bc9069117327948364a692c9128e0ef401f80c521b61a5c6f7893f327a4834ae295431e72250cae888a2a98b49344a699892592436c84099e900e6251c01f80f7043a67fc84d94c5331a42944a1986d217d53164a699892592251c1de90db2102493484d8f0b298a094429797c9301669149ce89430a8a042472559e9928e00fcbb080f7043a614ccf4953121363c2cb3e83ed21bd4836aa39acb24193c96792984f31a5616ecff8fdb30da37847be90be9fd30fa40548fe91df6616a926c94d249a0c9caec939b30be065c4a1893f0ed201e410e80f7279608247088e030a3a4aa4a618dcd1baa63540cd986f1e3214ec1f494772406252499283b30796558490f83772d3609c499f9458abb324fcc379a8f12823fb4aec9296b0df4934cff96c530be6a3c7c98fed0d9a1b4c4a0894d12860c9ca3b986f30c25eec97d852f020e24fc1e780872eda522cc1c93991e2a1e2c40e8fab31b5617e03c985ea49b4934b629442a49b24fccff924d128661b485f8f7d1bc1493649f894d249a24fcbe79ab7128207f49cd80872f9e6a3ccc496ab29724b24cf58f7d31d657f2926c9471f260ef4b55956100f208744a689472ec24cdc926947f225e2502d5bc7ad356e5c34c1a55fdabfa5192be7c9492f9e5b149a4894d2b1e5de4b868f972cb62504a4f893e9f2f4d244a189492f9e5b144a6958f127e3df47cb558f80f267fc85f854730da250caf2852f2e324604ac75349929a4d24bb4893ea69325249a49a8f12825f3cb6299ff326256f4ac98fcb2ef2527c49f5349b51e2d6c9a4923f17ae5b3c92b987133fe525cbe796c518ee25249cd95631e32151c2a293b5347a3cc44a18bab26a24facade8e332e1a60546708ee3302e5cacb0697ed313e2b2456f8f8b24d6317cd1c57cf929267fca2197cf0a8e42fcbbc970d129a0f3c8789a8f1282527c49f57cfa8862524139894d079e5f3cc36958100f20874a78914b1e964d0abe7c9492f9e5c34bbc94431286596c4a0949f127d43c603c821d01ee53c42978f4b230656f48785581b0da67fcac095992b1f56f4c9857cfa88667fc85f986d12865aaca4b9593230256f4be75443a8863f6cb558942a73767fc9cd89471f2601e410e894d127e4cdcac7939b128e3e4c03c894d007e08741de893f266e0c9cc1d8949318e5b14706948d073a374cca38e0d129a52341ce939b128e3e4c03c893f266e) (ReplayFast.packedGroup 6 0x3f6cc2d975f0ed225341dc83112f7a25244a394b920d601fcc3691fd0bd650f4a238f091bc256148b386370c6a3ba477891d132ce425c78d821d32a55ef64a189451fb661b46f08f7d217d3ad64a5894512863f6cc368eb51d175c3485f4eb5928a250c7ed8eb51d163b8a75ac94b128652147e3c94528da3782835c94512863f6c307906aaebf253449f82a12ebe459c6f05409a81225328b6c22522d957ee5eb97eca8135024c8a52c9adc64b22c2dd6e330b54a3eb71928eaed35b8cbb452e5adc64b9291cd6e324716226b719888ab935b8cae456e5adc65b92b86d6e32e195de6b719778b2535b8cc94546dadc651b2888d6e3222140e6b719038ab7f5b8cadf5a83adc66a0a8c5d6e323156916b719a44ae035b8cb8056dbadc65b6aac2d6e32b0961b6b71986ca5875b8c9615579adc655e2a1cd6e328715c6eb71971aaa275b8ca89508fadc6423abaed6e32eb93ca6b718f28b5975b8cd6557c3adc65f0a768d6e31da13ff6b718ffcb3275b8ccc958f9adc663e28c0d6e3230156ceb7195b2ab2f5b8cacb4e17adc6385ac03d6e3300d564eb7195929efb5b8c7be5485adc652126f0d6e31bc151d6b719474a74b5b8c9d2539fadc64e7a8c1d6e3230565b6b71996ca17f5b8c85f5069adc641a2805d6e320153fc6b718ff0b3d75b8ccf5564fadc6593aa4bd6e3292d534eb7194d29fb75b8c7ed522dadc648b2abfd6e32afd38ceb718e32aef75b8cbbd5189a3125b8eb71894c9f4b3e94afd894a9fbf44942d88fdeadc75b8c0548fc71d695b8eb718eb5051e5ef275aceb5351e2504a8f8943128a24fc3b499d12dc6634494b4eb59d6a67444a296e3249a1474d7084cd064e5ec4c308e31053a5f02d70dae112823aa428e951f1286251449f87691d6a67444a383e91a5a5b8c926832704e60f3c29d98612e96066cb64976f0d2e1a349cc861528c26544d4e88a720de3b5cb484eb5864e3aa4ce889451d6a66244a096e3249a6a9c0ce819b2732604275ad9d1128a251ca8f8943117e1eb41f496e333fe0c9c75a9aa724465b143f6935f2b6a1a548c34ea99d5267444a296e3249a3cccaa18e59128a674479995431d52493471896e31e66251cce889451c5e1ed43d99565302e476caa18327079e47a41e1956b33fe1e4c45c939d2c2a5f9475d8ec1112a424272cc941099a38c2b11c45b2c463962717d51f12853cce7998e2f12825b8c26694f71c52575cce889451d522504bd896e3099a0f3c1398327249a396414e97c1354d38be1f48eb49c53133429d82731c5203fc27b8e2e9e6767444a289471d5214ecb7183cf04e60c9c9268f332fce4e7483b96231cb20a7415197c1354d396672c918ea9ef251c4a299d10a764214a7b83e9351e2504ad48f2f127e592cbb654f7b3a26a3c4a0908522b22214bb6893e9d5367444a39a5312825b8c75494f7099a6a3cd7095d72732108cbed56e3adc667444a48fed241e4acc19397dd128e694c5ae8d2d33fe44dc5eb94af2a3e2e5c5a494b524fa4facbf699d924e2698c6568e7b18be32fc5d58c7519c26a9cbc893d31cd239b492a8cc334e640eabeed6e3241e2524ce8947f1282694cbee52b3927e6744cff920f12924acc10e951f128625149268e9f22ce183c30b86152bba42d478990db1172251c1de9aa528e25a249aa4e9faa3e250c4a2876933a267fc907894925663a7c3dc956522d53a7e4a28949241e6744a8f89430ed267fc959916b0db61b7474f56e39292674449f920f2a3e250cb7189452246220cb2095dd2abe630c74389fd0d2a433aa57c93f33a2483ca57951f128625247fa8b5d11aa5b8aa57cb492979483e1f4851d241e67447f68945295e31d44a48947226e2f5ca8f8bab15ba46747ca8c5f1f1249acb628943127e1da48098d2d1a3e2e5cd318ce12a8e2b247cc8fed18ea25244a3913717ae547c5d58add233a3e5462f8f8924d667443d6893f202634b468f894334c632b45cb894519c267fc8a088772ee66624ac58fe532b22d74bf68e769f3332fc7cc951f1286251449f87692d8a67447f694af2a8e2b24193974b18ea25244a3913717ae2eac56e919d1f2a317c7c4926b0f5a404c6968d1f34c632b45cb8ce133fe4b7c7f2874b246a644c4a08b5d2022234486b97ed22693e66bc8998916b658cc7cc9224a41f14ec9075135a26a53a273bd0d729d152bea8f8943128a24fc3b483e9295e0ef4b62851d064e39dc7e3974b2c7e58dc01a82252a8e4c34bb88e5aadc7251489196412fce220c3dc98c2a5bf25143ac9186b4c70fa449f894533a2698c0ce83b906364b7c0cd96e31fda6794be096c50a4262144a19115128e1eb4b82860f0c2e18548bc8ec3049a5872b82c9450ed245aa96fd9e51d6a698c1d192df2f81679688a807f0a422514ce8831b077202a4cf289432e0a0fa449f80332cea626cc5f974aaceb00cc49f970507d267944a180a9222a14844a299d1249a67fc1dc9675210242240198945127e02a403f831b077262fcba55089b3124224b1990af2e75626e78b893f0ed2251c3d6924d33fe6624844963310da42bcb7c989b21cd5d2ecfd9aa6ae0b44544a399d133fe1e4c45c99e5128602a43d683b900664224b82974b0c3e557acf2c31b032e679288ad115128a5e8cd73894133a2694ca2a97a304924ba2bd1d7a312860a4414b934d0746)))) (q (q (ReplayFast.packedGroup 6 0x59542a29a5f32425bfca9b910328120d7c1b495412fc6422c9dd4ebd9d6a12fc1f38ebd31ae3c2aa1fcfed2b6d529e7f695b71295634e75a894d128a67fc850893f0eda634cad094a7129a3ad42499a5f287d529ea53969f1cf23c3cadfd90f2b7d634e75a894d128a24fc3b6854521420a541de83e709364c74c699a5f287e120c2499a1d294e5a7c01a821d2e695da65cb8fedafe63fb2b2dd7f318e967fe4a497f3928a3ad44a697f333fe09cc2a283cf2cb6250449f876d249a5da4b10909b2ade3e4cd26939d22b24c2cb86954508aa41dc7858f2f0b563c748fb99eb290a428491c939927be3f7c7289802b49b253475a8ce11f26151413997f3249a588484d956f349a31dcbb48cbf2cb667fc1e78b5b297e56ac9ca9745334e4f94785930b07d632b479e99d718be3c3c151918f15ba395cb6599b92d625e2c0ec81e72b7a2f045d694912b2649945cb9a3126c66204b4b94391a3e42149724f939d6a151413997f3249a588484d956f129a3ad4670965b16b63e4c5cb8f41128e56841479145077a693463b96df18c25da4bf98941249a24fc13985452efe63ec01a94792b7a3e74cdd95452a1242045eb946d24a646f46f39a6708265c6aab7d56f1d695c6ebf696092e35693675a894d2fe64934b10909b2ed2596c4a0893f0eda09cc2a285b111aa693483b907b1e5e0fac1f695430f5a42ccad599d7059251e2b10ceb5129a5fccb2d8941127e1db4b1090690072574cc1a88d52df23f847be818f22da648aae9c94d1d6a5884bb497f32cb625041398545079e574c75a894d18ee66f4b2d8b5b20d22d24a5a9a672c42680478b9769197e5fcc4a0924d127e4c2cbbd970d2ef23df468f976d172e56dc8508cad1eaa4e746708b5b247e25043b699ff17ae5b6c8979609201657242d590f6aba745649ce95d33342041cc0750699d6a2534b1097f32cb6250449f876d117e41a481e970d321e4ee281eceb5129a5884bf988bf2cb6250481e8273079e52ccccf99a09eab3ad44a682730a8a0f3c7aa93992c4541de75a8545128241dc22a57699d6a253467097f3127e5da45cb99ff2afe478ca378bad2cb62d6cb62860f15923fd49b18f411bce6b2cafd92c321420fb49cc930b043a45044a0924d15ba5c642d8862f353a31dc57891591f1e31848b096972dc64172b8cceb5129a5fcc49f976923c64c2ccff957f2d8a6b2cb8c95e5010242fc426884710924604a6998890c2a42849888f0f2b6e596c4a08f29249a1db4139854528c250ac83894171dce5b848ac939f119a1a649bf8ff127ea3b7caff8f0cad8b24fcb2d8941225e253475a97f32142478c9888f0f07da0fac99f99ff2afe51bc92685452d8a402cad38eb5129a5fcc49f90a107da4e64985965b12821db4cff9159273e6a744229216ab4f251cb7083bd2b4e07ec08083612351478e4a68eb52fe624fcbb495b72142596c4a0924d0eda09cc2a295452dc2478caa19399020e4a8cae9943b1efa48b48b551e3929a3ad4bf9893f2cb6250492685452a8a5b841e782730eda478c9ce91591efa5da4adb912f245b25048ac8f7d2ef25c3479499ff2afe1db4916964f2016385cb4893350b566af445988bd0f9e1f4c76d8fb720a5478eb1191e32b55611675a9a01308a4f92b2ed65d1299596eb2d8eb4b21f48b4c87546da8da5b6a83bd0772ded56deadb8eb4b51f3ad4d47976b359d5a7e75a90a12d3d52fe75a854504e652fac1fd9ff307e5b4c7368e471f4a5624a894e919d223a3cbbc911a9d133a247469806a1db43b484394389d6b250c4a28eb51fb624fc3b495469d6b250c4a28eb520fe2d6c9478b5d129a4f344a4998922ce40e4d3f51679286251483f8b5d1fb6459cc0d5a7f928e69fc03c98f6b3132d6c75a9988a79b3ad44a1894520fe2d6c9478b5b1d6a2d744a289431fb64f344a59ac322ce606a947d28f33114f369e69988b0db087424e9922a0ff41fc49f8943128a1da47ed986d211e56f47199929129601fc4a68e8b1d6a47b41dc8caf17ae2d24a5a8ac9297a6ab49f597ed17563e549319a73315a56b45cb8ce1208e2b74c0b8f5922d66b0c93c894718be185c760894918ea44241e8944927a665b489b9a452dca39b4b80835d27ba3e94bc797a72d6a5624be68f35253a4e3cbae56b5ad6a4b047765929928a250c7ed986d325241fa9e6d86d128a3f6cc9458ad972e3ad45a494bd17ae62b49e69644a0ff3a2c1f38e3301ee127410e8945129a250c7ed981720fe25144a18eb533122504b6d893f1fb661b47be90bea0ff252c1dc907f00fe57c2745c94330da25147ed99ff1d1642fcbbc8ee3127d38ce4a289431fb661b4d4789410ece38cc4a289431fda525c4a59a8f12821d9c7ed9a99358538cecff916b217e3df449f5497928a250cd478941127e525c719906b2ed9525ea4b8fdb30da460a835cfdb30da3a2a75ac93f12863ad483597bd266e251c03f89451bc2185430b9167129a0ee4c2d87691fb661b4a3a852b1f8e67ac10e995725be22fc3a595bd217e69149e899ad2d4a4b348e28eff205a4ac47078e531e16462c4a487ad274a4d9a99bc945128637844a68eb500fe4cdabded7bd2392250c4a28fdb30b63ad4baf8769129a0ee41888949128e5ef403f986d23fa17ac900943d0cea425cad992cd043a1eb445f92b1330150f675a8943128a) (q (ReplayFast.packedGroup 5 0x4d648458079010e3c94230954127760e0ca3992f90432376406152bb929a3ad48508f4124764aec9f397651cf203dc097950f093a5972b7fc94533fe3d04b7f9a25127e1db4a5c95beacbb0fc4b2e983d21166a3c0bb8523259d3d0649f8f41169252f44a299ff1d6a25347a096ff214257a4c8c931d1cf23c640438dc529461eb44a096331f86500aa5ed4bd1fda3ad4a5397f319c2596cbb4894533fe2d6c7ea97ed1e822d244a088d52dfe58cc2d8965f20e253f4a5a957117ae56dc65690131a5a32fc68f8e912af25134b048fdb2c9a3b8abf6cf4116922f5ca5a97ec9e835da45ad8f411ea22f5cd3e9a7a9ea32f5cbf989451d6a529ccff965b19c23fb4bb48b5b1faa250446a96ff197e347c7a8928129da634c8068c612d2e24fcb1985b10eda597c937994121da56dc65654ed928e24fccff894512822354a769779297216c43b68f7d2016597c3468746a59f3ad40b992cf2bb6021ca39943ea96b5da4a5a927d34fa4ecaa1fc0c927755bfea5389452ed25fcccff8ce12cb65bfc8098d2d287e32b45eb957f1a3e4b244a08b5b34fa3d049d999d92fda44dcbf9894d2ed2596ca538ce1128a67fc5eb96ff25922d6c7a0924d34fa4eccbf6894111aa3f84cec99931d22404c696943f195a55fc68f83bd007e3f8c63096971ffa529ccff9769128a5bfc9649a7d12822f5cabf91112c1251b449f5111a94e5fccbb499ff2cb6338475a894501ee5bfc964894111aa3f84888930b17ae2d6c7a0924d34fa4eccbf68fe318c25a5ccec90131a5a50fc656957f1a3e4f4cc1f854534024f94c228f6b03066874d50852f0a46149cab98e7d06d2565cc854ffda6063ff488b87b92c1244fc80598f927a66224a69983f26823234c2287630d7e1fa49045137928e317c89b9697307e4f4c4a2976917ae5824a36893e9fc72534cff8945294e5bfc964894111aa3f84748943f2afe3f8cc1a8e89308e57e443688b3117a4c2cd11900b0bb2551cca58ed0adff67fc75a894d128a5bfca9b89412bd2127407b821d11aa4284c8c931733fe2534c8c8f152ec21eb4cce970d321e24fa98bd3171e0e50640199125029e1ad4b2f893eb21f25143b6990f26b5646675a894d32321514d2f90a12bd20f9c24e80f7043a5d9473c965d04e20c94d5090d11e1600e4a4d986d092668140c49a6907a24daaa9bd4a733fe2514bf996ff2a6e2504065893f10ee532430a876d0b6245cc78c957f11aa3df476a884d231154de4a68eb5128a67fcbf98f192dfe2504a9b835706ba2354d2f893f2d4a21dc2d8876d21663bcaa9bceb503fa021c9dd56ff929a3ad4bb2923b07ce042425f90a127ce) (ReplayFast.packedGroup 3 0x5deebbd8f409d6b0f9c75a9921335267fc4a28eb5324237546e88545213609acccb8455273a3cbcbd4893eb2436484c698f4133fe40e44a058d3b2422504c698946b2433ad4c908eb50a8a3ad44a699152812422c91d933f129a3d0475a8fed127e5f8c08484bf07ce01e47b88fe7083e420cc6e99fa9e83253475a89451e825bfc4a383bd28fe151408495a125925d949f3849b2d26697c1f3950d2812645449f95411d7a00d403c8f2501814b26cff894525923d02b7fd9ff128a3d0496499ff129a251475a96ff0f5a3d04850976527ce4aec45f99212d26697ca1485450212595449f83e7223a5024c8a8f0b1fce))) (q (ReplayFast.packedGroup 2 0x58f48ad80f1043a5f0c8ab99fea2b708748ad894c9d6b3ad47a09a8333fd4c0eb71894128fe251a748ceb51d2267fabbdceb52ef64c0ccff56e39d6a3d04cff96e3299d694e75a99ff34a63d02cb9d9731e8151febe1947ea16742cccff59a98f7267fabe1ceb51e825f0ccff500ba0162512c90c76d1289) (q (ReplayFast.packedGroup 1 0x51fc4a3530392824c0cbbd8e913352402c89799cd128944be897893ea6074c0cd29977b1d6a3a444a39543216666a48409973233244fc805893f3242) (ReplayFast.packedGroup 0 0x16e32606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000040000000000000000a0008000000420200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000040000000000000000a0008000000420200060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000040000000000000000a0008000000420200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 58, 87, 101, 103, 170, 218, 230, 235, 250] 0x4000840040000000000040000000000000000a0008000000420200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
