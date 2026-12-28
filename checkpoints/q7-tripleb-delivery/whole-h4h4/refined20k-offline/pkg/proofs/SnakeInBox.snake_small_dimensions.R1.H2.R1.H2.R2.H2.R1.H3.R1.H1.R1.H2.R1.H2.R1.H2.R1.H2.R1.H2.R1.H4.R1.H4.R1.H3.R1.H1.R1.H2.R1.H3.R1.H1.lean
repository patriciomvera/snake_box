import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x5602c)) (.fork (leaf 0x1ea1d439835) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf95eb25a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x11e80c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13c8c8)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023c440871)) (.fork (leaf 0x19e2bc4888f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10fe18268)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12681c)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x142e7e4fa)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1318b2)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd0d9a244)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13866927e)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xb0d5a2b2)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11be3026e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xe9dcc252)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1468dc)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18620c21803)) (.fork (leaf 0x1021e42c839) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x120810)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13365f27c)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x114e22442)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe3dc024e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x148e8a512)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xea1cc1a833)) (.fork (leaf 0x11e23445883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10a60d418)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xd7da8248)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13de74282)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb8d6a236)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13a844)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf15db256)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x155ea4290)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x610a212422843084)) (.fork (leaf 0xee1cc33857) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xfc5f13e0)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11f80e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12f65727a)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3544e895)) (.fork (leaf 0x13625449883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x111e1c436)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xe05b9370)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x146685286)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xde19c17827)) (.fork (leaf 0x14624c41803) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10760740c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xd45a1246)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13ae6e4da)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb4d62234)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11fe38270)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xeddd4254)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1478de)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x121892)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13f84e)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba36c668cb)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xc214426849) (leaf 0x117e2826c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe6dc6250)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14be9051e)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2744888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10d613266)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdbdb024a)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x140e7a284)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbdd742e6)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13b846)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf55e3258)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x159eac292)) (leaf 0x2023f4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 44 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x6a054)) (.fork (leaf 0xf21dc39857) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc357f2fc)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d653278)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1a224446889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110e1a432)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdf5b736c)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x144e82502)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x106605262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd259d338)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x139e6c280)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb2d5e2ba)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11de34270)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x14fe9828c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19222424809)) (.fork (leaf 0xfa1ec3585b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x130830)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xcad8e240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13466127c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da394668c5)) (.fork (leaf 0x1aa2744c895) (leaf 0x2bd))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1368bc)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1288a0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x149e8c516)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x20230440841)) (.fork (leaf 0x13a2444688b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1338b6)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f677282)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbbd702de)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x125643484)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12c8a8)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x157ea8290)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xee19c2b837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xfe5f525e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc758723e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13165b27a)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394568a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x113e2043e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xe25bd24e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x147e88288)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1622b41882d)) (.fork (leaf 0x15224444809) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x10960b414)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd5da4346)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13be704de)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xb6d66234)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x121e3c272)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x12b826)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x153ea028e)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13a2540e815)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xced96242)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13766727e)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b8d3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1378be)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe7dc838e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14ce92522)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2744680d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10e615266)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xdcdb224a)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x141e7c4f6)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbfd782ee)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12964b276)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf75e725a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x15b6af292)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 4 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 48 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x6604c)) (.fork (leaf 0xfa1d42a835) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12e8ac)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xc2d7e23c)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c651278)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023f44087d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb214424809) (leaf 0x110619430)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdedb624c)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x144681286)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x105e04262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd1d9c244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x140850)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xb1d5c2b6)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x138840)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xeadce252)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1322240c809)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xffdf83ee)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc9d8c240)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x133e6027c)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1aa25449815) (leaf 0x2b9))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x115623444)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe45c124e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x14968b514)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xf61cc1d833)) (.fork (leaf 0x15626c45883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e675282)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb9d6c236)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x124e42274)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf25dd256)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x156ea6290)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x640a813024043084)) (.fork (leaf 0xee1cc2b837) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xfcdf23e2)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc658523e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13065927a)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x13625c49883) (leaf 0x15787e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xe0dba372)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x144858)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x18628c41803) (leaf 0x150870))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x108e0a264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd55a3246)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b66f4dc)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb5d64234)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1398c2)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xee5d53a8)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x7a0d40e815)) (.fork (leaf 0xf61cc3585b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x102dfe3fa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xcdd94242)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x136e6627e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac678cb)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x118e2a26c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe75c738c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14c691520)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbe16c2b853)) (.fork (leaf 0x19a2b44888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10de14266)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xdc5b124a)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14167b4f4)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11d88a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x128649276)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12d82a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15a6ad292)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x79072)) (.fork (leaf 0xf21dc2b837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xfbdf025c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc4581300)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13d84a)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3345688d)) (.fork (leaf 0x340580a012223846010) (leaf 0x15687c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11161b434)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x145e84286)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x7a0d416825)) (.fork (leaf 0x14622c41803) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x106e0640a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x123816)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a66d4d8)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11a804)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11ee36270)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xecdd2254)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x10416f) (leaf 0x150e9a28c)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xba1340e80d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x101dfc260)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xcbd9031e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x134e6227c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x63e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11762726c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe65c5250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14b68f28a)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2744688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x10ce12266)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12589a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x142854)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xbcd722e2)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x126645274)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xf45e1258)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1498e2)) (leaf 0x2023e47b8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12620c09803)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xfedf63ea)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc7d8830e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e8cc)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1aa2644a893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x114621440)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe2dbe37a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x148689510)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x720dc1a833)) (.fork (leaf 0x19226444809) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x109e0c416)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x124818)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1418d2)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb7d68236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x122e3e272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x148860)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x102a03) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x103e003fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x122814)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x137e6827e)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da3ac728e3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11ae2e26e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1298a2)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x14d693524)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xee1cc33863)) (.fork (leaf 0x19a2b44680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x134838)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xdd5b324a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14267d4f8)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xc0d7a2f2)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12a64d276)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x15ceb2294)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 49 3 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5b036)) (.fork (leaf 0xf21d42a835) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12e82c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x11e88c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12be50278)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023e440879)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15587a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x110619268)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12689c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1438d6)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x105603262)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd159b244)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1386694d0)) (leaf 0x1be36c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb155b2b4)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11c63126e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xea5cd252)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x14ee9628c)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 45 3 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12222408809)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14c868))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xffdf825e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x120890)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13365f4bc)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11562326a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe3dc037e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x14968b288)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13623445883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ae0e264)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13de744e6)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xb956b236)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x13a8c4)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf1ddc256)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1566a5290)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 40 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2402803004003004)) (.fork (leaf 0xee1cc33837) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xfcdf225c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x11f88e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12fe5827a)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc4c897)) (.fork (leaf 0x16625449883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe0dba24c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x146685508)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xee19c1b827)) (.fork (leaf 0x18624c41803) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1328b4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd4da2246)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13b66f280)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb5563234)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x139842)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee5d5254)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x15269d28e)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 36 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 46 3 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x420740c815)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x102dfe260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13666527e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be36c678cb)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11862926c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe6dc638a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14c69128a)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xea1cc2a853)) (.fork (leaf 0x19a2744888d) (leaf 0x153876))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10d613424)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xdbdb035e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14167b284)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11d80a)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13b8c6)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf5de4258)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x159eac556)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 48 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x73066)) (.fork (leaf 0xf21dc33857) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12de54278)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1a22c448889) (leaf 0x185703604))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11161b268)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdfdb824c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x145683286)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1422741081d)) (.fork (leaf 0x12622c41803) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x106e06262)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd2d9e33a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a66d280)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb355f2bc)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e635270)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x12a8a4)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x10116f) (leaf 0x15069928c)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1308b0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xcb58f240)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1346614c0)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2bf))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x116e2626c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe5dc4250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x14585a)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xba15426845)) (.fork (leaf 0x15a2744688b) (leaf 0x152874))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10c611266)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13f6774ec)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbc5712e0)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x125e44274)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf3de0258)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x149862)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11620c05803)) (.fork (leaf 0x1ee1dc33857) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xfedf625e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc758730c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13e84c)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x13a2644a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe2dbe24e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x148689288)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1622bc1882f)) (.fork (leaf 0x15226444809) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x109e0c264)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd65a5348)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x141852)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x11b806)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12263d272)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1546a128e)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xea1541a815)) (.fork (leaf 0xf61ac2d83b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcf597242)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1376674cc)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11a62d26e)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x129822)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14d69328a)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x20238440861)) (.fork (leaf 0x19a2744680d) (leaf 0x154878))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xdcdb2362)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x14267d284)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc05792f0)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129e4c276)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf7de825a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14a864)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 4 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x6704e)) (.fork (leaf 0xf21dc39867) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xfadee25c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc357f23c)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12ce52278)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023fc4087f)) (.fork (leaf 0x16224446889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110e1a268)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdf5b724c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x144e82286)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x105e04406)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd1d9c336)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1408d0)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb255d2b8)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1388c0)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xeb5cf252)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x14f69752c)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15222414809)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1005f93f0)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xca58d240)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x133e604be)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba354668c5)) (.fork (leaf 0x16a2744c895) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13683c)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x128820)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x149e8c288)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722dc1c837)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x133836)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ee76282)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xba56d236)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x125643274)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12c828)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1576a7290)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 22 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 40 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1dc33857) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12f82e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc6d8623e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x130e5a27a)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16626c49883) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x113e2026a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x12789e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1448d8)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x13224444809) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x10960b264)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd5da4246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13be70280)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xb6565234)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12163b272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x15369f28e)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 39 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xba1540e815)) (.fork (leaf 0xf61cc3583b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1035ff260)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xce595242)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x136e664ca)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13783e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe7dc8250)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x14ce9228a)) (leaf 0x1ee3cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xee1cc2b853)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10de14426)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xdc5b1360)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x141e7c284)) (leaf 0x1da3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbf57723a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128e4a276)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12d8aa)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15aeae292)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1dc39867) (leaf 0x14b866))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xfbdf03de)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc4d82302)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13d8ca)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c5788f)) (.fork (leaf 0x12e25449883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x111e1c268)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe05b924c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x145e84506)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15a29416825)) (.fork (leaf 0x18622c41803) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x107607262)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x123896)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13ae6e280)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb4561234)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11f637270)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xed5d3254)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x14785e)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xda1341680d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x121812)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x134e624c2)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c668cb)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11762744c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe65c5388)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14be9028a)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x19a2b44688b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ce12422)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdb5af24a)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1428d4)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xbd5732e4)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x126e46274)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf4de2258)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1596ab292)) (leaf 0x2023e47a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 3 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14620c11803)) (.fork (leaf 0x1021e43b839) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xff5f725e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc8589310)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x132e5e27c)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16a2744a893) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x114e2226a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe35bf24e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x148e8a288)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1922a444809) (leaf 0x151872))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x10a60d264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x124898)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13d673282)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xb8569236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf0dda256)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1488e0)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xbe15c0f817)) (.fork (leaf 0x104a07) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x131832)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x122894)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc728e3)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11b62f26e)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xe95cb252)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x10316d) (leaf 0x14685c)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf61cc35863)) (.fork (leaf 0x19e2444788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1348b8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdd5b3364)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x142e7e284)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc157b2f4)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13c848)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf8dea25a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x15d6b3294)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135c27b4e4f852e393a738c12106f939be40685b71cdb1f543e04e6b8462069c1124e69833608a2733c22910ca088a732c309060a36da731c7c5101939863ff80770462033272fc6a30d3a36e272ec4fb0ffd396e1b28e5988260faa72bc7390e7e2062728c6f31ca1395638f87191031394e6d286db1ca31bdc6dc4e4f851e36ca726c0f101e636da725c41507d539261f58e4785b60b646d94e45900607e442981f49c871a5c4034da590121b5c6d286da9c830b2c1638db29c7f0b3c1668db29c0f1ab47034e3d993a32b2700ce0115bd38ee7008adc9c73380456d4e379c022b6271ace0115ad37be6f789f29c6737bc4f84e319bde27ba717cdef13d938b66f789ea9bcf379c4f24e2b9bce278a714cde713c1389e6f389de9c4b379c4ee4dd99bb2271a711cdd9138938866ec89c29c3f37644e04e1d9bb226fa70dcdf7136d38666f289669c2f37944b24e159bca258a709cde512c138466f889449bd737ac49a4e0f9bd624ca6f6cded124d37866f689249ab3245c6ac8de1121138366ac89049c171c3445987109c131b14703c73d0e1538162c9888f0b21380e16a8db29c032b4c6e08ad4999f039466780ea9bff1d443a98db49bfb20141528cd9055937ee400856b111215a26eec93d127e375e257807b101137664dd8dbf1379379e4ec89db1bc7148c40181231015377e4e4884f1395376e4fa89f71bd3052429e88009bdf279c6e389e89bf326a44d389811096260a6fbcdf7132e26926fbcdf71bf237944b48df312b637bc4a58deb127637a46ed8ddf1bc6379c6ec8dd7195632a44654dd79bae23626eccdd911cd379e6f388f09bc7378c47f4ddf9bbe243a6edcddb123d37a66f4892c9bf337946f98df11bd637b44be897f12d625b44b3895712b225344a38935124e37e46f08ddd120e242448188f71ab623d26fcc91701ba24426fbcde51be637c44c989951302260c6fa897912ce25644a2893d107224fa6fac983130225ac422896c9ab335644798dbb11e935666ee88f69bcb25746e2895e9be737c46f789489be337c46f98de51bc2377448c891b1226241c484890311ee356447a4df39bda24a26f8cdeb126d37be6f78ded1bd224aa6f7cdeb127137b64908dc3124537ae4978dbd126137a66ed8de51239376e6ef8ddb1219377e6f18ddf11f9378e6f38de311dd379e6f38de91952329c4644de99bae235a6f3cdd911c937966ed8de11215376e6ef8ddb11f5377e6f18ddf11d9378e6f18de5194e32944634de59bae23526f1cdd911c537866ed8ddd11f1376e6ef8ddb11d5377e6ef8de1194a328c4624de19bae234a6efcdd911c137766ed88e91bba377c6508c9f1181377e6eb88ce9bbb376446e4ddb9bb637746518ca1118537766eb88d09bb7237c6ecc7fb11b5375e3fb88cc9bab0024443800a9ba70024442800a9ba30024441800a9b9f0024440800a9b9b002443d800a9b970024434800a9b93001441480069b8f001441380069b8b001441280069b87001441180069b83000441080029b7f000440f80029b7b000440e80029b77000440d80029b731ff43fc88149b6f1fec3fb88129b6b1fe43fe88109b671fdc3fd880e9b631fc40054daf8fde002a6d6c7ed001536ae32a80069b53194c0034da78ca2001a6d2c64f000d368e32680069b43192c0034d9f8c92001a6cec62f0005366e31680029b3318ac0014d978c52000a6cac531000d364e29780069b2314b40034d8f8a56001a6c6c529000d362e29380069b1314940034d878a12000a6c2c5070005360e28280029b03140c0014d7f8996001a6bec4c9000d35ee26380069af313140034d778986001a6bac4c1000d35ce25f80069ae312f40034d6f8976001a6b6c497000535ae24a80029ad3124c0014d678922000a6b2c48f0005358e24580069ac312240034d5f890e001a6aec4650005356e23180029ab311840014d57800e117c0024d55800e11740024d53800e116c0024d51800e11640024d4f800e115c0024d4d800611540004d4b8006114c0004d49800611440004d478006113c0004d45800611340004d438006112c0004d41888e002269fc445001134f622180089a7710840044d39883e002269bc3d5001134d61e980089a670f440044d31879e0022697c361001134b61af80089a570a240024d29850e0012693c2850009349614180049a470a040024d2184fe001268fc27d0009347613d80049a3709e40024d1984ee001268bc25f0001345612e80009a27096c0004d1184b20022687c2570011343612a80089a17094c0044d09826e0012683c1350009341609980049a0704c40024d01825e001267fc12d000933f6095800499f704a40024cf9824e001267bc125000933d6082800099e7040c0004cf1813a0012677c09b000933b604c800499d7025c0024ce9812a0012673c09300093396048800499c7023c0024ce180ca000266fc0610009337602f800499b701740024cd980b6001266bc0590009335602b800499a701540024cd180a60012667c051000933360158000999700a40004cc9804e0002663c025000133160028023000d330e0028021000d3306002801f000d32fe002801d000d32f6002801b000d32ee0028019000d32e60008017000532de0008015000532d60008013000532ce0008011000532c6000800f000532be000800d0005) (q (ReplayFast.packedGroup 6 0x3a9273fc4d10da21c3275cccc70066332c7788cc919aa03b4074883d011a200c777802f00623b8c01a8ed91d7220143ff8801100610ec3938dbb195e201c32c8eb30cfe1a243458e7f1b12148472f8e8d1b6a366c7404eb9805e00c46658cc9198e335477880ed01d220f44018eef006600d46e18dbb087620143ff8727100e196438a8d731d723b326bdcc73083631d2771c031100200cc4028ee3100d3bc60188801006620143cb8ef09d73200c29088010a6a201c4028eb91af6397c6dc86831b3e3ad2778c8071b7600d40198031005e1ffc6658801100a3b8c7788ec3100a10ec39387430cb21c546b98ecc9de300cc4028031100236ec6648cc7006a335401787ff199620fc7788ee301de3ab46648cc719aa20fc6b44ead9006189421d87270e861964756867f0e2a35cc34f8e5f1b3a36d46c085350a4238142cb8d7b0c2636b475588930bb935ee3ff8d7b1d4635bc6b884f49997331c6658cc919aa3b6c0764d8f9cbe19fa770ca2f148936be53e820514fd332e76d8031100200cc402802f0ffe335401a8ccb198e33246dd8daf101a1e5c75e8ee10a76363a770cd6910062014400880d0f2e1ffc75e8e9b0e4e03bc31288070cb219fc72f8d7b1dc235bc24d8d831d7e36d26c1cd8310053a8636f88089d9b36d46cec8051b32367433e4daf9db600c466a8cc7199236bc76688030a3e20042ca8ef101de1894403853b1c0935ce26886d10e253b0e40085950a6a14342b44ecd8062200401988050f2e36bc0188ccb19aa3324663802f0ffe00d476d880301de18946a08033100a20046dd835906ba201c39386591d663ab433f869f1cbe3b347618d73096635c46b784f50c1e18543098ea104423aac0d485dd0a4236d46cd86cf0f7d3b0e6dd8cc9199600bc01a8033100a00c440088070ffe1c9c32c867f0d3e3ab44018caf1d1a3b0c30786150c263aac11081a90bb617bc40c87ad1d393b0e4038eb3100a200c6bd8ea31d8614846da8d970f563a4a755c7e11d553a3624d8e8c9af71ffc6bd8d7709e93b363938ecc9d3b201432c87f51d3a19fa778c24b01dd3b5e29f85110a1536be76d8cd5198e33246b44eeb98aa373c62b4d9190c608826b4c24701dd3b9e5ca830b172d3b6e76d88069d7b182c7504edb9db600c46658cc9005e00d44008033100a36ec75e8cc9199600cc4028031100200bc01a8edb0f2e3b9a75ec797100602343ff88050e4e200475e8ec10c4a19646b488050ffe1c9c32c867f0d3e200475688031d7a3b04312808d1b22183c30a8613044206a46d6851f1cbe35dc77585da9b23023440187ff1d7a3b04312880510021c9c74d86590cfe3644751851f1cbe126c6d74d69901a3a8474d8d911ad2147c76b849b1b5d35a640185df1ad236ba777c62501d13bb616083ee9dd71f843f38e9c9b2335dc6c84ee9907a03a2773cebd107a3b0275ec7ff100a1c9c400860b0a6e363c75e4edb900e00cc402803110021e5c0188ccb19aa3324663802f0ffe00d46dd8033107e3b6c40287271d662004074883d10061894657808d1dce183c30a86131d42088440681a90cb23a3433f8ead0d3e36b42908db51b361eac7404ee7805e00d4019880500621ffc3938dbb1dc13b965b48b7e9dc714ec3d5865b0f053b864008e9b0ffe13dc2688dae9dbf2f746e68bde9dbb1eac3c54ecb98ee3b2a76dc02f006a00cc40280311ce6200276cc24b01d13b5e4028e5f0cb219fa76ac36507d53b4e43983f29da3177c4014ecf9cbe1a0a766c4d70cb21c3a6e8cdd119013b2e6e88c7e9d93198c33e4ec787ea21841f54ec5900a369c6d5867a9d8720042b9857d0acd3b06111885f043d363e40085671b1e15926c4cd8910013afe759863510093af626b865909f219fc6ba8e5e9d770ffc1f84eb990021654286856c9d6f165c2cd88189d6b1a6c44786989d67201433e88af0cf5374663d8dd118f93ac62c585590b1136266c48d8b0ac53a163cb853b1d093abe2e385c51b693a0e3668e829d5b201435087990cfd36b64018ea30baa36b4755c7e7103136062e185c11b69360e6c18d810bbd3a1e40088050cfe3a1c344868b0ab6157c2c64ea98cb23a22753c1b3043d3a0629d878a9d071b2c6da4ea58066201401787ff0e4e200c018880119aa00d46638cc90cb203a4312824b1d4a3a0c33f8e810ab6157c7024ea59d4600cc4028659005e1ffc3938031100200d427a8d7b0f2e3646402867f1b223a6a751c8030bbe22942eb4ea18c2a069c1104e9f8b1222742c54e7f9cfe162274ec69f0d42206274dc8010aca22742b14e998fbe1f9440c4e978c8a1a4274ac121078a05fa749c8070d2622bc3484e738ffe182c7394d919b22397a748c63d0f9e1d92747c8991b5d394e72988089b5f20142888db50cae18d433e4e87901a147c40088050cfa19fc34f86a11cbe3a1c30786131b36138440c87e10bde1f1c6d784cc9d1b1b442e184d109313a2e1c1886d07093a26362873d0e293a1e40085650ade158a742c7ab0cb61e0a741c55d0ac23812740ce810d123a0a740c8031b7632c4387871509a21b3c6da85c10a6a3a02741c8031b7632c473f85890d161c3c38a84d10d9e36d42e08e818baa1edc2854e7f8a6a22742c5868b0e1e1c542688e7d8d9e36d273dc5bf101939e66e884229cef092c1144e7587de2032739c7ff0e4e) (ReplayFast.packedGroup 6 0x1ffa80cc6d91011405e6e08260a02b1b6c40450139b861232808c6851009403e3418804a01b1a64403500b8d26201a804c695100d401e6df8106a00b0b9c404500385d62022800c2ed10113ffe17888089ffb37341b14ffb85de20227fccdc70a653fde6de80669feb03443ff4ff381921ffa7f8c0cb0ffd3fbe06787fe9fdb0a944024feb9b7600b27f4c2a310093f9e6e4828a9fcb0dfc4054fe3870e202a7f0c38510153f7e1c1880a9fbb05c44004fdb82d620027eccdc300c53f5e0b788009fab36fc2854fd383e6200a7e8c1f510053f3e0f888029f9b07dc4014fcb855a20127e4c2ab10093f1e15388049f8b15a44004fc38ac620027e0c56b10013efe2b288009f7b19f44024fbb9ba61fca7dcc68110093ede3e2880c9f6b37543fa4fb38f7e20327d8c7c710193ebe3e1880c9f5b1f044064fab87da20327d4cdbd09313e9e1c4838f102d3e96400853b0f2e15a27a2c8b10d0137ae0238045100a11f44004e219c4237ac4d88df91366265c4cd89871e8a25ac05e896c9bd7265c6f54fa383363e86123822a9f3f05a44004f9d8e42135c7054f9b817202d46d94f998e1622c43884f97945216745154e959baa10c42244cd399be334c74a4f959b76197424184669f271bec37f88189e833d0448a4deb9bd6267a79acf3518e13e4679a8c6e9bbb37744a04f279e4e25427c7c8050082337c1534f5985220a547ac877e9f1b200c04582511e5d3e2e404863d0e621b5a7c4c67f10093e1e3c687911d553e16404833f0686201431e86de9f0729f42f38a7e9f032e5437c8b969eff29f42f58a7e9efb1c9c778870d0cca36d27bdc6850d061e7c23d8801008a1ffa7bcc805054a34841534f778b4a064c7bacdb91b9236da7b9cab9049e2ada7b8ca8b151a29f453f8a7110ce29a27b7cb450d4a2d1a7b6c5d510053dae15488049ed31ffc0648841018d3d9e09083849ecb2014156882d05513d8e3ca8f0c9ec320247328f5f90120af419c82f09ebb02ec21c822a9eb71eac75a877e9eb31eac4034f578dea1bc440c4e599cb220327aac4ad09623d4e3ff80d1105a03327a8c4191e5d3d3e0a3822f044d3d362a085471b693d2e11982209e9306f40dd8db29d8f3b1c4064f47828e08826acc8011bee08dc0b44e1b863e1be44044df58aaa155c6da4de58702202a6f9cdbb08cd37c62a8854b1b6937de088851b1001385e402865b0f261a1270cc6bb0d6e36d26ecc0e9107e03ba6f3c7930e963bd26f7c3070606205a6efc70f116e1c2a7a1cf431bbe37bc6f38e2313ae376470c8e171bee37c46f98de5136e26e46fa8e1b12da25ac4d489a7127a24fc06184df0ffd386e4a289591c3625ac4d380d51299386e4b3895512ca25ec4c789971341385e70b89751c3637e44c54e199c3637e470c898f134637dc4dc4ddf9bb628027a1ca1514263d0c5018ddf14093d0e71189d31c5638cc6f6cddb13fd388e7118ded1bd6268c7a18e19132137b64da8deb132e267a6f5cf43131a262c6fa8f459c2a25c27a1ce151c2e25da70ace151e863d146f58ded1e8235627a2cddd12853d0e79389529e83244474289129e7f2b146e58ac69e7b2bfc6e48b009e772c3433b8b0e9e732f441ae8bce9e6f3cdc62287a118853cde4028f3718861e8c6224f379002310c1dd8c449e6b31b46c18c6a9c2332346e98c8e9e6732546ea8c969c33385c4bd8e191e4e37cc4ab4e179c2e3ccc6ee8e109e673c9c4aa4ddd927a37743ff8079127d3cc6579880b04ea2bc2797c1ef10053cb673e8db50cd21c2a795ca7d041e29fa794c80d1b0239f43df4f27929a02344a74f25934e26a428084ff1b713c8e59f8b5516622ce2790c06f00cd3c7e40482bf04ce0bc278ec8050cca1c9c236867c9e3720343e287c70d9e360278cc80508ee1c9c7594f179b7237146db4f15900a1c9c40284770cbe19f2789c80d0fa216bc3e24f1188e215b2787c5e50bc6397a786c787116a1e02785c4a70b913c263ca87849e0f1b0425084989e0b196c3c987849e070ae435288049e03308c1c68c249dff065440b4d8b8b12362c2c64efd85760acc6db4efb900a0eec6fe4ef990063a940418db69c070b447014ef783f2200a77ac78111421e22779c3f1101935de17b8d1d05f9365e4008147076a05aa74ec7470e9236d275fc5671001360e3e9840110193b6e27e87fe9ae320ec0f44d6f83fe043c0f54ea39c9a36dc01f80d29b5b06bc0ac843b048e087a6b4c4030406079a756c11f03dd3b0e0cf80669d6b19ac3388db49b3f02a40568db29d9b202431e871d0d721f3c6c44d9b90121b6c45586dc9b131b5c4044ea583de07d467d8d9d840236da743c07701913ac637e87011b7135ce0f2883503d13ae6125813b1ccd3b8e1c3885107013b6639d874110313a162428806999709c418982f89cfb1b4473e4cc99992332c01880331002203421b88051d0a201a777c65f1b693bc6367865f0e1933260188801006620143cb8cc9198e3354778802f0ffe00c44008ccb01da03a441e88031dde3b640468033100a00d465d8dbb195e3b8c21d84370e4e201c32c867f1d7235cc3a086890d163ac428f85211cbe3a346da86cf1c1613947434d739d7200bc3ff8ccb1992331c66a8ef101da03a441e88031dc610ec0198805100e1964393808d006a36ec38a8d730e1e36742728db50a42))) (q (q (ReplayFast.packedGroup 6 0x202431e90baa1f318d481350f78c0a15142fe50f5882a10747d95059a0b20d94879c7d11f59375e6eb87fea1e320040c190ef808240fa876c83b1ff543ae1ff8d831f5943a62a287950f153a1e3ff82371d0d439e1339016a1cb09cc80b50e3837206dc6d950e18ffe08dc0358ff2a1bf0dbc1b68db2a1bb06040c18db6a1b702ec1ac8332a1b30914119813b04553b8e771880a9d8b02240358ec49ec715147b150d7900208dc86ac10d1f3d434e40687cf0e8a3eb2868c03902ae3faa867c3530e622022866c299053636ca865c88b0ffe37ac860871d1fe601dc40450c98e9a1d3c6da50c78e9a43163229026a18704340f150c1a1821c8c1a78808a1831ca440250bf821e3f5a85ecba3174a3b9c5c58b6d16ed42ee404871d1b1142e63ff8ff5106e3fc279ac0732041417e5ff8c149bbb2fc45e28ddca0cf2e6c5d74e3796e62e1a71acb4b16c13cee79d8b349c632c8459a4f3d96422cea79fcf3f1e7941965418a969ee72a0c54e505da0ba29b2835ca5714d941be52b8a729c3b38745224ddb9bb62882839ca09144141d66ed8a1aa0ef282450d5071a0e2309c83b8c12a0e33ce483b8c169e733ce4838907517e53ce679c8c00a0e341c46ee9073178d41c68369071176141b6836906f173941b6834906d171141a6834906b16e941a6798906916c53cc67988f7316993cc679d8f31166d3cee79d90651c6238d45744f3b9e762c8a832d0651c6e419c5575065a0c6419454c5063a0c2418c5425061a0ba4184537505da0ba417c52c505d9c3a41745234e1d9c4a38745184e259bb6389450e4ddb9c5a376c5054e119b7a02a403681b100cd3c5e15d86a70d560acc78b4f778b3e062c7bb4e8d9b7a12cc7464ed79b7e1d3c2e28ed69e6f10fc1e64e15887a0662711ce231c293c9e711899b1e4e3cdc4d74e2d9c4638b4708899c9dd73bac79a50819dd6420283ed07d210142de6108c32a16b307c61950b3984230c2858cc1f186142be5fc8c0ca15b2fe460550ab97763782854cb931751429e5c88ba8a14b2e4c5d350a397222e9a850cb691701427e5b58b80a13b2dac5bf509b96822d5a84ccb4316ad425e5a18b58a12b387c5964e0195463802849caa51c01424653d8a8ea11f29e4547508d94f62a42845ca4f14c542265288a649e873d0c51e50879e8628ea70ac99b1c59388e7118e1512e5388e4b789889c7b321471e4e21990638f2715cc85191138ce6418c88a10b42145124deda10a288a7a1d0851e86289a717ce2f141942168428ded1c6638ac7108e2313a942167178a10a10738bc5074e3d990e38f26e8cc791ba13cd66348f34a103319c79a4f9198ca3e4283fcc631f213bae6208eeaa0fb30fc7754f41987a3d0283dcc3b1e81383661c8e0ca0f330dc706507797fa3ce683a8bee9bc32f346f04e0f9796383a76fcbc91dbe3ce45eb4edf9dbe2f9283ad07320ea2f0c79c8bd2a0eb3b7c5f05073975a41c65cc906f970a41b65b8906b96be41a65a48f7396663cc679d8b1e9c3f2bbc70f4e2795da389a714caeb1c513cf65738e309e7738d479d8f3d15ca3cc457a4f3d9e7a2c0a79dcf3b1621380655a8e009c772acc71d4e39956238e279fcaad1c6d38d68338e351e7e2aac7b98aba9e7f3cfc5645067952a4196540906394d6418652a905f948641765168e1d943238966ed8a069c5b26b47934ddb9e6e376c7168e25139a26ac70e4ddb9bb627e279bc9991c2325bc4c24e139206384a799c9011c2538f671e8f331c22324a799cf33193538f671e8f371c22324279bcf3319313bae7758c531e6e312a775ceeb18b93d067a08c511e6e31227a0ceeb18b538367068c4f1e6e311a706ceeb18b137866f08f3917b5378676f8be89c1f383c79c8bd89c1f3b7c5f34ddd9bba3ce45ea4ddd9dbe2f8a70fce1f1bba3cc457e4ddd9e7a2c2a70fcf3b1631389e7138e1f1e622bea70fcf3d1611389e79d8b169c5338a47138f3115f1389e79e8b069c533cec58a4e319c6238a47988af69c533cf45824e319e762c4a700ce011c623dcc5614e319e7e2b4271dce3b1c623dcc5604e319e7e2b3a71cce391c623dcc55f4e319e7e2b3271bce371c623dcc55e4e319e7e2b2a717ce2f1c6238844e88e289c5f376c4fe4f279e4e38bc7138e1f139d3c9e6ed89fa9c27384c7938ddd1c1e37847068f40a0b711e46f587fea0b30dac40550578e9e144c2db8fd4a0ab2f045df9055177e0d3c5e050558e462022829c8050ffe010c06580c9054620cc77e4ea59d4a200a724c80d08223922761cdbd010a3b0a828cdbf029e046c083504f828e3d2a7c2c33d1f0941366de849d0931412e6de84a5093141266de806b00cd3c4640085991e21411e6de80a1010a019a783cdbd1e0d35c60ff810f1ae235ba822c0bb035e091c21d815904553b166de8ec29bab37543fa4f45846239a26d5c80d0fa21d343e04e5b9cb620326d3cda7100a36ac7a28ec4a0870bf443682fe9e4302cc6de8087058606947905041860220fc17d503f900205ac426816ca07b20341fa886507dd3ba677480eca077371404f503987e6203281bc3eb101940d61be880aa067177440150318bb2200a817c5db100540b66e58626a05715b4400502985d22022813cdc10c6140966e787b0a0471a444034dd39ba61102810c0cd0ffd407e27b87fea03b13d43ff501b89f2) (ReplayFast.packedGroup 6 0x46ea925c08b1e5d492629b8fc09ce71ffc23b8e72a48f137473e4da99662201c5a78b511ede2c7471850c38fa2360c03b90c29ac340446b08da8a273201431e8793202244e46d4cda91b7149167f98ce91fe1392e40681b31c95490e5148a2b0316064c6db524181160bda78fc2bf04ce43b478f523f9f3e33fc7ed523d8cb21c9c387523b83c634040f35239900a09a47e552379bc6379291ac0f501ee205a919c10b0226401a873c2bf04e6439a918cd2b1b6d48be01d922d828a3e7a716d1bf1c594016404900510e240a2915c3ff205148a6860835d06421c52913cc2d20f641fa912cdc71b71452e40590351fc633e48a54e1da246201283ac63f1e86409a8d6c809235a40628c5d05b142e1ffc8c5898320ea3b848e58e1c9e734154799905b22ce454c79c8c14a15741548554ddd9e6641546ee50799c2641e276fd0551dbd420e82d90829e7f454c79f4e29a2a638a2831d05b22ce418c54e4e27a2a6389a84ad153212937b682d8dec9c5f416c7174ddba2ce416c6ed5085a0b64212834d16722a6416c8348b869e77459c82d91531e75417682d916720b9418682d916720c13cc68b3905b22a63cc45b05223a2ce416c83a5221a2ce416c8318a96a43f416c8b38e1c9c4b416c8b38e249c5b416c8b38e2c9c47416c8b38e22a117421c8455089a10e422283ece1320f93bae7098eeaa103384c8404f419c263d0283dce1320f542be79990aea15b3ccc8564e0fa0aa383a6f0d055177a378290ecf3317e9486e7998bf6a4331ffc079803d1fe9485e08f90069e8b091c7a24cd79f3e335c7eb5215829a05446d95213844e2124114521182b2056c6d9520f8aa63d6a906cdaf15153afe3c6879110313c464008f1108e2166475f520b900208cc0a38f9ea41309d44054fef9fde20ac8105207a032229c80a52058d7e1b046da5203900240ac75fc8991d7d48065a28f17168d46be39091aea3ff29f41068a7ea3fb0c3418a8816a3f70a341498db2a3f320342df91f78fd23eca8fac5bf100537e64048b6f1dce37e28f9c803083204847e751f1985e304460c51ef8c223efa8f6c247014a08928f5d16720b638947cb8ee0a3d31c8426a870ca3cf1d147d851e58466051c11451e38e7a1c5a8f0c07700f236228efc66523bb1c7438651db8ffe3fc441a8feea3b31ffc021834d1d0d475e2d785b5100606d41228228a3ab374483f8ecb23a13d0e32b865d1b69473e1cb880aa3a71e4c3c45087a0b6421c8e98a1722ca473c7a151d39bda3d0a8b2d18514053cce5f5910517d9416e4e48df71395384e40387ab1899459e8b38e1320b63cca8b3c80122ce384c8c587ff08f63cca8b3c8051e6601247095153a2a6459c402505597822efc8ce905522ca20128ced19d0ffd47466458e3ca39f38bc842516b814a092c8b551cd8ffe02b411980371fe5472e7cb8a04a3931dcc3b88db8a38f0d1c1a88816a38b054c0aa87809b17362c72f51c3878e0f143c451c184e20c1482051bf935203e44d351bd867a0cca8ddc6350ec946e605880af0e1945068a08802a36f1d143e451b58f56408a8d9c0371fd546c640687e91f5d46be2568d88a35b224475051ab878a0eb26eac7e71ba946a63cb8e80a34f1df47d951a582a6468e1258ec0a34320043cf85191d35368e7c48da31f79467e3c98804a33b467439b834f1009467639a8808a33700ec7f5515580fa45528ccd0351fc209c46838db6a32f165428f8e04a32b201472f8db90c7240426bdcd7b101545768ae9010a2a309148a851938b2a36e28c8c293051a45ca793ca7d0bda29fa6fccb7717162e7a711ce231bf23c9a8c7cdeb08ee3fca8c6c293051a45ba8c5cf331bd6384a8c4cb251671461e6118773184933568108cd51fe5461651481851455460e5ca8319172d46066018c18a2ff022c072517d8be236e28bdca290b4a28aa8bcca5314b545de53e85f114fd3ac65ca8eb1172d37563d38dd49af33a846bc8d88a2eb09cc81a5173835e06c46d951718486088a8b7c1a3034a36ca8b6c807201222b4721516b846604ec11151699452167c515516795c218fc5715165977e433c5e05163846620028b0c7450f26145c748515f9c9a3fc28acd15910154576446900ea2b73f546da515984e63b8a8abcb8d174545560348ff6a2a72b848918ae2a2a3054c10f514f848e3a9a6afcfbf1abe3f028a6cc07183630b270dce1b1b6d452e7d38db69a6734cc81a51498c8a18d43a39026a28f17946dc51458a6a14e46da514394b629c28a0c5e5096e40ba89fc49f1f51364e3b28d930ed944f610f8855044944ee401851f0bc640ca89cc8050f2618f46b0cfbd1ac2404289bc3ff1f5544d6404863d0fba3622899c80508ee1e7c7de51318a76154c7a58800a25f182c88c512d900610640908f8ca25702ec12380e4a25320243ee8f8aa24f1814892d1090bf9448e320826b1011448640283b500863fb288fc5170ee61d8a88ec41108363eca88dc2750dde0bda88cc5370bf9445e40684151d8d44562368df29bfb37f473251138a9a15246da5111828636ca887c6330c86409a886c359014e0cca885c245045544262a1853f1b69441e2378df2a20b1d5440683711015440e3a28ec70822202a880c10d023a401a762c2d501563b1287fc54f0f561dfa87ec80909461f7487d4efb9bfa3bec3d18800a1f7)) (q (ReplayFast.packedGroup 6 0x6741b49216a6ff01dc11b81e310ba0782865c8051f72432c808537d8e8a43aa9bdc33d24c94de63ff823124894dde1998341066e205a9bac26f202d39c640584131ce14dce3ff834d00863da29b8c4a11f514dbe6db8d9d00ea4db66748ced19c640ea9b5c789113e1dfa8c2ca0520e620045198a35230a285c83b4d91815e08cc6c88222a6d320243919014a533386494c536785824ba494c8808a6cb08bc8b78220a6c702f473e870aa217066c8855361973e2e847c08b831c6d4d7e3d58e80a6bb08c46cf8220a6b74d541ae887525894d6640085950a2a3f029a2cdf3222a4d129abc07703c54d5616286b910114d4e31d91aca6a308c40578220a267201431a9132a69f4814977534d83d220ec0f5534b8d7242328d2c0bb23494d2653e820914fd3ffe4048ffb10763ffa9a3c4051ba54d160248804a68719cc33a8d809c5308844238226a11b1f3c8765091a122423453e8a7f14ea29a44338a66a4371f443b2501f8e3a1ae438b4d758cea1e0280dd01b1aea407a7afc231034e08aa876c80d1f5a22947d84dfd900a20246fe880921da3d7a855d0ab243537866f0921aa15b37848564e399c7238a26f6cded146d42be8428a38a437486c8574e1fa436302276fcedf17362ed2713ce2722a6387c59753419c4e2caa90ece2716513b7e76f921c9c1f2ee47075319817e4c62813c7af100d387611d8801047e18543ff5199a332202a98fce9d263d4bbe6a592eea0eb35343a88eb520ea38748135103a20a440a969c2d325a5479e8f3880c998f037c66380d9217145263309148a263153c898511b8836446a863c6cb218d440609c9100a1a30a5c8684f679016104c7b34f7b9ef620128d9c04f2365439e147836721cd4cfe3538efd0d56489292ac6cf24a93e562378f94a53f308c6128f01253d481e90388089a37202c68d8d2906fd4cf62d8850f0a7e3f52839d08320e53cd679a87fea57716b495d530fa61e200a99dc6750ce636d299cc0ed108e039a99bce7f1bfd4cd63ea8faea6671fa47d7533186ce0da46d9532f8b6a3eb2996d1130bf94cae239900ea6531f3c406532789ae18742df912ea64b18f44025323976e383a990ceb5100d39be40687531cdd4c7e6da8df10a4216ac98a531d901a19d46ff8fb2a6371d143e78fb0a63303046d95317815e034a98ac5131fa94c4e40684391de54c462cc858ea61f091c722530d88724b12985c4691be54aee25192baa61302cc05b8db2a60f18f4899530581d620c407653039d3a3bd2980d0ab21594bfe58e8b24a367028c09e91b29e0738d4976d2ed1e06205a90fce25243e3b848c28a1699c7338c67281e6a5fb1ffc0388f52a5f72e7c97cd21d17663b7a676cced19e2079a674cce919de079a76dccc31976200c1238ea49cbb1ffc72e88891db5464e2cc9192a5ef16f42dd8db4a5eb26a407d89a6a16f2fec6018c1d216e41f46e891d11d9641fc8f8907aa5cf4ba4386872125cd4bce3ec8fbaa5e319b49624f03968a3c0c5a352ef9d3a18dc81352ed968e2d1415b92eb900e3dbc4024f039e06201a833d0671bb94ba635e82c110114b9e16088089ddf199477752e5901a3eac43b9038a5c71c8438b52e190023f744178fd6a5bf03e427f87fea05f40bc44d9030a5bb4af46da86730e154b6e12380eaa5b3134424f85ad25754b5e0a081451b653fbe7f787fea5ab37c43bf52d38582202435e8f9ca5a3200423b86151f7d4b3e6938db6a59b078c67581e8a597200c5338f8314e22a1a8f7c80108ee47ba964c96b017a25b2716c7ff130638b28a6d095153e426c71d8ee51c4e428c59490ab167a42b45a990b116ce41f45bd8dd1171a47445d18ecb176e41fc707907b24364532913cc1b244d493e26c924ea58f382444b8e88a58b1c5444b870aa35f46bc40452c39bfe19cc8134d9d83fe3672730c7ff014a3982960c2c9257f0ffc1fb4d1fa06a347c7f052bd8d861b1c6da52bb8d8e12e47d452b994fa29fc7bf85f3103132be0ad8caf052e00e495452b780723fb295ac0f501ee3e9c7264f71951a3dc45338a70a5671c7435c91df1de236d2958c2271086087a957c19b1ad14ab64018247040610340458fd0a55702dc7f551dd8d724772872c36721c94aa66d98d9f1fd54a9e2418539254b11ac6f952a386ba333a950cf2722ee36e294fc393102d3e5629c8f94a53b1ffc393847720354a6e35c92998e421c32756c80308323ab294bc0b31fed4a5640082331fb53cb6796870a9ed720147b5886b1f8d4a4e0c68191102d3fde0438ff6a52302840518db2a51f0d2440b528d9ef23e3c6db528ba436301a944c80102864982943c6090f363eea942cef10e1a1994757528380ee3b32940c2691b6d49fe4359000a4fb12a46dc527b90160f1481a527990160f147f05277872a202a93ac4dd09b636d2939c0771bae42ea938cdf70ec549be3f487c8a4db4824820526b8cd2409c3228647208149a625086371b69448e891863f1009499e4048fff106e400a932d0c10e19498e04582fc9baf01e46eb526190020ed492d525fa392370c6db525d9b860c4c6db525b80863e7a92cc8090c6e1f3c75052579c121cf4796c66f1e5949563a690f89fa7200c7e6883d1fa5494e086823703c5494626b924f8e4e1c3287cc65f21f149360c681911bdd492e127861d2496200a8ddcdb52192) (ReplayFast.packedGroup 6 0x353490793f91b964d927b6ccef1b6d4fbe9f78fb2a80b3994a028db69b97091c9c888010d9e37046a38d4d045e066c11480bd014a4d8c9848e091c161ffc1ae810d0e42335c7eb808b1012202c08f841903f634146ce8e65280b09c417c5365900a4fe44cb87511dea1eac9b5880121fe2a4c6a58d4d241e1b3c6a3880314ce4d94405822f034e38a41ec83dd07ca109c1f1842f280a200c36787511a8e352c3da87b30ebe4b0c93592090c8a4fec962835d0e821cec17b808d0f9e1f2c75f88091b96186c6f78f6d1bc634cc91b5405a80a2eac36792c5258e0d743a0873b163a4b247119185034e28fc5248a051c5e42bc5268a6114ea45e454f8e3b243a20041178d7b100a4e4436787510f1a1e4495c925917062c745028e2f215e4b247119185149a42240d38a3f149229848488e01212a2004117880527221b3c5ae87511b82351c6a58c351e42470477393ff27ea32ec87880411ec2490c50b903f24da49ac83b8cdb19be2fec598907525de1d7477089a7168a2cf45b79267184a297484c8b531dca26045388b672146417454393011ee638e46088b2521622ce49f58b4f18362d946168df920f64be47758c031ba230648e88c292735496640487210c6e49646c493f324d60c4c18b830f0632375c91d8db700825002a02c7ff014a010c8ec8e67101218dc9a790c72412500c06b80db05ed500e3ff91db1fea43048f05401a52640fa9ffc801247e48cc01d8db29ec32004020924d207d4fee40087ff014a47643e78808a7eb39948e082fd010236da9fbc72127ed4fae5c1880916de3b9c5bd8b8d17464c8c5fd928aa6cb200c367875121da4fe43d5936b140a38bc85790ff2592265c7119185149a2a4c6a58ef51a8e4d9440088030d9e1d448768c5f1af6299c58e88051756281471790af149a42245ae8dc11a8e352c61a81a922de29047d980b7182229243f48b3117f62e0c3af934b0eb64b0c4048b6f184a476477393eaa6cb28fc524875f258619143678751140a38bc8579089100237046a38d4b25863044861cb83045e200c8768c5f1af6299c58e8bab16ba30d49a5875b17f620245b78c251e423b9c9558db321861ffc962868716622d1c8a652ab963a20145d58b5d016e476459893eba29a4b143438b46a7f31d4477a93910f564dac40090ff1a96353490786cf27f24fac9fc88050ea243fc05d87ab26d620046a58d4d241e1b3c6e08d4708724aac3a890ff1a96353490793f9100a3bd49c887ab26d62004891936500760a4c7f683390c6e20229b2c0bb087220046e09364a5574b0c904864510160d6420882d305ee4d9405d803b05264aac0708ec0a7d74fac117928110061d7c8765281848e484e0cd9212a7e33a1481153eb900a1b3c3a88dc11a8e352c96192090c8a202c9fe93e5900a0a4c400803b2556012c05d822f207e48fc9f2880926961f3c40193eb1f46022c9f853e586b2201415e83391cca4f9494653fd90024ff4196928124124fd49fd938f1012200c3ea90eca50308bc8b79213048e200c8768d830f9e20247908db3021a335c7eb92cd03d234149408f60a7fb02ec9b28800a7f74fd490482bd271e200c3e890eca7f31d443c98ef4a7ef12b437053f3901212b49f94e39a10a38e279fd0851e7d38ee8428e3aa12742148494e01a10a380279dd0851e753cc68428f30a2bf1ffc91f915ea7eb447445193eaa7e720243ea8d88a7e30ca419682f6a7df228c7d853ed901236dc73282691ff54fae20d84111f614fa675681af10054f9e6c18fb0a7cb020417f5225a44a36da9c8c7a1272220129f1cd490ea64b5280bc26d202d4f863d58df10f154f7e1a6880899ef33e467b8fd6a7bb02e40278feaa7b700f40c99294a7b3069c1188e28a7af0fec6e953d581164b6a9e9c7ff007a42e29e8c52120ad4b563d592d4a79f0b1435e8808a29b4214530909114ea38048bc914ca4df1b149374ce78602339c17b53cd8822106c7db510b845e442a9e5c2bd058a382a736c80d0d7239b29e4c80d0d8a3eca9e3c74926294f160d682db010e41229e1cb77171e42a498090b120fa37448e88ecb20fe41ec6168c1b25164c8c5d190bd27833e045c1517995163dc47c19178a39f360c3e881e2a4ef49dc8e78db6a77f430419f834d0e1a1ae4404531189024c429decb450d562d1a92fd1cf24bd4eee1fe8dd2a7731b543698762a76f19bc2419022a76b1c7432c8714a05740ac4468fc0a76712042cc858ca763430438e9120a4af35146a184dd24ad49f693e8808a75f37246dc525fa4ee497a97ecce925f94eb603880d29ca7200c1238fd119f63cba67eccfd1fc549f693e8e52a6a720243799352a757091c79753a99a8a352429a85110a424e1276dc07f1db549ee405812124f54e9e10181fd102d4e9625a904c9fa7200c0ff81191fa54e8e2db85b91b694e8605287fea73f093c30e8e6aa73b1ffc1189398a73741e47c88ecaa7331ffc07892fca51f0d5494751dd8cc647729cbc24722793a263368e88a72b1f3c8db4e078cda381a9c9c80d26aa3eca9c8c3bb0f2a20029c7c08b06b20bda9c6c80d0e8a4d2a842caa91c3a2a9a857d0af210a4e2c50f5085a10a28da9c5ca291456216c50b538996ba2d6c16286bd10114e1e2699114a70b43248ad5383845e02ec0a38fa2a703360c3e790009b0b35b46c28db4a42f)))) (q (q (ReplayFast.packedGroup 6 0xd7440288091b9609cc98490eb0da244746e582731b7a20049c88cd122de043466b87d11f5a0b0486f923327e94fee05287ff017a4fec05e80a50ffe44fc88e88012536457c05e8fa91bae38b49b9810d21d64c2413393712009457e3c98804a53743ac66b53fba6e220229bcc7ab26d61dfc2a893f92672200c6c092d50da23bd49bc84d127f61eac3bf855127f24ce44018d8125aa1b4487f855326f24dac40084d10ffe08cc405911d1dea4e44733911b2536457c021879310094fee7d693fb0f262012716c0bd21820c94705529ba7f24b5436890c12672200c3d5877f0aa2360477a90ff26d6154c9bc84d110021ffc119880b25361f243f087e71cce304475c8a17048609345028e2f215e2904525908912d638b48c28a4914c242448df8983132e487c52e8a771ee2424c5498a9f1c76389c5338a711ace4e446bd9389170630d43c9878d0f22201458e834d00860cfc1a48355243a2db49b48fdb17561c5494f873b1db22fec95c85a1150e28ac54d905d1c7241945928f3f167e3c8c79e909716ce42745bd8b8d21524c0485891d1166238c28e8d38916a22d945bb90bd17164c8c9458c1b185a41ec7758dd123a23b2c7c890791852306460192f9173e2e845ca8e37062e3c0a94dc8010f261f3c40291d91011446e1f483e50441457e7f8915f01ae036c6bb53798f561dfc2a893f92672200c96a855326d643fc77a93790f561dfc2a893f92672200c6c092d50da236f42a9936b100243fc77a93912236202c88e929b21d64aac66b810f021a1e4c4028dfd06ba3e3c5c18ef521fe1eac9b593f925aa1dfc2a99339100615446c0911b10164a6c77388010da2447487592ab19ae1e4c58e8a9314ce281471790af1482292c5298a5f14ea4e446de810f021a37f439d87910f1a1d0495c8a8b153e38ec90e896b132e388c8c28a4914b629c45438a9b1c722c9479190892122380484a8b3f212e4e245b3909f21460d744028bfb1bee35ec61a87050e422eac5b7930116f62e345d193231b620afc9b38db318be3eb47d9803b0eb63e1c81f8b31184a30442d0914d2402147c7fc4db18e4243044cb86d121d64474400939127ea0104668903f011a337c7d48b451bae36c417a90009f1f382c9e591fb06724fd40208f8f207d4de64058d810da2447440087ff04664e449bc91d90f2620129bcc8090f2620149df80431fe23fcc9bc903f247e3e7c82581c319b6023411482211b6e036c9a583e51aed4fc615f8db29ff317a47fc4dfd900a1c2c38b82bd23f60ce43908dfd04ce36cc9f8919a99af2004117939119ae3e7c7eb93fd045e0d748cf808d1f52375c0f181e11a0a4fd415f93cb22de1c9c9f2519f86ba08bc6e5827104e6467c9e58727100a00ec8b792cd231a07a29fec70b0e2e0af486087210e4e201401d93fd1bae078c7b09028a7fb0af47d4808d06b2467a7b0c26722dd4f9601d8804a31b34146db519f9b9609cc11793f51a0a07a48b7803b233d4aae368929b100208bc88e9391227e02349558801045e44749c8810f038e38a43c987d1100a3eb4160930d06ba33449fa52ab99ae3f5c955822f034e0b047838e671c521c2c1268243084e0d7482193f5031237ba955c7d11f59430e16093f4a5371b44404929b100208bc8698f07834e10e4714511b8f561dfc2a893f92672200c6c092d50da2482488d835d1e0e3b9c88d8687168e2cc487f8a930f564dac5028e2f215e1dfc2a893f92672200c6c08a41149642244b589971c4646145248a61212238045338a7522f22a7c71d8e2721361cec3a0835d24124b54368855310023bd46bd938917064f8c61a90c325560ce43c98804a5574aac15e8801045e154c8c684390f264d2c9f252ab8f262012861cbab1c164a643938b6f163a3b9490e90a3167a2d4c5b38b7b171a2e8c9918de11b620afc9b38c5f1f5a3044861875b22de30945fd92aa9e0f202494d8f071016023488e82f705a6434a6d8c727163a20146d886d121d620041178a4112d6388c8c28a49140a2a4c9c88d7b27122e0c61a878d2572202c88e830105ee023489f8fa914a6375c27684f114b626a44c08a7117f6487c543928b20d62a6c8328e391e7e2c9479e8b4f16ca37e497c90b718be069c7338e29247609342138f611cc9446e3d5877f0aa24fe499c88031b024b54368936b21fe3bd4385871721821c8439393e58da220248758801045e0af440292090aa64e441ac918d08723ecc40593e5223602347d493fd1bae099c802518da1b6463411053398f564dac9fc92d50da21dfc2a88553100243fc77a9391048e022c99c80bd014a02ec3858e0b0ffe0d7486087270e42201440490f50b7236040d4822f1ae233447328f1f26123ab440550f5900a022c40480bb0e160d7487a8dcb048e20049c88d1321ea02ec385835d014a1ffc0458247100244fc3e88fad0f9206cc16085d31fa20bf47298d3b060639940209365045e38a2689c22f033643ac1138d131002066c1178d710582109c2178d7705fa3d849b74d139f66344c0458247101609cc98485d31d59344e7d48dd703c640140868d1326114ce687f82470f561dfc2a9936b1cd22002668c801008240fc6688cdb26714d964008211084e10bc9498fda9b97372c17b53f98ea23bd43c993f89b9721c417c4e69845e39a29fcc7511dea43fc3d5936b1a96) (q (ReplayFast.packedGroup 6 0x2fec5c18b8d21524c045bb90bd17164c8c96654898e1a02f4a43c2471ccd4b365fd92cd2516308c6129187216e0e5ca42d25d25f53fde16d8ff6a9073c1c4004eed87fe3bb27bbcf771455520698c8220a8ff2d3ca0c547d901a1f542dc8faca8f7010c94a504d89664132932c71d24ea382aa1ad43524ca3fb2a3cd0771dc151de0d581ad1b65489e5c182c107ca2db46308b7b20fa2e346e88ba31c564c8c71e928b244e3b2aa3acdeb00863ef2a39c4d1253151c60528f44a8df2e545cb9421062e0c3c9494ff7810e0bda7cdcf9b1fed51b60f2884d03cd51ae7708a5ca8d33b848355225972a2e5c8c19224a8cf3e447654e359c624cfc71a5465964e2ce2912c7012449518e8358f8ea8c32e2ca2fcb4f28322ddaa2ecd311a6a3f5aa2dc801045e04ec9705459a2ce515e6e492a0a8ab1c8470580bd1d71514e502906524424ae451485a7145537165148a2b24863714799507594ba41d28ead28b18c24752917d22f100141d653392cb14e241d2a28cb6d2711513e5c592faa89b1f3c3e4544b953638e2a24cee114ba29c2918c30119ce48c2a23c08b1ca5475660d8c2d20f64752a22c80d274639b27e5cfcb1009510e33693f89f9310241fc8ef29f973f2c4178fc89ebb08bc0d38f5ca34702ec8d1544188e63e22783c22f1e0d50fe8828f04a32f18748cb4fcf98464fcc612524b849e1874925880310ba022c7e74e07a4ea381a84ec74521d14d865bc8b8b26c242745cf530581024c12868c04f01464342a1ec2d3067e02bc19953bb847a0d549dd543b814a08c47d1503987f240e2a1cce311c6950de37b9206a86b201419f8feca867198c3c5543180fe36daa17c2470176087a9d5d3ab100550b6169833f22193f562908fd4a857200429d879526b14dc62de9370a85318742fe536785a64d9a756cead2611453e26b914ea837285ca0d4ea5835216fc11782209aef35dc75253c78a9614849e354279e9240da9b8c4b926e13d761258f5ca837488ca0d542589064c7a862c6372189508e7a091d4a26b12b489a5421a30636dca0fcb9506262e5aa0ec7930cb61e2aa0dcee123963ea2a06c6ad28193b6676c87169c1b35e472f525d972a2e5c8c1925d1d6149f69a9927ca0e30c646db50558c6e3622799c59f0b4a36e2836c10d242d416e31b90c6a2cf29f49f28a7ea61711fc6fa930b1b69454e08690069bbb0b4c7635137901a0b2489b4feb99923faa79dcf3b1c69487e3318551222946be31b91aea29b1a9c6dc53c38d5a1cf43895171845a45c2842d067210a42767738b6ca68b120c9a2507fa0fe3b2a9fed3fd21394b3696693c2a7134e24966914c9f534ff47d4921ea10b4e247d493fd210a37748a9916720b641b45d750b7a59a42da8c5cfa927fa462a8f5d3fd1f5247aa79cd3891f524ff48428f389c274e249fe8fa9210a384c82d8f3320aa454c8b390711c1938d69c48e34a0c73ea49fe9062a1434e248504ee5a7123b926edcfa91bb541a69c48fa927fa42148344f3b9f524ff479d505d9f524ff482e50619f524ff483052239f52488a910cfa927fa4882711cfa91c453b869fe8ee0a1174ff48455087a7fa421c5278a649ba34b346e84ecba59a3b2aa0cd38916c9505e9fe8a4aa82b4ff45245413a7122d9aa08c54f0f261d1432d8edca26b1cbc89a540d8cda50328b6ce5f22d93fae0258feaa28f178c8a3540f8e42135c386540d8e42135c8f1540b89ae17f2a04c805067e4482798d3fd27123ea45988f30a3ab4b3484091d4a80f36bc53354019002043c9708d0503d14fce93b8dc5239140166c192c920094e6e4068ec70356391a9f5cdf70ece22f493850759512294c83553ffa592473a92cd3911fb5496e3c9880527221e5492d8800a5931f3c03b88089a67203435c90d2a4f7106493d521b8a26486a9b2c66d0e1d3dce7b98e38a65f20343e8932e9a273ebc45f9392a1eb34140f54d039a0e340c7ee4cd18c7a33427b0c1130212401a8c6c80d0d724cd28fac411083247d440652cd901631cc20d8c74a1134ff452590889ee329dc7b853e5841a08246db519f90121ab43909014a7fb28fc0d48a40a41b200c5348a7524194c866a2880709064c829a5d0cf1009412e21c8fb09f3f4a2c60d4ff98cd219bc6da52b7869a4ada6d8c24726120892888c14b22213c0e6b88f02a13f14ec3c34f8fa0ca3cfa708c089058638426fec247261244f2955c4d50e4e199438752a789aa19bc9534f039b3a36dc03a81eaa3a3399416082f2a13b3ea47cb880124864bd490f5151887645429b4c247017644f27f7c7ff00e60d347f74d7b848e051c11980a5086e08aa716c247014a4792712cfa9132e46fc7125321a64245b28a8c0bb22a13bde6ce8ef699af335c7d4c96b017a25b29d5c08b2755457e90e8b3ca53719843338db4a27f1e4c3b64cd7932e388a668c8090e3a3a82934c809235a49a46cd536388724d429fdc5551fa9447611781a71e8d4de607e82b51ff94cde8f49336a45b200401b922ca44b0c4c37e9224a22b120c88a53d38ffe03cc9e952418832490288ac4d522294ce6184808120853bf65a28efd168d4dae05d924ea7c738e45438a9aa67f2d1499f8b46a7f34fe49f187ab1dea4dac3bf92d50aa6154499c93791016200411788031b021b4488e80a50ffe02f49fd808d017602dc9b1924f2532) (ReplayFast.packedGroup 6 0x153ca145071999641c26b5c9a901fe269a765c66323a71d148e94f919dd641e46e88f911c563b2c71e5337a66e510aa2ec6750ce64c7a9c4d2d71c5151ce6a49472a52b1c6439d8714a5274a4c6db4f37849608aa809c481202534c67ee8df70ec9514e96b82209c7719b4a4854519c3e306a9fec22d0455419635382b31e7e3714a349064a91f2604502948f1dc237249fe514da2d248029decb45168e4ef48a64da99b525062a44c0af1e95515659c947e9c2b3854a2a90270cc6524270ac54f1c29523688291d29c2b515470a90270e8a198c8e94e69848e39a270ace1510165154813948d101a200411788030832154ca4482d30872520476354899002154c4068803045e1c743319488a91b198ca485075a0ea36bc5434e15a8aa3854813948ca11300dc6d9548d8a9e5232a41c71d0cc61c3270ad4551002409c70a94830aa605140a0879321121d143c350898f26203472391030f0d361e5ca8b97061e0c5c40b54839c2a200411794830442069c9c65483a71a5154a418d869bbb20342088ddc9b0f1c7433180bd0e1952060d3836f06da520270ace15271934f612182289c2b200440594551c2a198c38e8d3d045e409c21c81a7084e1c3405e91d31b0e409c40094550cc6202c70a91d30e3a10e44cb8e23230a5054117870d017a2eac2138d3d15262e0c5028e2f215e505c8448c351b760514a448a6728a20b0488d8b6d18c238ec58d945328aa1c743318439100208bc4058d3d204e38548e9870d017a3ae46dd94511c76109c6989391204e0ef41df8f370791514e3c9949126063044a298d6717f61ffc87d8037252a1d5c91f8c2528de201c7b78b312711361ea4685531b0e35743ba94890452093c12194510582391c1eb810d22a651746f1863d260651cc6b58d671ada43f43ff8d9b1da207a4a3a8d7f041e17b440b923522720d248ed548d8cc65242a29cd870cc651cc9814e3b85822db45498a051c5e42bc84494170e3a198c21c89971c464614a0a8a6121223804400822f028a52245338a7522f22a7c71d8e270e1a02f40d382291b763ae450b87151756109c5c18c350076201c5988c111ede1cec3a0909b1dca514c01d8dbb053a0a84a46919b1a9251cc8fe5453a47e43bc3c993030e92428c5fd94731ace43f498087ff130643ec52991bf1f521f643ab906b20ea3094a298a9b21623cfc71c922726822c9c7919412a3fb03648ed5451a04e198c8e984110e8a069c3318eed207a360c3c990fb1ace4c0a70ac663204e44148e94d35953e38ea877c80128de43bca105495984649dc6125455a04e51542a794910cda201aa2ad455101a4fe44035455900e19b481394550aa65242a2ad45528e2201c400880b292a069ca2a9363100a010c1178fdb014a08a40bb93f91a6a409c1108d3d07920f2c70a8a051c5e285c50f923f084e51bc6868bfb175610445988a93163a42bc61a880314ce51444008d3d28de34d4208880500862c745c18a051c5e42bca0b908906f60ddc1f083e3184630448208c6123fa37bc5b692cf168a3fa49c48349282a205c519831124855146a2891bf14ce200c33694910a9615445fd8bab16622c744028b83140a38bc8579417211230d466f81970ae2169c2cf85a124023c5c7219009132e48241ae87411c464614a0a8a61212229d47009179212a2a7c84d8e3b243a2cf45a994132142428c9808ce705820f945b68c6116f62e345d19323251642dc97c8b9f17162ddca0c8b4f16722c9471c8a9b20ea462c390929928e6139c6f893031d3a366c88787911f2551465a28fe906924a7c4cb8e23230a50546089450a7f319b43a293f89f273e4c7994ce7a082339c967ccdf259d52564039027272252549c88807204e3d142a9866d0f053d160d3880b0822200440283b92722201ca2a822f15262c745028e2f215e505c8449027186a4d8c5d5866d014a1e24a488221045244146c387450e8e34f46088c611dda265c5b691bf1e8a092c1218e231006299c50b91850aa237c4a0a947314c2260c8c5909114ea41d4700917915422a6c84a8e3b1c7248745928f23167e504c84b90a116f642a4a0c8b31167236a45a78f3f168a2d1c97686a705663caca495495901a1d143368788a927371482e9064a13328cca0a54918f0622f43bf54519706505c8448c611dda5142950d17b254151563ff880728aa5244406874528853fde9c887450f0d524681388012922066c21c9368a92319b439091e90e1a02f426882471cd2154c74e877ea8ab201c4019455211a409c1698439220652442a9866d0efd5156401908d0ffe1c84403866d0e1a134405e92c506ba265c8f48bab19ae4614a0a8801045e2a4c58e880b140a409c61a8411034e515450b9077291a3a74a21877f25aa154c88792ef1c5208a460892090d0e090c7fb8b471662523c83a8a9b1c722c9459c8b4f28322c745498803140a38bc857941714c2299c53a9179153e38ec90e8b3d16a6504c5be90892122380484a9099214231840d3841117f642a4a4984271a7a10445338803100208bc5498b1d100a2e0c5028e2f215e505c844837707c2437c6118301245e00ec0878fdb28de34d49c48def16d9524e7768b6ca92310e40d38801045e38a2a47c9810ffe28144008ee11f5245a4792548da7224c0aa45c24704514236406874521194b361fc83f6a153))) (q (q (ReplayFast.packedGroup 6 0x203420890df207949fe404927f200533c64048cf124fe548aa93ca5b241a29dc8bc5525998232ec0408e6505f9548e6788ceb2005548615f82732081547e184808101e240eaa8ec4371f5d546e1399240aa33203435c8facaa2f1e543c055158e620cf46b0532b8d464caa982c0f1260948865349220a7bb36cc86693dcaa27265c8df9222a9c72c6ca71510fa20a443aa46c365291943f640486bb21f946761a1919caa23203473e8faca487490c7cb8800aa1f16fc7d94f73885a10cc40b54078462066c8f650638ffe01dc11b9372a12b260c3ff8997237e4252979c71f25e541d666b9083143e426483b8ee120ea294c8309063280e3dcaa86d2112875542e402879f2649542640687cf2a11478e32c91e29ea3200c0908f50aa1343247d655079dca428a79fc79d1e7d39762508e5ca77710949dd4fc18c0a14647e051478956451a7abc6171ead4c1e402872f260e20129b6cd9d26da36da759c72f08ee3acaa82c79f0a221d3c748550384a2200a999c80d0b7e4cca93cc80b024249e27f2cd251fc954063ca87450ec953fe1c9838d102d3f9668c8fe4a66b20342da9334a9fb4be4a308b9ea6374c6c40654fb8f1e1e2a95dc4db257553e63a39274a9e3055ca78515da2ba2012a7bc11503f540e61b29038a20306ac88054f581ee3ff2a79c0711fe94db6038936ca7770ec49dd4f91a0e63e5c84c53e5886e02949f2526f8b7e4324937536197064d8485e92f91c1e3e42a78c14f1b654f960a9824b1ebd4ebe2f693af27c953be882877ea9db444c9c354aba43a52aaa67cb8b164e533a670cce1045538963ff89831c49522614d9488a9d32d4ca0951d38cb6474a842cf8f1f064252834d0692109417684a905d29d153ae7b78b1ca9d33e0c7c7547ba8f62002a73c4370d722032992d3251f795396400823724c144f60de80b32279538e4038b311ede50e2a70d45d2921537e8bb91ff1eed5376148942ca9b7441478254d99a9e3ac2a1fd43f206d535e3749140a8af45e4a2b917b2131520621c822f290152c690f8e18a8af2a2ca2b94b0a9ab20144038a6710062ce4a3f90651e4e4802a66c61d0a9e53327dac73f0fd6188c7da54d3a2de4d72a68c22f22de38a2a67cb3928bd523e4cb948ea9632a2c8bc91ff296138ae7158e3ca99b181ca0554cb882a391c1fb54c99e9252baa44c2992911531e390914f278553168c19066a277200c30e85a92275498e1699262a9133d24a44531986ea0dcc98c52c183424b02a1bc7dd286d4e1e2419386a6334c6488e526386b2498aa1bc4ab286d35866bc8d611d413e6e14c8f9b21994a4e1899292a9872e7c70754af814a52baa60c245242552fe9b08e0e9b23051c6c854bda6822cf289dc8030a3e178c89d4e27828e4d8a8add11322b552861fe94a09da3225476851538286454aa47ca671006294c50b8a051302335c83b948f0ffd41b60a1906ca91f523c8358e26a4c7105493154bb8a261d92673c147223a211c67354b99b061f3c97254b7834e3aeaa5ad23f1b6d50264028291281152ce05e9398a28f16a48a385c89c4310448204e339c663882832cb1d100a51fca0c8b45168e419471854b1a486426279bc1a7045e4c2479b4ebb85823aea937c7cf24dd4e6e208939b1c9144ee768889522754b2e965944aa94b44dc43e94a49f5721f47d54e279f1e3c9c8ff8e271352269c79280ff1b92459a862c747218952be119813b1e6d52b67119076a9572cf4a54cb53282d529e16e82df2632514aa4fc2d3293d52961648eba9adb35b45bb54a387fe01dc0f354a187f248d281cc4072071527e20890369ebb04ec7ae529386320c3c9495079980a3064617907b1dd638ac71e946720f230ac5fd905ea93b0b046f782fca7a3136c93a911327a141d65298a5b20de41d2a4dc801046e07749305499971e2e8aa4bca29031e28aa84aca5320c23e3ca039220a6e3133c9b85487a90e200a713ca0510023e3c91091771eef3ddc51452c39846497c612534f8fd246da799ca291e6628aa985c4d31a864c2a6a6cd471a9a4d3a6a5cd471a964b0aa39cd4328e54d8e0d39362a75335342e093a8995f32cc6588cae9c0338047135093a1264252850ce01212938ae6e88e2a9c6737447195413a8264282a49d41316f9505ea098b7a9bdb37b4a0b50afa15e505aa0aca352829361620d880aa15342a4406536b8cb24daa7e4cfc910193bb6776880ca18b1abc862514f817a453a95bd2b7100935ee0d98d7aa4f749ec4054d139a262032990cd43264144563329114a7b74f6c400538388764e0a977cd4725dd3c7e78f8808a78f16ac9e35135a26a20229e2c0a127893a2e745880aa6c34d846fc4d5d9aba3612854c3ff1c7e40f27a2c03d01e6060c0268fd8a2530cf489451e38e3a478a823c06b208d3e8e11792d71f453b0e0378ec29e7f1ccc979510b8276442a910d2211e7d3e4e03a903a9f9b19b43bf4ce59e5e33947e64e39950e3dca831d0631c713e8e05d8fa2a21f1e4c31e8764a42708bc90950b789a213546da52f18e7a4bc2673c22f034e089a804c19b26d13c5e770906e99bf41ac6e28ee0a76f1cf49db53f78fba4fda791c71d0cc61c52913c439244d3e469458c03183630646168c2920f63e42913c1b326d144e69e98e64a30b4614a0a541996a250626bfc4db267535b65929454a853) (ReplayFast.packedGroup 6 0x491e3a292469fdf1ffc0788fee9a2f09c494ec30505f555b639e8f238d5a3c8a6ced3a91b694cbe26e84db0bf6394c402880727931eac9e4554180ee55029e8c4dd09b643249e886cf265d44e620882c123814c561608faca48f1f4496d53c99d3a50727ecc04d1bb1453e8a78fd910124db4401908d09ae4f943ff514f89ae1ffc9f28fd910121ae44064fd99fb2203426b93e50ffd3a561ad8e94a2170ed472791aaa01f3e24454900e9fb3201c729941110094db60cd8147101609149b684d70ffe3f6426e84db0426442c8a7880d0bf202f42fd9509219220249e484db101a137486487d1265e398c92393150ba244b29e4cd7127922024406880b1b0a44b489c808b083209c46ce5139a2721fa482053c9a79255b49b7841923814db605e90d909ae1ffa7ecc183009a03cc01e8cd31fb1442e8a7880d26aa202c1e285f9017a442c10984db09ba135c86495090ffe4cbc7d688091ae2360c6d693d326da4a741d18d1723660b0c6d9510b817a442a8a7c0bd028e10dc86c914f0ffd542640686b92a1155be40283b500863de26cecd9d2a6155b66c183d91f6d55ae402871d2649406680c91ad1bae3fca76ec66d1db93d2e96b8f4aaad308c48b78228aacf1f2c73151bd857a46f29ffc07703c64ffc1ff8fb0a20f150c8834f9381063e4aab2c0bd0bf208a2a03d40710ae51c27e6c80d0e8a3c4aa26c7e92899431633590c49f5720347d58ef2a89b1ac43a2944caac720048848fbea40720341b284351bb94a7640581210832347a7dcc8051f7240427d4ce7d101946ae09f91aaa837335ca0d51eba3d63ea440054298b7e50a29dbd3b7100d3e8e400803b247d41166d79177100540761b2880aa7bb3a1412380e49bdb37b451490af1c5e281450188591455545619f95149bff196c6ff4f3782763cda960c365258148e691c8804a9e353c49ee539ba7362032a53c879294d4d3e362934ea87b10e4a1e530b9a8e4c2a84fc7ab213d4cae9958804a3c71ab48f15039a0722032a6dc36529b54e1e2a69386a94b529440654b7a96e203275dcebb101952ce26b94b2a93f527c4065437a86e202298cc87f263153362d494cc9fef0ed47fb4cd199a22022769c80d1da640da96dc80d1f6e22ec7d6502fa05e200aa8fc0732a3d3b464018ed120653cfe3098f3ea75f17c49d75047833e411a9b8c6b326e1352e3678d4a9c37386c5ca4f919f224612a76c07524fd3b1665f8cbb2485407e6628cc12485490620c82f8a21f443c7b34e4b8a763c22aa7c04321ad44ae4048269060a3ffaaafcdeb1fe536b66c187d12592494a8c8d1911b5a557c1488805100e0c9c19583310cee022c8958e852a9e392c7499241203e557c14c832f1d89407e3ff872709ae1c5c80f86d1101253b473e8dbf1d864332762cec52a19490690486452482202a725d55f052220144038e4b064e022c19892db1b5a0a641978707203a411411890451c3a32d434e87ff1f46200429b929d08ee4b7c8c99202a03b557c148880506620c9c04592db1b5a0a6c14c9173065e0cac8668f9b1bae40746d6955f052220140a388011d8a39ca80ecfa1203a08bc400554f8f56201a725ce4b06620cbcaaf829b053245ccaa7822f1f41392e198832f2abe0a6c14c91732a9e3e841488677100208c440287ff0e4e11dc3cb8f88a03b375c0628e72aa9f36b4aaf829b053245cc1488805065605640a392111f3620046eb8ec51ce536b6aaf829b053245cc1488805100e0c9c197832b066219dc6d6808b1f36553c9b48db125b6375c0ae88011c3a03143ff872708ee407496f8e4b10021a748c992029c971e7c7c45191aabe0a6c14c9173065e0cac72d880aaabf557c4028807065e0cac19891911c96557c40287452ac5392e7259105048e1eac7e685530a9e087aab1c807051a0a4c19783310cee43fc7ac85532a9d557e33b832b065e557cab0c7452a8d557e6f38e4aaabb1d14997555b9b0640a2aa9d5531011543ea87880ca837506ca3c55598cda201a80bc263202d555e70e860b0449508e6148c5f28453f7e4058fe310a63f7a6c8c43b1b214d1e1d99346a58310dc20992c09c372e5c8c18e1a9a4f16d43e88fb6a473202413492391a4e3ffaaaac7ff1002010ca97555384ce40a2aa8c16502c63fca6e9c4291ba53cd60788f34a2db201c3d5916ca6eb09949ba4fb991163ee2aa7c24722e6087a999d333101935be0d485bf0b6a35bc401554d8f2a1e4c400954b80862012aa4c06d252d394e05e84d723b151ee40083b528f53bde77b8802a3f320343629333a66622fc8fc55198f9e546268ec6c725e1333e7738ba29ae3066c1178d70a4c70d741ac870ea71f02ec1ac82d31006091c9c792630116333c68e8e531b6d551e3c98ef4aa8b42647cb9184a8f3285c4008a031f2e51e267eccfd2069550e1e083c324694d5e11883ff034e4d5aaa0c1a707fe48eaa9fc0f706ae03aaa9ec7ff007e03cc7f84dff9bfe1e5c9af553b86ba1cf417e4e978e7a3a5aa9ccba125f153de0ff94f6aa6f430470555358ffe0d3401c8f68aa674a446d9804f1bb133c603a8cf128d954c6090825103f554be3ff923f1c9a42e2a96c6b91f3954ae6758cf0a5270c5c9495529a41219146e555238b6a36d4864851322b5474613491d0a6e73874302860726e62002764c8050c7a20143c98ec8a007)) (q (ReplayFast.packedGroup 6 0x265c71190832a8a4c9c4c195e6a317388c84155f58f5619b484e55e999ae420caf49544a9ef1ae49748809069a01dc045912b29fe53dc75182012a3d51e6a3c95f514c24c9c8c55479901a265c7c88d7b1c462984a3c908eabef2984847536da10a428454985452b46201a8c5d18b211f29747b84f638e8a3d8a842ca53100e57ac842908f280e14ec33687ab29213e469f28d7b2b8a280c717508f9f06265c71190832a8a42bc8439091211e297c5348a53299a260caf355f58b521814afa8cd71f22280c9b69118abeb571466b9082abe7200c5348daf200557c64018a671f06400aaf7c0f100e6034aa2bd3e5142e571450f880128ae35ec5338a74abdb29a440190871b5e423aaf5d08714c242428bcca6114ea45e2af4d4cd1306579e4cb91bf1bb5579672680d2a10b299c4019087211e42447c18a5314bd51bea3781870312361a7f2c4191015346e68d8fe51fd14b3620492cca0c3418484254e3a9c62012af1cb31167236a2761c2cb1d8540ae8158800a6971ffc7a9934b2041488603b83ff244157869648dad2aa636ca910c1ab24a542168429220abbf01dc9295019867a4062774cdb71c9a012c77455dd8ef65112aedd1230c7a5022a5ac80104d20ed4a5a5427a84e2032942c5f92509565e2d485ff2b2d406e3ff8477203557665148a2b1d8a16947e74f9384020c247c951b18352066c8d888029b27364c6b052e9a5d2575e9aa880ca62720341699312abab0ffc718c43706ca0fdaa86c4372a195066a0c8b311c61572eae58808aaa74f7caa955d388220bda6e9c40504720cec6e955d1852210d41d655cf86ca10dc0d392bea6a310ec9a84d6980ee35a2988c7e91b023eca9d9d3b311364c42ab1c8011a8e350c3cf846f2ac54cfe4d489a725ea4b7c99f55cd8bda081440152bf85824afa99ac80d0d624cd26fdc8010f2a37eaae5c34d2b01468e09d91a2ab9303cc01e80d2a09345bc82455c7827639da8d2c43b23494eb607893acab8b285c7cb8e0eab87549c69a55c1a41a45e453a943b14cd539e21d94e71f39514e11794529eaf3bcc43f8e749da3200c768861f1ead4ff612193fcab7f0f041e18816ab7b1c9c73f53fb8b764fea835c801021e34040f454ed9cca53b46db541ba83641aaaddc5572531392665c8cb3101a0db472455b98cee4e441cf8ef4ab6f48c47f154338a9650ca8c5c9970ffe46fc8c553d7846a109c1dc93d6a2030dbc8805097a12e2cc459e50c38822430a996c72709ae3bc473f932ca883335c83b4f27900a1c9c32c88051e4e45dca2053618f56201a7bdc4d70e7a48f28cad03d10113b8e72692b504e23b8aa20ce5f288246527c4cf891ef54cae99586a308e63e22971c6ad25c5383e50f9098a53b346494e5267901237bc9334e5d8ffe1c842688e5ca88f511c4014df9901a0b2498953e780ee079ca5193e6a033464488651198c3a446295bc805052e4ada750c8091d421c8c80c54ff8832202a689cd8526aa0f7c6894e79902e39e4a7f880a999f2e0c5b78b77171e333c8568df91c1e4a2c8599360a507375c94155b5828e02ec7529383100556ce1208249102d40161a69004ab6306542ce8800ab5f1bb4377900aab5b09cc6f255ab8b1a17342c755a990121ab475055a78f5619b43c155a58dc64fda9e1c7212785568e3d58e3aa00729d4545503d901a1044160903cab3f202c40683ff2b3e32d46589002ab4335aca2c55179d3a545aacfc80b101a069c2088eed06da4c22acec6632a8d566e3618df0a00720341609002a8c7506ca315455900e2cc47b79454ab1720340d9958aab3328a451585a10b4e20627eac7611fa940163e79004ab2f185c2fe5595a6aa0b04689559390120b041ff927eab2320040c180411b2d4f3e40280a91b3e393c13391209da72034a4f8ed30822202481b8721279e1c42ac7c5bf1f6d40a66c192c9205156361ab9378a6e3377c39086751c321c429d0c803082a4eaa72cc79328654afe20892be9dab3b5440652719bee49c445f87689da720342088ed2aaff12847775585ab0a02943ff5585842e0874ac2880b2afe200c05e880701763962680cd011a0a3f5a76dcedb100555feac2821d042e02f4abf93a1101202ec05280b70ffe4dc4404944d1b7e392440553a18176201c05287ff25e20874ac286c5042e203440584111da555feabf8809017616ec05e9371274155feac2821d042e16fc40683ff25c94dc63909371267655fa7e1c80108ee3f0a72cc66d25e238243648e58ab1720342098ed2a8b733146608801021e4374a2d552b901233b403a952b207556269c8879521e1561e9c8954d1fd95606404807707fe554aac2d5852b0202ec36292f1100d561605287fea5374a6cab04fbb8f22183439587cd1f75560e33690feab03202c406836f06da4c22abfc70f11721c32abbc7272aed55f695e92f0a48f491c406557b9cca49fa8f7c79f0a3247ba927c663249d385670a8fe2a46b19d46f952b5a56a0e2c1c892349f1322a47c45175a2ea202aabcc801076a060481f55779dde1c3a9a3c351268d553eaa7880099cf10dc6734ed588223b528cdc14b052e466aabac33d231d3d461228f509d673acc4025573a2de4d42a85c46f2a15468640084772341441e6a18eef220d35d636786d11cfa3d346ba54458ce619d4a224e979d2e201aab8ce9d21d1) (ReplayFast.packedGroup 6 0x36dc13895b6a3e72c94a2a53f386ae4ce2a7ac35729e93d1635286a31e8a4fcaa5dc80521fa202431e87dd0e3a1e4c74e94bb1b25540ea8191f2ac57430493154f7a5d244d285ecb83217a53dc5c656299706429c8518b8d1dce2db4a0b54f7a9ee524ab13c54f0f565242b12c9a9134e35ac2809224ac47201c2a795a2ac432cc440394bd20ad587e16982d721a5414e33c90529a6319b494a5315a5d24c5292cd2591a6136a65938b391b513ceea758f3aac3b29fcae68a7c998b33146618efca77b353c6a893bc9aaf35546ab93bcaabb32ec65e8efc9d231e7c7485207901239449035057a95253aca0b5617ac2e201c40685850afe120c82b8e7d2ab9477e406880921fa1ae48ef9508ac3720342da9246a84b585c4068803100e557436786d1284940468088804aaeb0704aba561988220b0476352878e4a4a1ab0bc1a72c2d4bce304879125e5585eb0b94af0ffd585e40086050a321e549245615a1ce36caae8c3c506ca5742ad4c71d2b51584e26d90f6abef136cafb520789461acc90355d1827e57427c6d4cd1016200c209812103663e32b08ce7d0e19449639395bd1de2449278bcf172bf94366a0c8b76a6e7287c9b955858366561486c517f86ba45fab07d58504554926400857924915836a3f9492ac171e4c74e8780a9f71514a7d534f8fa24d3aa0bcb25282d5826a358f16a82f53fca0b560786ba0d64962560585220ce486d54bb8fba1aec70c8e9d297535b69f18d6caa7754ec91e56039c9e0eb2693c80d1a4e3ebc36890c89b1f0ffca764d199a32348c6c75601a1820cf438a4ef78cae3bdaaf1d5e316ed57fe35c87c8abfb36bc9f155fb881e101c40b55f986ba0d649da54f38ffe03c4a79508f9f022e0c5c5522b80ee48aa774c0a31dd13fd63ff8f531fea4d2c6f59324aaf73564a35957b25ea490aaf3c5550f01515eaf88a532a4d51de40694772949363e17c887705fd3b8e771880aa32b360c3ee87d12329465e29b9196a0a35104a348f8f1662201ca1c933f1e61438e65890e320a1406e402901b1b1d3cf65938f3ca64f04749f8c2c327e13e4620383f91c6143ce879880ca5d708a442b82249def18d48635431900650c477b50f1900204fc1da90f0aba30ed4ae853bda77a201a77ecefd25d557d6a7b9412ab8b335cae28a049ab3285c6ac5417a82e53de5988b38a8f3051c117822aaaf751ac8e59072aa3b1ae49748ed49e131ffc19e8e869fb303cc7ec538b901238646cd4ee1a1da3eb40d4912ca3e7200c045912d10ba47ca695cd2b1dc1335e66b9099282a4e2ca205037a06e4414784557580ee55d2785cf8f248651a2af4cf1727c6512c6d795f2a6e742648b28e22a98304eca60518da8f633fc930550baa162012776c80d08223bb27e0cfc110013b867d38d2929e9562e40684372b1541de20981a12ba9468630891a0a1870d7439e90c2a02318f438e9010abef1cf4363870aabe7299ca3451b58cda46d2711ce23213250549c594ac9ab3462c50f94152b8a2814a5655c3a116570a906d06f230a4244af8920c999f333c4045097a93e202a6edd18b1bb5505e5aa9416a9272d54a49541396aa504a9a0d341212d53fe9a08b3ea43b487484b544b9512512a6f6cded14bd57066f68a60a10f37b484350afa15e297a8c2d0af14c141be8579086a3d747ac8375073a3d6297266bccd720e5420e66b90829c47388c83954eda9da20229e8d3d110194c46988880ca8671d4ca19548990de52228bcc5370c3218042fe51b1834e46c2987c80301164c3aadac43b2b693e267c48804a0330af480c55878f26561aa8cd5191019349e693880ca0531f3c8144f359e6a1ffa74ac24d1d294a1e3ed9286a68f08f49a3556583525592883cd45220d55261619548a6173514985555daaba20329d2c6b327493b0e05a8ec2a7df4fbc4065085816e0a5c0ad8fea9eaf3d5c40653d786964f5a9c3c65d270d537621a94dcab874244ae1520d9a6a3802ae1d5c31c0157ae29d87972bdb198c3c05545aa8a281471790af2bda55145028e2f215e57ac849920d2a8a57ac8509093100e42148bc8cd7230945e6400814722f2281471790af14c25702842c8072bd64284549866d0f56153ca48520d94a6297ca938cd7230957b6af69093241a281471790af14c2335c8c2517995264db45028e2f215e45e45498219042a2004119821b210a10dc406808b29ca07442d494ff03f61f440ed8043076a48fc6ac949b1b2e281471790af2be64f440ba9185142e57dc83b8ee114563b142d385a1231a1f843f385cb26e61ae4af4537390124dcc831951f1e163dda8c6c437101a4634a8e880926aa55ea8bcca6722f2335c8c2536d8a9e568aaf4ce551c1542162d48439087620343e887451f5a1c2487f55ebaa8a281471790af2bd646144cb8e22abe7265c7115545aa8a42bc66b9082aa8b201c8439545100e57cc52990852142424c54995e914a608c484290a11526066c9b6909328f209149f2880d014a53dc302853702a650ec2158431014a08c49f2819b0b5257d43e8880cabeb43b47d7880b220a36142e7808b24f217f4a9892b509ae07547a955e994ce57a48bc55f3900657b48509093152657cc53095f5101a3e442a295a2aa8b297c84890a12126549c54995f32a8a57cc99389971c46420ca2b532795261514ad15545901a))))) (q (q (q (ReplayFast.packedGroup 6 0x201aa85d19d067e542a8f9c805163647ca924d2492ba24a9421a961aa437432490d55d1a54a586cae8836510155746ae89019249255d43ee9477254a202c1e28e711ece48247c688072bb6196c39e8e93201a1de47a2913e9f1b3e34b0b55d1a49255d440295d1101555d6aba961b254955d640095750f3e406431e85190fba443c8828764a21f200428c86052aea1e7c80c863d0fba51dc92492a510160f1488785451abe3efc6f5956305921ad416f82dd286e53c48e493eb21c5558e400879f0c0a14646af9563254a068428c87dd10160f14887879f0c7a396c74890c9223e4b049035575aaea4064952880d0d6216d48695575900a53749245019a8ee492480c8808aba34a94ae8961aa8ef49249529477086a586aa3bd2a5100651dcaba880d0fd24cd2abad24928ee201c405957523f2576cae888050cb61e4c40287dd100616a495286ad0e3a4aec94391e32b5240446b084dd0d423c3c768851d257947e6401947723f2200428c86052ac64a9495d926f226d47e692494dd100955d692488072aea19648fc5575a8ee202caba92a52492201caed95d1100a1e4c40280a70e3a478ca3a84d71e1155d6a3b88031002146430292a5249247e4ab1879f06ca029c95d926f29ba55d4ab551f9a9ba2012a3bd47710064a948fc924910120b2419e910ca8ef492414c829b1012200c952880b0b524d3ca3b513790160d946ee9248a28f35548a35575aaea44da924d2492056198c2a79361292140ae9529249100e40ac26e84db0cb2444c9e4502ba492201c32c92a5205638244068f7b2b0a4a927bdd249254a201c7bd86591c12203439e8f99100644ec2d4861d086e50948da94d722d9561621b9584a8ab2c94a2a8b76a057492440086050a32558c3318545205615ec2bb95710b66584a95ed2bd229236d28a0c7e322814926924936d100d492695292492c35444e889857f0b023a5a924c4372492201440590d106ca0ed48d5828f2991492621b92a5100e4924401880b06ca201486896190b524d3c8628e071b7e4e6ab0cc80b2492200c40492a506ca16a49a796189bb34ad46ec524990160f141b28e71254a201c39e9209100214643028795100e49248da54c9886e5322739c34d27d9340e01b8d02a54b4a94739962310160d9440685b5220a39b4404933d2c4639cc4058365101a16d482c86cf270e1b4488485190c0a4e14b118e731016201c1b2880d0b6a416436786d1220a4e1c28c914f224e3e542c1915aa70b558c815857527094cf640290d11e424cc2952c7ff270e588c739880b100e0d9440685b5220a135c82c86d10d9e4a94893858326794e1eb118e7310160da41b3930906ca20342da87d1220a054c4008e6d279a4164404935523824e1c11995232c4639cc4058365101a50444035523900a0d348688043231a4cc4726806d01a54e1eb118e7310160d9440685b5220a39b4404880106d20d9c98487ff270e2014a8c8f2126614e1e40086072c46453c739880b100e0d9440685b520b21b443679113270e548c2c185fcaa771964393870f2a764a8c7324e73ac46054c73994f72ab2390c9e89194aab350ec4014e43a9ee4f94b11500b900e402c4598e42a9ef53dc8ca9559213a1eac40354f78ffe39cc4068807101610449698ec6a32b39ccb1181531002453c40583c5232a53dc2da94270e8a0ed440383ad0cda0a3c14b93cd22e653343ff8233277e51ec02180a52b223fcc9229199023a05cc670910aa2e7202c4018245024245cc0458f2ea26b202435c9134a84f53dc4029411100d53deb11880b078a20047398153101a1044a7b83b5100e0eb41478297284e3d2496994af0ffd53de4068e731016104440094f70ffe069ca5754f7900a52dca7b8ec69ce7086473996112c4610dc9e84e73a25a202ab08c2192c2244b44055611ac22201410996232b2239cc0458fe5043a0864405927b24f254c41388d091b6e33bc67594cd1ea539ce4018e732c4610dc9e84e73ac4610dc4018e732c4610dc40193271b0a3f32739d38d10114c9eb0888052c46200c405821d100254641da8213078a054c99394cd2aa95466027919aac23588c21b880d0876087410c82151016584493d8419100e09c493c9519101239ccb11914f087610dc4069611100e54644048659101610641e2821d085610c410c82150426054cb158219225a588c21d8659086e20342da8607265958ae3ff8e112c5539ce40081210832022c89681fb1ce634247ec9578ac23588c21b88032c224f46302880d0b6a4f4488c4e73901a1f442da87ff1ce6135c393849f224a3bc46a28ed7224e17346935611ac4610ec21b880d100e1964b0888030b6a20048a791df10160f1410e842b0862086410a821302a65524b158d851f9958ae405962b19fa045c7b082731d164ad4a99562b9fb2202c7328ee32a423764a99804f1b7e4c9c6db962b260a56f41ae9576ac23200cb11843b086e20342da87ff0c0e201c32c932ca54b1b447fc92a4a24b449440352a589ae16d436886cf1cfa449c2c385432549449626b86590c0a16d439391252c22161c883562ba60a58ac79a562d8e1a39fc3679112a65b187499655799c9a3e4c6db55198b6a1ae4a8c8dab0e9e4992878c801008604fca4d90f12af253b26d0cda10edd4c9e8e093271a3d52ae58d8805100e2cc47b794aaab6f) (q (ReplayFast.packedGroup 6 0x47dc9fc8e81101608bc0a38e29034606a41da90e729a24c248cd90851f4648bc76080d901c2038c73281bf0386410c81d8d13280947de94091f71005474e21d91d2a3ef066c9b491d6a5031b1472087e90d8a19b43d5874523ae02ec940877f0aa6152c2a88f071d4a47da720c7e90e8a475c7ea928199ce56d47d94ec3900e3a0440052179c523b049849217023e07240fd4fc390023e5c5018a1713021ffc79d90511e4a2c7428a85950f3e3f0a78bd5fb2ba93a063d587450cda1e547405501a9be540478b91cb23d5474e3d591d30e8a08bc404833903363b0c9408553028a050496b8f0d1eb23fdc720826724723fb477d81611e053f5621c87450fd23f542a585511d06412c7d993110b8619ac863875f26053f563a287ab29223c34338866b262236047418fd525b53cc63ca853b0f0d3cee59888071e763cc2995c807100a4cac3d58eca9bff304485a532ba656066c40388050cb21ffc39382471bfe08bc9c192eb017a56f477891a69bff4cac0cd8807100a1ffc4008dff0ffe2004953880508ee1e7c12386590e4e10ec05d942f25d6555c2a992d126b23a3a6ced2a71b39469e3c9874527c1406e3ff8801254e201423b879f0cb21c9c74d85151d1f3a3c268901aa6572dbc5498805100e1ffc995822f234e2e0c79391f316ee2e2c76f8809234e0af421d8f21265608bc0a38e290346433486d83350176088c12691711ba62e0c7738ce716de420c52990af2b8a549c5498d352956455ca6195c321363b948538bfb215a201440387452352202c608948f253e538a76fc7ab0f26487c76f9433249d3b7e40286590f561e4c90f94332b7a39f46da92c50c6a495434390caa49f39f49274f2794a6571452d8a6714e2200c4028a170ffe537c9f194411e4e1e7c50254e39f3e538c6168e3728463b7c8c051a7900e201432c87ff0e7a1b14962880710061fa4362932b19ce2014ada87ab0e8a469ca0e532b9006201c40286590ffe1c9c99588010f3e11dc95391331b463a346dc91930a2a3e928d4c6590f5646a2746d3a91d193d1e1178f46aa0357f4a6f4e35a5f654e48c18e351c6d475e36292f09d1b3a346da4dffa54e1964ade8dfea1e7215c7345079a16a41e2ad0ca531f1e5684830507f964a2e0cb1490bd1dce573c5c59301264641fa8fbce7d23ee510aa6fca6714e2200c9f194df2bd1571684195c49b5720343678daa9cd739ac40690f30d72475a83fcf9f25f641fa879c80921e601cca8082332562201c735880d23ae1b3c368866d0e8a1e4c9f052b1900a010c1a680a501e2034a879c80921e620141a69501008639ac406880723ae1b3c368866d0e8a4ac409d880b024210647a083b5078a346c86e947b0f2a4f827a0c8071cd620347a08745288543ce735880d100e475c36786d10cda1d143c993e0a3af39ac40687452a0208cc09d91d721e53d06735880d0e8a1f44a80823302764b6c8ebc0a523ad41fe6168c031832508e9459422a56339ac401938d25614206a9c8c03183230bc8408e2b20fe3d04614905f298a5252958c803100e39ac40685af0cda1d1487986d10d9e4ac4735880d0e8a200c2d790f326aa20248b592492a020d34aba8ce52ade43c2672ce6b101a200c9a793f9100d4ac6402879327c155d6735880d0e8a200c2d790f30d9e1b44403866d0f264f828b5ce6b101a201c33687950e8a4d7a924ce6b101a200c2d7924724920ea49fc8806a49349248b5950190021e54a809105100e19b49af55019cd620343e888010a3254043a287952aea36643688f4d1dba201aabac80b1cd620343e888010a32540489187450f2a1dacaba924927de43cc8768d85035216e42db8803048a04849588ce52676470c7f092770a763bd47408cd307520e742bd8f651f8a11bc8dd5155815e45bc6d98e0322a951de4cb91bf23d555d60aa8153100239ac40687450f2a3c344034ef3884e0fec7795019901237bc8e38ffa9c673b5471992a5986a41eaa95cf411c654bfe5fd91809c674be47194dd9a92a040494f5035867e47ec1994e6ba492092c0528e6b0462399a735ce6b278a0544213842f1016104486f90349cd7492412580a51cd540d6405824b014a48541399159206a3762a74d4e92bea3dbc97f51478a76568a81ac17b02fa40d26e8c31b063a205a71ecb6f10124beca9c8b95172e460c71b831f1e16538a6edcded1c5538ce6f68e32a3ab429c5c5930128ce47528b2cb8b277a517a711ce2322ca376a859d0a329524c048ab91d5a1624c8c8ea4eeb98063baa84dcb31100e426ca75921ca8ab201458d94549dbf2e7c76f5415943e505279ccf391855417e82f8c2a9c3f387c60e528ba51642ca775d28b1839519e5c78ba4a14f2e348535091971a2e92837d06f2121421e8439090a117422c848508198be420283fcc5f20fd41f6630907ca5f331848404ded98c241fa709ce131bda38bc50f9441282a296c7b88d3522be52a45c68ba326464a2c60d8a7127c62c9459c947f16ee2e2c5cf92f9180630646178f4128ce421c8489093243a3b948519301216a3bac71e8dd1191556deadb880aabc3360c3e795e09a9f353c8a34ce399c633a4a95532ba65620129a7c5af269d48ae9158808a3d741cc8f54dd38766374a985c671261541ce66b9072a133092c90a8f5e9bb7376c84c55d19dca4292924d24926da) (ReplayFast.packedGroup 6 0x397488b83651015485e0459216a22f20344018415034e4b9488b82d905b6484404582471c52072c7e84e5d900214ec3ff87211c9640dc8828e9d0e921af4a5c84a11cba49a46c48da51afa1d648c98dfaa7134ef49608803271220340d3880b1c920dbc6fe5389845e20340d3911705b20b6c9c452c1a582563440387ff29ce4b049de880d100e1ffc405836508224b4c763504d9c324132960c8070f56153c71d50579662201c69a915f20ae52a49f1961d24014b7e4cb95e92a0226a44d392f525be3dda897c4d7225d3eee6d48b76a77b1ffc40393bd2b1a3eec3a287ff100e4ef4960930b1b865634a9687cf2bfe06a42e385c51d5e3ad490290c50c6e35344059209248157feac687cf277a57fc6c287ff1006201c2a787ab2a5a4eacac693bd2582201c3ff952d100e200c3e795ff1b0a12042a787ab2c3e022c1ac924b1bc6163c6b195af0f9e57fc6c288070f560bdc904900aa757066c9d552419006106404583591fa649046e5907123594b069de88072b1a1ffc9608fbb8b7e1d143e795ff0fc218743a2854f0e4219b47dd8edd28161e343018ed8a583200c9de854f100e1ffcac6952d0e8a4b049de85f5277a201c7ad93bd100e1ffcac6880b1e7e54b49c188029eb7153c3d58e3aa5834b042e385c51eb6484c9c18800a58354b42a787450f9e200c3d595ff1b0a066c9d54f3f8f9e1d14aff8d850c4254b42a788031002182c7b18f3f03361ae42fb8edb2856434c960938f24fa4d4c3ef872d1b723adc9d28dfb0a22484a9d5c0bb10060d6404593ab1bc64f742c44ed989ae1ae476c4ef98f5614ec9d953bdab1a201c3ff93bd1df21eac3a28f3110024cdc68b86b1289a390405d85c30b82483c7524d179df24fe44034ef99df256349de8ce70d724232909c7451d6a41963ca935e9df3201c7408800a77b200c12393bd1df2201c40190652426154cad14ef9a0ca4ef49c18802a67f1d1479853bd900e3a0440050659006563440387ff0d721c8474093371c16200405e81471cd14cde33687210d72475c99b547f932e294ca3f90652aba4ef4a2c5625932e26043ff915721222e2c5bb8da92c4a41827abd0ed100558b66b59060a42f091c0cd92169d67201431e879f1d655636403958d2c5a1eac2a78e3aac5b202c404962d101a0b041ff8411034e3d5ab16d58d100e58b43d5854f1c7558b6b16880aa84730b4a11562d900e19b4b168803048e066c99f88090ffe3be499f958d0ffe135c40488072c0a382277cd0e71e42022c20c93e91fa636cc8428ef91cca09c468b924126aa581ab16c80b100e19b43ff88072b1a2024ae7962d0e3616fc30e84d70a9e50a43018f870e823752b16c809267e1ffcac69605100e573c2df861d09ae58b438785fd0e821cec3018f878f561d143c58f872ace3afab02c2bd0876581299fd58d100e5044402553ba61254ea832cb31163a571452d8a7127c62c9459c8807142e51fc832933f2445563640588072b1a19b43d58c3523ee20340d3880907fe2dbc4c0908314a642bcae28a932b86549c69a909b1dca2cc452d8a170ffe4cac4028b1d22be3b9c77682c11e421044882836d06de437c5fd8fab1de637e472593091b7610bc5d58801140a568c77a822f25ae00eca20854b272250046718e67245e3f6c77e82472952299ca6f90a5164a5354abe913929da4934ac99041039e0de453e8997291e308c608914d199d4cae33687ab101a069ca468eecab1b202c40491f72b9e2032828c22f20a137be6f783452b1947de8fb88070ffe4cac761928127f220241178ead1016201c3ff932b1d8647dc94093f9045e2024873905118223dfa756c8030336091c9758ead1015435686a8db2a0a3066c123906d26124baa8a6ca17229a407c828514d9662201c50b9439229a41427bfc7ff14a6571452d9083215e549c5498d3516de570c84d8ee526563b0c8fb9281170620247738a17100e3a04502944129be58848ab90a327f210ec5d593231bc2299c873866d0e8a339c1da8147045e2cc47bf81a922de42147d1922f1cca2fec0e281bf03863e7c53e927f26b6344c4cb948f1b522ddc7098b8b163a4bec3c995bd18064f8460c9255185e508ca94808129293dfe598908314a642bcae29527152634d452d8ec3142e201c7408a052882537ca5e8a6723ee1ffc5b795c321363b94995928127f219b421d8bab10123b9c7bf86cf0da2469c58e8997291e36a45bb8f3922ee47fc9618bfb20fd3ce65fd8e129eff1ffc52989812b8a296c84190af2a4e2a4c69a8b6f2b86426c772932b1d8647dc9408b8310123b9c50b88071d022814a2094df2c42455c85193f908762eac9918de114ce19b43a284310856339c0a3822f166243b496296071b061f343e587410e7650044cb948f1b522ddc5c592fb28a242d47bf8bfb18063ce460c8b1d185e508c9b58c23184a461caec8f0104521dc47928f3b048638dc94f8def26f24202709cb77166252f479c907f197a3304a4a5379868a4de279ccb8316ee2e2c97d8b31297a201c52989810ffe41fc6018c23184a461caec8c190ee248047928f391c253dfe3d58a7d14fe3dfc795917723fe4ae41038ebf1b9e37bc40b834526f2459c9d7826904e20ac435485a31fce497c8125281900e4a0440191d323ad3ab6401808b048e439c75651f790123b0c99588070ffe))) (q (q (ReplayFast.packedGroup 6 0x57ac78e88029cff066c9604f1d901a1d1478e521f817a135c75c51a597063b9c8ab55eba58257ac0d3880cabd7201440394112bd6201c9fc87ff100e56348d288050cb21c9c3c98745243e3b7473f854b1be239f492a8635258a1a1c7dc4e4b8e8a5672af5d2c10352069c0cd880d10061fa4362936aa62320349888fb2a6d720343a28fb2a5832014960936b101a5044403536ba5822034402936b100257ac960880d1c961ffc776936b10023c54402843b100e563432c95bd1b3a44b44054e4ba6d64b044068e4b26d6200477687ff100e563480d81532afd3c56402879f0c6a3c52988c8bf1f5d4dae3ff8eed100e2014960880d2b1a4dac32c86d10d9e1d143c993e0aac31e4c40687452ac21984988562d932e3b14b16535b84e247049ad8dca9f5b41cc5384eeda58220343a292c11dda1ffc402959d1f5a1ffc40291a1258220347668eed0d8a1c9c3e893971de21ffc402942f1d993bc640692db28623bc49d14fad901a1b143e8843b1f5a50c49f785b70b724e8c77792550dd64b12766d2c1101a3bb49a788029ddb4b0440687451dda4b044068ecd0ffe20148d091352b3a10ec40393cb100a4b04406959d0ffe201c32c8eed234244d439387d10b5e4c5440590f309aa47ba879d2632a3641429e5d3cb017a43ca9e5c80b0cb21c9c93193cb0116091c20c93e92a36511ca9d4eeda58220343a292c110061ffc40288071e3b487c8f74ecd900a201c960880d0ffe46849fc8147045e38a29cbc0bd272d47be40685af0fa24f1ca88542fa6d250bc6f491eea94f0504a5351a1a34220028f7d1ef10014b063ff88052582202431e87931d9a10e421b86631e3a51cc98152c1900a3b3488e959d258221fc776880aa23b44143a28eed1015529677394989d9b1ffc766880b294a447440282d32406440cace511d90121d14402872f0f26198c88e54a59d9a202ca5291dd0e8a20143319546a3bb202c1b292bea2fb57348be4ecd900a1ffc766880b09ae1e4c33193670822440c8ee8ed51d76579c3c095bb1011477620884d70cc64d9c39391dd1de256f44048df52baa57b2766cecd27365414402822f0282529c0a391030cc6551a9cdd39b2a0a3b3440594811bb94e6e3a29505100a1e4c76687ff0e4e198c88e880b2b9e4afcaf685532901447640288090c7a1ae43e78d92aa0b202ca8288051d9a4474331822f1c5205140a08de72735541688e88050cc6558288ec8050cc61ffc766911d017a541440592e71da95416766911d017a20148ee88092b9e202aa80ca0520e6294ca804ecd9d9a541440287ff100211dc21b87271d92202440586631bce3bb2766c80510021ffc23b8ecd10121cbc7644ecd901654141ff82c11f55541640087ff2a0a3b34725c8012bd62012766d5cf1015541640288092a0a3b32af5c7452bd555fe70e860b1c513b3640288091d9a55fc98352c1886e198cab0549d86ae52729b5d36b2b8d4c769a1931ca77b2e2caae945ea16720245b78ee72165571e11795c6a4bb33a46db4f0b8aa6153c73453119dea199c98853499db636daa18cd451a8613547be4edb9006091c0cd8cc119863b6c4299430a83f154c3bf518394a6460ca0f93491e15537e52995c514b6285c4008a052882537a66fccc519bd4d26b0e934924b9563652989812b8a296c84190af2a4e285c3ff8807166256349de880d25822a4c0d395c31a6a426c7258439086e10bc2138bab186a19b4a398997213e2e0c8a395a3100228142a9854b0aa237c4117944125324c0c70c92ef25be02f49c887930f1a1e449628d312c0e202c6088687297a53a47348805163a1d045a3880314ce523cb148b25257236a4a1c90bd16f252fc5c58de1217e10445028b8314a64beca28907920ce38dc5b683ff22720b04a92906b24864fd46b59068a17f51bc85f90eea13f1ab49784e4b9c964ef44068807213e531c40592c119ce2004ac687ff1df21cf43568721101a0d9440081a71daa573c72494b91da60b6c93e80bd24223af4a1554c7a5824ef4725958d213e201c3ff866d298e480c40554c790062034a6383a7222d392e96093bd2b1a201c40681a71c9608bc71485532b45392e40681a71c95427e403958d277a203496081a7213e3f247258b311302420c52990af2b8a549c5498d3514b6285c501944110023e5caf494bd2b86426ca7487ff1d662eac9c48bfb17063be44cb880b0822392476a83652b9e0b6c9728b6d2422588490b8e29214e58945338e1d03964c049919469285629f4ad08eb11b522ddc5c592fb1806387c6ff8c11183230bca958c2920be308c61290670ee23f0c71b4e4b8ffe2004953880d0f5619b4725880b220a10447768e5c9f934ef440692c119ce201c84f866d0f564b041178bab27124ef45fd8b831302420c52990af2b8a2a4cae195271a6a426c40681a71662296c50b8e290aa605040a28e471f92440c7258f05140a201458e944122be4b7ca748b252c522ce4980880b082239247d594b725ae37f41fe8b6d227a299ca47824d048651fc97690bd16ee50e49918b8b1c6e54e46018e1f1bfe47c4719509fa77a427c9de880d2582069c7839319212d3c1e96093bd101a201c78385532b45427e400909f2406202a84fc80d05a6201c8818795213d4e269de92c1101a200c20a94b7271220043ff88072b1a4a9c0d387ab0cda) (ReplayFast.packedGroup 6 0x46145d58c35085e109ca2e8c111006299caf8920d1a6a49b476d843726da589cacf880110ca571a936ca17288249b426890b7132e3a74981957b2b3a4e449658b1d26822c94a7f95f521464c0483d880b1db6104450288012c4e4b04020955d1c3218dc81f924d24d541ee9fb8b6f282e46949918f9f216a41f47158ded20f630b4a4a93f3253d49b650294412106335c8c295f11a6a4834533880310163b6cb13913925821ffc94c926d259651ac762901f1b1d49b65b7962717f63b9c5c18a05175630449a08ee521464c04aae926d19825254858907d1c5637b483d8c2d1f3e4c8cb1091a4a4db202c76d962722722e0c5d58c1113021ffc93690c31b6e12042b8923d25ea265c7e78a2b163a588482e8b252bc647529fbce1927ed55765d596271822202c96089811d8a55746b58def216653fc593899720b934f61168d3ca7ef18dc935830b27ed49b620890c31cca49b48114def9e0237bc94f51ff94a64bd48ff9462a7f71d2429093fa9a3b10dc21c8d1d25e2566cad1545d9db6589c40584110582069caea911d28ba3b6cb1381a7223a563440584110582575440395832b3e571aa2ec8010f2a14ec7868806a0ab20243ee9054a35f20248d7945d23d24c7ab13d627100d545ea3991e9260551366c0944cac4f1ffc76d88092c4e545c29d87ab034e202c33692a71d023d343ca935f28e63a7281bced5206d3d3620882d3240640daa8bc66d0f2a10e421b94732a2e3d3435b8747258a4bbc3468788aa2f19b4a39951708d619b4a3987950f063c34a8b874909aa48d43479370ac4f2024b138e45276e20048808edb1eba5632880c66d0ffe1c84a39958d25823b6c3368801045e069c673880b08221ffcae3910128b604ec90f80b701664c24931936721be37048ac827324625624804cdf12b4d4ede76d93b7086e4db29dbcedb0ffe19b426b9367034e4edcb13880b0822200480488091d8e50347248ed506de51cc79b8e7ea76f2024b1387ff2a5a2004a06cedb1eba5632722d6271002202476d87ff1c8a2024a0687fe9c8b39140d395c72b19589e76d8801201220243ff9627276e339c21c866d28e653848d7c8090fba1adc8d753b7a99a1ffab13c80b1db6104440090090ffe589c3ff8809095a402486287dd25b2467c37387ab276e4c7ab13c1a7045e53346738e290282051472393f91d8e3eac86f81df252d39fe73f9626a9c31eac6f894e0a013201c3ff880b1db6202440190092a0606cc8968db1086e10e4390824701164fa498784130cda51cc95186b71be2568a951c4391006022c0d982470ffe382c9869607017a4a8c8bf8d771c8e3334ac681cd1ccd36c64019503048e202c04593e91db606cc9878809100e36c476d86b910061ffc39092271d0220026d8ce491b6207347a852278366489c9cb8e0aa0133b6c40487ff201210e484f8806a013201c3ff88091006540c76d81b3201220043ca82471c8a089470e8ea71bd24314788942b1ca2366c3ff880b1012200ca818edb036640241238e45044a3874a158ea71bd23c44209927d0ffe202440195031db606cc8048e81100149f639086ad24fa360c9894d9b8d5a1c843368d9b2786138c85b85111d35391605d80bd0cda4f0a804d0090cda4e5c9e15503900e202ca81880301163b6c40584130ffe153c3d581a125a6091c7228e3b03ae38c2a81d5032b193bfe5148a2b292e3bfa7d8c80d0f961f7c7d84edb9db656347379503101539be73795dd101a1b149994edbabba586c7374cbb99763b6a737d5dd101a1ffc73791d7100d39be737958d100e56d440695dd0d621ffc8468745218a200ca6088010f2a511440187cf0d6246c48a854459e1a1504390873d0cda42dc38b4e6fabba56d43ff8e6f100d416e334905a9cdf1cf440686b11cde511486290b725c551164068745288956d640395dd101a56d48eb87fe9fab3fe496355b5901a56d43a28fd510021e5429d8f0d100d3f567ea93dd298256327eac80d2b6a1d14aee88030fd23f5440087951dea1b149a193109fab577440693dd2b6a201cac68fd523454f7640695dd2b6a491c2d788030b6e16e43a280bb100e1eac75a92d506b2022c9ee8e96a02b20343f485af262156d696096051011511e6e2905c9cff19ac338931f2b195776403880d2bba4fe2711ce232b895776aee8e7f101620343ff94471cfe202c9c6880301163d44403880d0e8a3a0473695b51001511e35c8721271a200c20c808b048e066c9879447100e3d443368e0b095a1f549629607017a405495193d519963db2aeec80b1cfe577440687cf0d721d14770958cabbb4b04b028e7f0ffe20343e786b90e8a4e34aee8e6f23ce200ca3e960723d236d46c2808b1b9618dc9048d4a9cff201c40693f91cfe563440588071012203496095191d02200273fce7f101a4fe44034e7f9012202c73f8dab299a1ffa73fc80d0ffe4b0473f90e71006022c12393e90832201c336935b20a24b048429348a0a33c846d94e7f900610640cd94469b574b04404880b21ce36ac4018e7f20a220026d5ce7f2582202440685af1b5620040a383b51016439c40387ff0e8a19b49e391ef216e36ec2a8934510023c8411790d49cff201c740880c9ea3200cac6819b1ea154668738f212a32454e1b4811d0346454aa8cd3092a3236ca960d2c1034e39fc40388050ffe)) (q (ReplayFast.packedGroup 6 0x526e9de949b26da201aa4dd48d277a200c2d4861d278e203421b880b100e19b43d594f9028e0d940d3949b25c953e687b94f921d14ef69de88012976451c40353bda77a200c40694532b3e52ec11981b3048e08a42a99224a77b2034a2993bd1002421caf8880b014a201c68e8deea10f39ac50b89971ab2421c9de8a05295a4dcca469453069a02944008043046657bcaf8880d27ae52ec9e38f8315262eac5c18ee725b22194217880b1822201c89c84112b46490c5fd85530aa251ac7338d3d1a6a091c7808e0114ce51249f193411e4619b4160929928e642dc74e93f69e472dbca839301216241f47158ded214e3e7c991962123494b66a2993bd014a20046f7880aabe3514cacf93bd100252348ec9452a3d747ac9f153bda976451c4035453901a514ca5d90551002451c40350559006091c05282331cce201c2a995a29eab20247aa8ff121824152a29c80928a639aca5d93c7277a20047c18a93101a46fc05295f125b2260c79193e32a26299c78595a3100d3c8e403880928a63e045b6948d29761f74af88f23163a551454991bf132e4ef45028e6b142e38bca2094152b824f1c400823300860294906919f130641cc69a9341282e2034213842f10ca304440586ad1f6a19b439e94e12b464a5438a85ad0aa6430438f8d3d04523fc49228dd9049e091c8a08a6720ba3cf45fd9412a33f202425690b7233e1b94af955f1900e52ec40681a72be1483640486ad0ce64bbc31b86e71d4147ae8df91eaabe3568c0529130a8a7201c6088bfb1cd6285c4cb93731ab202948df94bb278e4ef45028e2f100208cc7c1880915262034336945310ca10bc21395a30aa615441148e19048e299caf8920d1a6a43f458e921d235e260ca8993e325f1514e40580a5277a2004a29880ca5f32e0c5b68bab282e3b9497c93011e7a417451495d928de354a8d7c80928e646ba87ec79321fa4c0aa29c1a7278a3924a294cdfa8be355c66f5225ab46201aa09cbab2ba25264a094f2390121ab466886e51e454be65c18b6d25f220229dec8072976451aa09d301282542465c18b6d1012455c84893bd2449356e6089180a907393c94654bb901a10dc40581a71daa392416d9211014a08c4110548da91a2024a5d880d0d72520aa5dd48d100a52ec6ad81b3291a202421b880b2a3a520aa5dc66329761e4c2a895a7100d356ea4688091ab6203435c9482a2cb2db4a0b918916da20248ab909122ca3ac26adcd5b1006523440488071d8e1adc35d94e09d8f5234a414d5ba91a20246ad86b92905356e405841106ca10dc6ad92e91d8d356ea469483900a202438e8663290652ec6ad8ec8a283200c7bb91412b313eb635687149bdf20340d38fab059a37baa46c805291a392c7d6948d100a198c40681b3223a551aa46cfad10162014ac58807291a35ec052824723cb1eac3c987450fa25044a19941d23ca15440d49510a91b3eb4405958b100e3a04400558b901a0d94ac54fad900a201c7d68e4b10161eac4028663101a52341ff903c9f5b2014403880310161eac7d687451cb21544ae791ee9f5b202cae7880caa27265c6ac8a172a263eb48e59448a8cf48441104fab901a0ffc0d38faaa89f2e0c773944ea11f52648479466a4cf01dc93384032031405640686c520293dbe40388051ede2dbca308e3c9efb42dcade8f7ca84354846d9518396da460c4044e29845e051c71452018e421ae47055169a2d24804a1094fc99bf3eeca2f8cdf1f1d53665b68fbb1716536297bd2f7209a36d28c1d1572122460ca675087ab82421a9b9d3732b8157ce39086ad0e2157f6b0495fd2be6512aa53d4a7223551469919450a9b32db4a6c54519bc25142a32cb31100e5194a75528ba5163bac9e04d53a2ae504e85893231f3e4f0683e90a71bda38aa79ecf3d21b14a6621c9298a14b42949e09412a9b353646a98e349f772cc47dd54d996da202497d94d91c6b2cc471a8806a9d75834a759418a8a3514485a907d1c5637b497f92a4a5f33b9498091879716461ca338cbd19824c8ca4a8f9f25164be48538ddaa30f2e2ca3393231f3e42d483e8e2b1bda429c9529187290a46029b9cd5923164dca952cc2f25494be661692f8a14f30b495254ff964e53fa83ecc3520f9504ea0990a69dcb3b9485350a5a8264292839d0731ee151aea358f70a8335064a49555faabe1ffaa80d501100143be40090ef076e361aae1cd352b86426aac6d58d1006589c76d880b26760b0483b533b900e5634401933b1cd23b6c3ff95d523ae1d140d08e812b064da2aeac80727f239a29b4d36910015636ac68e69269e3b6c0d38e690e8a202c76d9627100e104416095d5288556364038e692676589c76d880b2b1a092c0d395cf1e424afc1b6836f242a3cdc98488011ec6087a99dd33b100d3ed63d48fb4a67739a476d84370ffe10e48eb93f89bdf0ffca2982cf1f553c066118c251e0237bc04092769cd3589c76d82c12c4e202c7348edb07fe069c7d54e69900e3b6c7348437228d4b6696c933a9fd33fa4adc8fcaa67710e499d86ad261a47a46da86372b4a4bba734c8071db6589c40084372b464db42a9959f1cd24612780c4111e02527494f51859db621944008439086e4db4ad185532c4e567c69e880b0ffe34745fd8ee708222a4c2a8854b22722e0c3d5866d058226048418a0519ae) (ReplayFast.packedGroup 6 0xd340528077046245746b08ec0a2bb029411890e722de5522870d0e11c9d38364028e0d22b9364e402863d1b25380e14d829922de4334701806b252d55ce15e833d00ee10ec05782311e420d6488690cd05360a641b48159034655cc919822b27ea093cae48cd5225e20029b1c07101e24082a41c801046e201402183b52a9e48fca41903ea83f029c19e9020a83b28148f553d9a7b219b440353d9900e1ee4ac693d9283a43fc3d5941f26c55076a0e880527b25374ac653d9a7b250743dd8d851aae10dc900958d1016201c4028801076a010c11b8ce727760d949e281a7014a573c0a3920b1c624b3440490d703b23e747a99602a4033a044034d57900e1ee43f49442a7b34f646ab83e707b60f943f482db07d20b64ac6941d100e1ecc3dc87bb0fce1f846c2920121322014ac68231296617dc2fd92d30582202494a82db101643fc908947b2b1a3d7c11882c110122014679882d1a5642140798e47280636fc31b92749a572014ac68d511ebe33cc1a4882d0e06093412193bb046252cc1608809101634ac6df923324ea36dc1388fa71bc951ee38a90c10e3e54f4a3d8eb71c0a148493a939d1bc648cc8038db71bee09c431b876724ee48da9cece47007234ae7af82310bee17ec16088091c8e32bc3d58e8501b21624a0185210c6e49d2679c24d048656344028d51277608c4a5982c1101254f4679870306ba56344058dbf246649d46db82711a563792679ce4723fb32bc01c91fc9bcb379467981e30c6e4782900c23104424844a2153d985b2563440387b90fd24f6440387bb058220249008e0b283a2014ac6933f1aae0b643dc87e70fc222949ce82c110120b6cac690ff242251ec8bc8e550f4a53ea9ecd3d9288551ee1188805100251ec8c69261008604341da94829aaf0294ac6541d900e1ee43f4958d034e0294a2187ab086e44c4a0e4cc590120cf491550d994ce200ca2f90d9198a355ca234f53aa863d4aa4cd5d129324c0499190b11f3e41f48538ded1c55536658e8b312312265c4038b6d100a5364830962d22d145968c48b8322c94cfe391833f1c1535466a88807267e47ec21c880d08764fe299fcd51015e4cfc119880723f610e421d880d2c361d1492381a90b5e16dc2dc8803241e522a99fc8070f5635448fd8439101a10ec99f8800a3f7202c8fd854f1aa2201c3d591ed2252557ca6d8ddcaabf47ec4039411225347ec6a8880706b247b4402943d05224db2a5ac8052812010ca5a51fba3da35448fd855326c547ee8f68d5105a647b40d391fb100e20146a880af225247b43d5955f209e50fc208880aa3f7354405788070cda44a43d5955f23f6413ca778d51293e202a8fdcd5123da06ec0de91fb285944a68f68d51015e44a489881bb2abe08cca5381bd06b240d4402854b0aa2201c3d58e7d1d9647b46a880af225244c40dd955f0466529c0de8359206a20142a988070eee522488691bd22c144a640395a323da339caaf54a787d2529a8b0c8091aa2458489450378e8a50728f6d1ed206e20343a28ecf0aa247ba767c793100e20343a2865b0f561e2a81bd03710124e348f65037900e40dc40693f9100a58146a85037a3da20342d79246a3db200c0cd8d51015e201c336880d0e8a200caaf823323da3e840a390feaabf557c0d38d51100e557c169866d101610443d588010a7640dc7408806aabf20044068e81100d42ee40488050e3a1ae485d83231af2557c7674d61995e00e406c80d2a253201486788090c7a1f548948d610946197490d8f429aa335442a788070f5619b4a4893bd1aa2201c7fb86b91a6254b43ea854f014a523480a8043046616d43a28d331d024bcc8db8edd1af6365c3c688031d5618749e395970bfe17842d09275265e40b407c8f549fef201c3368d510a9e1eac0529015291a4ef47fb80430466202c404834d2bde4db47409411028e4cbc6cb923f1c124a347358e1122725334aaa5015a77a200474088069aa3354480a93bd100e029474093f922c64d3aa43d2291fe14d3ead1934f0aa6521a6a8d015086e4ef440380a51d0220040d3904ea02b4ef480a8d5127f2201a6a8cd51277a1f443a28e2d0d7239b2716cd51101640544048e2d100e39aea468233028e46340218d97069a0294af783b5277a1f443a28e6b0f5647942d791ef1e264f3498a8551090647049ed95aaa3cb52341a6823300860294af783b5277a200c708824723ca4a329edd3db1b6d354640093bd1d02201a716d3bd1d02201a736ce6d21da06a47168802a2cb45946a89090a02b4054a3393bd100e1cf4362866d0e16091c74091632ac9405680a8802aacb491c3a285b70b72483cab25467a8ce4ef440392471d0206a47168800a8cf40544014e9b89d23a6aa9fc08b2a7d557e6eb84ef2abd5526aa494669c23200c1238e1101164fa4727549b852e0d34af78e4f00da034c07993f127d94f6621b93d9278a48429dec807277a153cad188070cda1eac9de880b014a5234a4d834d101a562c40185a90c3a53349e394f9100208cc02183b5028e4cbc9e98fef231a5554a5a90c322724d94afb92dd20a64c82a4dd3bd2936201c2a795a2a937526c406880b036610dc72d8e4905b65432a4dc809277a200c2d4861d2936200429b86050fba14646a790f7278e1e5426e84db1afe49d470c8fc11d3a18dc9778da12325)))) (q (q (q (ReplayFast.packedGroup 6 0x517ca4a9606a95b563440380a504621e548528e672722553481f81790f262014ac6834d16da440c8608349100e19b40528d51034e08c43ca8801214a0884213842f1cce4e44aa6903f1a1a2fec91f8a53140a38bc8578b1d117a1e443c68a9316622eac50b95c52b46549c2a8854b2b86386469887150e7a1d044cb8b83288651c482a94ad21de299c95c950722864c0482b93e322ae46249918cdf230e2e2c60792fb253e4a2a7f9d58d1aa208c48818807014a1e5440090a52a9a4e445fd923f24b640fc5298a051c5e42bc3c98b1d100a2a4c5988bab23a22db47f9807119ae3fcc6eb958d2a9a1e4c40287951002474445e9391220619b405281a7046251cc390909f2b464b542a985510a9644c435b92ef207e48fc9c5842f084e202c90492931c41335e4c18ff119ae549cae18d3522be336c0e78efd292a29f4a548eb91c364314ad18551132e47aca3891891006517ca269607982252628b2c7952b1a55349c88807214a08c40528e6702f240fa852c5532b453ae65c18b310f262c74549958d1aa2294c3ca8a051c5e42bc4c18cd72a4e34d48af95c3100e5534402880123a22db445e9391220602941188bab132e38948df8eb92a7a540450b949523125884ad19443214a45942a99323247e37845fd94d925153fce45e958d2a9a440c33680a50462034c7f99473213e568c96a85530d6e4bbc73396071016482406b95d2a3a356340528d51034e08c41ff80772a82034c6748ea32b924742a0ecdaf2b1a3544404941d27221e4c3ca954d100a20041a6922127ae02b46cf8e3f2b014f5e404880127ae0d346a882312a8201dc0d394a307fe034c6748d110582554c93f922b1e964b5c69d8d2d1a4610bc81f8817032236daa0ec809034e201c336911d1de936be9b68806a9bf294ca6f8daf283949766a88077067a08c47b5931719ba49728bec20522fa200a881d58d0176069c21c913105a60d64881943d29ba0b4c21c91030cc6551aa1ec8051eb250f2a6ec2d3034e10e4a6e901d1daa202aa6ed4dd100a4b343cf82d31aa208c44048cc507fe0cf403b9541224640044038f191a463934a0f501da9ba201433186b90f9e5374402901d0c7a4b343cf82d3034e08c405d930724e6433c19b833d0682542ca8a919d1f0a3e2c99291e11af2371c28a87b90f7a43249dc8d3f1fea497c4058dbd1aca36346ca80f51c9a3e4481895bf1fbd49ce402863d0f3e49ca7efd50d04de3f7a966c80b10024b344038677087235440d380bb28f2093c9c188031c4e537440282312406380cae793d90b7e4a0c0868dad101207acaed95cd21754b361b28439034e02eca3c824d028e4ff41698359259a4ddc1e083af07595736401851f2b9a40ca939d273231e55aab00c80308263f4a69fcdeb09de53ca685cd0b1a7234fc40b550f901a41bca87558fab1e20327d9c80d0da2171c7d9558fa0de563a680c80d0b7e41bc35c9310a1eb20041da954e99ff33fc87a4e6199fe3982837d06f100d55260529548aae71c9c9a54d93814a4eb28ced19d067a364c404506fa0de1fa49fc4f33a08a3cca837d06f1d022002916d06f1d022002837d3d920de202cac687e9245a36144529572a0df4e34404522dab1a48b48378d0104624f649c6880900ee58049ec938d10121d14ac687e91a4a48b4336906f1a02202c6c287931e42508490c8077028e08c4367863524aa4b1434390cb23b249448ae5219a4321b449f0521980ee19b40a38231258a0d7490c95bd27c1486690c94f31fe642e46db937b04e24cbc6e580d71d8158064028043069a034c4048805069a010ca4d956f1c994b1696296011fe548b6052958ca0df34940a3958d0f5604340d182310e8a496c052866d22621e2a692d3d91a4a4e344044d259a4a2c6c21d8805210656346a88a53215e41bc452880b0fd24f64680922d132e36148a98d592a4e424c50b8f210f5601dc773866d17560e941ce83a9085610c40a38231170630443a2938d0f263a04a0890371ffa2dbca198a051526501c2a894ad17f634d45338e7d2c1248749be95072602577ca108cc71b820afc9ba8f7d2a5d331e9058db3198e2cc4a558feb25d646940df932314fa547c7cf93e3292a508c8c48f6f2301331e1188db32552331c07180e11efa54a487c5421807a00dc7329420abbf35440d195dea2a710ac8a9522d814a5632692c39d028e56344058d251012439c9168d9f1d02553a916d58d1a4a20241a68d8527b234041d483a1073a0e94021922d1fc608c4af74d25a7b24e32916d3d9245a56341188077069a3494ae4522da71a2022692c0a52b1934a66cf80d29fc756344058db704e23f8c6948d25055e4e349ef4d019d0256346a8810f028e08c46c28d01245a4d347c4522dab1a043c0a38231101648b467b8cf907360e647ee8cfd006e33ea916d58d034a043c0a38231101648b40a3958d04620e6c1cc91751fc2340c8b7522da45a3f5c998916f1a0e56b267dc27322dd34066808cfb1a120e6c1cc8fe09f1320249ec938c9cc334140f04ffd86060d1c03b88050cb208c405280f706ae3ff4a908e610d4a37ac3938f88ac13294c8a1960914ce4abc77f552181ee0d1c069534788564d1a8a9d58d014a092c7ec880b078a3a548a98f211cca54846d9953323660e8c771958ca027587482294591cbe11d42cc9012a2bb) (ReplayFast.packedGroup 6 0x1cf405292c4a4a70b8c68a925319d234a29ddc2cf277532ee7d58809058220327d5d58d1aa2202c7cb8801045e2024a4b8a2b145256c47d588092b1a01dc6a8880b1f2e20041179497145628a4ad88cbb034e0ffc67693471e2e0d1c9154ced901201dc9678e4b0e8a40046768ffe9977202c65d8f5f1012563403b906f2622170c2e093e72486556c7af93332b1a501c9ab555ba5361d1440290ed069a09a4aad4cbb997656347af951d1aa23e5c400822f10124d5c6b49497145628a4ad88fe9028e37448e38431287537465158a292b623e5c40088092b1a3d7ca8e93571aa208bc6b48fe9101641b49a38147248601dca4b943b08623bfc6e88ffb04ca367c82390892a413eae4068fab034e0ffc21b84271e9e0d341a388052bf6198c6f38e749e9f20241ff8077245748ac8008d2319da490ab07cf97100208bc5158a292b623bfcad984312c1e3d3a7f4c8090e8a4b3cace8ffea59f0d3472588049fff490c4048f971002407c5148805008609a47ff92cf1fd14f9e7af906f26ae5474ac68d511f2e2004117880904021d149f353579ebe200c9ab8d830e8a43b29abc8031ebe41bc98885c10b864ccca8e958d10124d5c404958d00ee3e5c400822f1aa2079c7af9333292e28ac51495b119e233b41058805200255848e38431014a3d1a9abd24326ae3e5c4008a29045e56346a8880900ee078c0af8ec5203e4d44732958d24fe400440290cf1d52201a9abd29b0e8a2014876834d04d240a2a8ec1a9033654749884f5f90124ba44058f5f0d8a203421b8faa9ebf3d7c40492e92b1a01dc6a8880b1f2e2004a4b8a2b145256c40d383ff26ae059436288b90d8e1b0c7d58df1084e5804881959f2b1a3544910880b0cc6582c6f38dbb255642a474383472bf558064028cf1069a49fc9d092429ebf1b1440653a19a4648aaa8ed06f10054b6e406931125b61f3474c547990120ffc1609000a76b56346d78437100e440c05281a704624ed49dd880928f2202c1b2951d2742201c7af8e8127694e8640193a1197658049878fa12a1a378c67a815b1b820b6472494cb1dae074c9329275100a4cfc14790169ebf201c9da94790f563d7c33490e89ebf36bc21b80a51016069c72492111ebe0d9497283fd20723b549f28807276a51e48cb939f082214dc9dd880904624ecca5c90c10e3a1c849b188052a7a3a7c1b281a71d0a120c6578e471b7e48cc93a92f71ee93a7e74f8de323fa202c91990071b6e076468f9543269547f68fe8db2a97336bc4058437034e39249f28807276a51e48cb80a5273e4eec40483652972440ca8e8e0b24ea36fc2908db31d3e3a1465788050cb23832874c74721d1383631e8e0ca02f405c75154799b5e08c40d380a5086e08849089479100e3a049da54799c92202a9ddcdaf2b9e202a9dacdaf276a573c40553b5901636bc9da8801028e43d472794e51bee0ed402193bb101210dc0d380a528f209346bd880327fa339c118880722060d941d693fb07824a3c9168ea50d724e52947d0392a864a3c8ed93ad1f3a52c4a4153b5901210dc0d380a510024f946bd880319ce18744039103100a1c7431e880b06ca5474a5c93b51af2201470b91310f561a2c6c54daf9b5e201ca0e94ad1cce1aec35b90089ccf440c403866d283a399c8608fad1b5e52b4ac680a5152635440d3823114a62eac91487150e1a265c3a091bf231642bc6988cbd1982407caa09215292a2db450b95c52b4e451c9fc95172a4e570c2a99131100228144c18d35085e109cab5810f212a41d46088fdd29fe51947dd946f17f65262698d58d1aa2294c4cb918b215e46fc40391031a622e0ca56866d014a2a4c0d3823116622eac9828a172b8a569c8a38ef527f2545ca9395c30aa615444008a05223a260c69a94711d3a55ac7128c1116da537c5338d6729e6588477e8ee523064c8ca288de129b243ec3ec87d72b322fec8308fbb230d4c16ac681a704624c1473b824b02a205540a691c51fb2524472391051016409c20895b69f5b1cf47d64e67ab1a440ca0e88071cce427cab688051b5e52b4052823126c654f46828b31100e440ca0e956d163a36bc549958d1aa2294c84f8983210642bc4cb91bf1c46549c69a915f2b8652544028f81295a19b40528efd2446201c6d7958d014a069c1188e7702aa568a911ca172b4e451c77a92230aa6200450295010e8a51c48ec918917f630445b6960d21b2504a733cdaf283a52b44038d052b1a440c33680a5034e08c4ad391471dea154c2a8854b226220048828e671d3a386421784272ad6202ca398ff108224ad406b8e4d01b609c468c8e149a0b5634881866d014a35440d382312b4e451c77a85530aa244c44008e9d085e55ac08794731fe23f746828189294235ca90ad58d034e08c473b8155242a4714a4891051016409c208827319f955ae6f580432ad552b68818bab0f2a5634aa693911aa2201c40090a517f61e4c40294ad23a22db45298a051c5e42bc33691652b8a2a4ca9395c3014a069c1188221085e109c91f8e67207e343458e8ff307ae0f9497e90ef1706541c9808b311a6a457c35e8d310f221e349d6947120aa3bf475c8a6729524c348a1874118224ae46b69186a5fb294c5028e2f215e201cae28a932a4e570cac68b3117563e0484f898325fa3fc44cb947729be3bf466d90572312)) (q (ReplayFast.packedGroup 6 0x2014ac6866d1012202c9b690e7101a1d149f053fb9e523b743b093faa513200411b810d2511482e03b8801046e5794087920a9adf20247508801046e201402191032a1e200c6b79121051e0eac87a92912935448603b8801046e2014021956f224239341338f9301a657940508e3ea04319b47048e811002480c9b64e3f9002050ca414d6f80ee35bc406554984625522824c0a9196e4122659ccb3197238fa70ece1d09e64082794d06f1e5142960a390a49b2708c46c952c9a5924e04406531da0de4c729b1d3630ffd4636118918cab2b0b04aca880c9e3741bc78d5297834a4a5a6b8cd511ae13dae11880771aa233fc19e93171ed63de46978d3724ba100c7b94cef99de4fb2857cd5114a6420c8575351a4224d426a8cd512b193a866a8958ca0b7416c4064fd39fa6203298ed31d101941be837880ca06f40dc4064e4b9c9620327eacfd51019475e8eb880c9d033a044064ef79dee2032af0d5e110194016802880ca5374a6c4064d759aea2032a21d44310194fe69fc880ca5934b244065411a822203292bd25710194efe9df880c9d133a2440653a9a7522032959d2b3101936066c0880caa971b3c40653838e9a2032704ce0910194dfe368880ca1d717044064ea58b862032886c5c710194ba635f880c9b231ae440651038e8a2032800c5c51019554eaa980432bcb4a44af253a1a7424002757d58d278a4ed282dd05b1d5d46f61ac91bca407480cac69103101a364497486b9028e4d440d181a5219a10ec404833d22193646901958d028e440c4068d91100641bc21d80af1d4a4daa6b7c237021e35bc875937ea407440c9018d012706200a901c809057a5634404833d240610ec886536f85ca4dba7e9c1a90b7e3f4a901c80b2406201c148941110093346668954b1d41543e40687452a1d4f8674093e110020eec0a3954f1b763c846d94e739ce6202266cccd919ba034a71fc8091c7e572a869d58d21a619b440350d3a1a6524440687451dea1e4480f8a2b145216842d386b926363e5c38c8e9927f2201a7cbd01f2922434c9c68803101a1ae47cb880123723c2cad18806a923201c86994911b7a36baa48d01f21a619b4a488d4726da52b498154918f5637c4a4850d3a1a64f149da50d3a1a6348c9c6901e9a47200c05284310856348c7cb8801048e4ab4a9f8efea1a73e5c4008147101a434c052943b1d4a200a869d01f21a6203435c901e9a47407c0d3880d0d7254729c0d3811a4640a2a8ec1a72a3a203280fcf97100208bc404901f1d8a202cac680771cca4b3ca3c880d28da051c9e78cbb25d20af416182bf2a3a1d143318dad1b3e4fc401b91cd01a649449ae8229075203649544dad901a41b46d68f56997732ecac6946d1f2e2004404934700ee3b1480f8e65259e202c8008ffb0806494c9218d211d8a407c73291c1082e53d477f5253ab1a4b3ca3693cf24a6202403b8ec5203e39947fd912328f220349c08f971002330c6e2913f1bd6369a89fd58d259e3e5c400822f1b25369e3a287931b4e44fa929c8091d8a407c73280771f2e20040a3822f00863c7c87a93ed1b3e57ba9e7cf9710025634404946d028e01dc762901f1cca4b3ca3c8d51045e201402190f5279e494caf793eca4a720040a3880521ea010c1da880d00ee08bc97482c327e25474a419253256d51b665d88092b1a01dc762901f1cca4b3ca3c880d27f2201a967c8092b1a0d3440292cf2b1a3544405946d25d23a54404880b19763e5c400958d1d8a407c7329497145628a4ad8917b2b7e490c6e4827122fa4e9c21891c71a72410274ace951012573c406834d100a3e5c400834706a23b1480f8e6500ee08bca4b8a2b145256c48e392670806102c8918e7903c21e4c938546d9012202cae7880d1f2e20040a3958d045e525c5158a292b625474a3695b32a3e35a41058803238e41bc2188ea5262151b6404880b1976573c406951d1f2e20040a38ec5203e3994ac68d5100ee08bca4b8a2b145256c492182712b6651b45158a291f2e2004405924304e22024ae7880d2a3a56341a68805028e0cf4860834706a208bca4b95b11d8a35a4401906f26223a949428431074208a41d28d0b229551b6a36840305c2471c21884170456350418052cfa59e567440681a722394e9e40495cf101a051c1a383511d2a471c9d39267080634e4401929d04ca577c837808d1b3e3a948174e958786105c74a55bf868e0d4410591c72b7e105c74a55b3901243041a688050cc646e26b4d58d068e0d446a88d692b664e9c218822a99772024ac68cbb1f560cf41a6880521823aa44034fab90123eac65d93bb1ebe563403b8d511f2e2004117901f1d8a28a4a8e8ce9028e3ec440283b5008643d4a7293cf2aa252d4946958d100a010c11793aca51b4a344038677258d52d640088050086051ca5a925328113ec64048f5f1f5632ec6748f971002051c9dd951d2b1a01dc6a8822f145628a42d085a70e8a3ec499987451f2e2004ac69347028e4eeca8e80771aa208bc5158a290b42169c7628d692c1e373496d938328760e941d080a52a4205949ff934d1e06361474c8d1f0e4a07b49428228a667200c837933321da4e4c9ff93510f9a170c2e08165014a395c77792c499d320247cb8801045e563403b8f5f197633a440482bd1f5533a67cb88011c96201402188070cda) (ReplayFast.packedGroup 6 0x32d46a18b6f1012201cac68d912a3a3544052936d175608c4975824b142e200c83793111d4a2a4c8698a672106383c8328a05288238e46f88ef728a946feac6824b26da2a4c8df8d5114a6299c9f19417234a423c7ea8f3d13063e3c4cb941aa1175634404936d152657bc58d8d5114a6422c8508a171dce372465f8d9300ee2dbc8698a671006201c84194571c1e34d48a1921d2ba238e49f194412c3a2812832c8031b2241bc98890eb1d4a3bbc8324cb5ab1a350c40480a526da01dc19e843b057a0d6465a8f9b06655876ac680a50462200cb0e904528b2404c72f847501f255cc8074cc3998632fc5fd94951dd6356aaf7cd932bde0a7cac688091b22200c837900523cd57beac6823110120d3403b80a52bde3a8c7b48d932c0a56341348d91100641bc8028faf21da50c49c18d80996b563465a8cb903464d42b02cd432c0a20226c9c8051a862024b02958d100a20241a68077014a3644118880320de364c7518269200a479a6c9d58d100a20241a68d93008600e46f58231014a4d8c078807722de56344048805069a575c78f516fa2de56344008d910462200c83791e722061e5429d8d49239e37dc7df8e9b1c3a1c32aebc309101136464038d912bae4514ae4880526fe552c6f8d1031be21eac72c5145aa964dfc8a28803275236ec7d455c9ab1a0294404834d00ee350c1188801028e010cae4918d2bde39caa2ad455289d4256ac68a53130646fc4cb941b212941968819064a8470d741ac87149ab7356ca114dbb900e56346c8880900ee350caeb8dbb1a8e35143378483204237cc05e90b7252e4cc48b790e7206e2012998c80b26624f7c81b8804a7bf56346c8880900ee575c94b8d4304620d349ef90e7273254d475192112465403e8078804a1cf20248738d42a043202cac68d91101201dc6a195d71b764a5c8109115254e20149449614a1cf439c4055021ab1a37ac404807704623da41a68805206f1eac81b536da6da1374810536da6da4082a9ad5352c294db69b684db2a1220244038e81282220049e28e52a6db201c9b68e8110014db69b688052822201a9b6d36d09ae40829b6c80b26da480c83188092002201c92b905aa003201cac69063101240049b69203221a4accac691f51fa639ec401808b20c620249948d9126da41b402182372002443405e92750c6e3344a018e4d100e332c7fc95f924524384ab752b3a56647d47e98d911cf6200c8368043076a08dc7fc8f2d1c1654dc1ae90c100e201ac727956f286a34546d95595ab2a20229efd58d1b224f7caeb8d91225540869e290209a934f146a45411a78a504282dd3c520b53f4e9e28fd2a0df4f148375037a78a40da725d3c51c953f569e28fd4a6234f149885431a78a50c44065423a78a508a740d3c51d013bde9e28ef6a00b4f148025509a78a54229fcd3c527f134ce9e28d32a4af4f1492b51cfa78a473c4064e89a78a3a229d4d3c527514e369e2938c9f5f4f147d750eda78a43b2796d3c51e5a2032959d3c52565575e9e295d6a3cf4f148f34fa9a78a3ea26c0d3c51b01552e9e2954aa7074f149c14e09a78a38229bfd3c526fd43ae9e290ea9cf74f1473d4ea5a78a3a92886d3c5221936469e28d90a2074f148815329a78a4ca2800d3c520013f1e9c8954d1f8d425684a8d551e6542564c18997142e42548ff8f76a78b56349e293b49c73294c8a18e392bfa29f453f8ec522f64eba847d08f294a2022a2bca671006285ca2b90032542383a9b6d36d100d5746a0b95d09e67285c84a8f331f1d430686087211ed136ce6db8e4d1b664a4466494871dd135263398d492639350e6a188011d5e3a044034e9b89d63a6a6a1cd431012069c910911d2b39350e72592209a9335246a18f28a44320249108807214a440c15e9443900a5634a2191d7014a4762852d221214a563440495e11ca651c2af0d5e103524884401906f2206201c336936b2a964dfc96a55e19006578440288092b1a0d3403b9221196236ec11b91031d423c6c6c192c92aa55786401958d046e202403b8805069a010caf0958f1006578465b9221214a2024ac68e530152412406b9568ab1f02a406955e1ab1a08dc4048805214a48848379103100e5784ac790ed1f6e3a9487580a523b208841148d71100e3ad4852958d2442440c404880525aa36641188077067a4a6c68787951ae9343e4008d0f00864c5c66d92589a1f08c46a88077057a0cf44008043262e49646878cff2a9e059c0f58cef0d722032aa7c23100ee354467f880100860af4aa78f6b051a0a4c7ac91551be24ba47394d71a3ae4fe2750cea1021e4884852958d046e202403b88051ae2200c83792e12b1a08dc403810f24424294881925b0a763c32970d2e119fe398488181a91b06398a910cea110120ffcac6823700ee069c91d880905822014ac68ea11012488465983ff046e01dc1a6804327425792729c8051ca64082852d0a5100d38e671c90d328d14086403866d20425634a088805277e440c405950f1b223404401854f21fe3a0476e88012512553411b9203281e377c705835d1ed201c403594831c9e44449d88d159a2a546aa87d50f1d022002a87c80b2a1e200c9b6941120da20141da958d00862024873866d277e3a046b7920b2bae44aaa87d10320de543cac78fb32a9637d49fd910320de3ecca87954b2822))) (q (q (ReplayFast.packedGroup 4 0x35441189311101201dc837951d247541be6c8880320de360c8f35311a71a200aaf7d5ef271a200aaf7d58d1a86202405295ef26223c846e4823100ee39346c995731b2210ec40190eb1d4a3bbc3868deb21723ef431a8df1100d42e63c98d929bd756346f584e921714c466c8880320de4c42790d58d1a8620249b68f21057e55240d4880320de5652790cd431b22200c8378f21237a4c42790d58d014a202411880771b9239346c995731b223c84403865928453c86790958d101202946a195ef046201dc6e48e4d1b2655cc6e0936d1b22200c837951d262238a48758ea51b022004777846f0f3e3ef489190e510153c86ac68809014a3c8465c90cd1a864db411880771b9239346c995732422534c7f58db71016201c7449338a37b56349b680a5046206a41d58220a19b56346a18809219a46f265cd58d1a8620249b68cb9034655226e4d58d1a862024052936d1b9232fcaf78d9316de3644118951d25d632d45d5908b2646201cac6824b142e200c6c8906f262243ac7528eef26da42bc5498b1b1aa201dc52990d314ce420ca2b8e0f1a6a450c8df961d10022814a208e39282e46948478fd5212a3cf2845d58d1a8602949b68d912a3a42bc11892eb0496364c401906f262243ac7528eef196a422c5d590ab1986364caf78d912a3a) (ReplayFast.packedGroup 2 0x5634af791031aa201dc6c8819b0462350c7258ef5272255347e395871ef233649b753c5a20636449e295ef2b1a4db4a0353c59c963bd43ca8801100e4f14a21530fabde56349b69406a71b57bc0cd938d261e202a9c6d58d2bde4db4a03938c9b2319b44034fc79f8e56329c6d38d1a8557beac695ef1b22)) (q (ReplayFast.packedGroup 1 0x43146ae8e08ab1b5634af7936d220602bc6c88ef50f2a2004785936d2b46201a9b6d5ef2b1a4db4a03538dabde56349c681ff278a02bc19e9191261e) (ReplayFast.packedGroup 0 0x1b224e34404936d2b1a201c69993f92b46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008000000000080004000000000000010008040000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008000000000080004000000000000010008040000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008000000000080004000000000000010008040000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 78, 87, 100, 158, 175, 219, 229, 230, 235, 250] 0x400086008000000000080004000000000000010008040000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
