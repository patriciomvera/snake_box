import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x20230440841)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x13224444809) (leaf 0x107607262)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb5563234)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e635270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x14224447889) (leaf 0x11161b434)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x12de54278)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844e899) (leaf 0x142854))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x87)) (.fork (leaf 0x1622bc558a7) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf45e1258)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x125e44274)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5388)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x116e2626c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x101dfc260)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcd593242)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x13a2544681d) (leaf 0x134e6227c)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4e891) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd85a9248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2c45682d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb956b236)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x12263d272)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe3dc024e)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ba354668c5)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x120890)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1ba2744d895) (leaf 0x13e84c)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdedb624c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x134838)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x73066)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x129e4c276)) (leaf 0x1d239c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1298a2)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb155b2b4)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x11a62d26e)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1e22c457831) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x103e003fe)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xd159b244)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d4598a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19226444809) (leaf 0x108e0a264)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762b45582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x139842)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689288))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1358ba)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758730c)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x12fe5827a)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x5b036)) (.fork (leaf 0x1622bc5388f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe75c738c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x11862926c)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xcf597242)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f899) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x20238460881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x13a8c4)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x128820)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x11562326a)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1ba2844e895) (leaf 0x133e6027c)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 78 [80, 74, 110] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629c51883) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb836e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x110619430)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12e8ac)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x12be50278)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb355f2bc)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x11c63126e)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x105e04262)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd2d9e33a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x14227c4781f) (leaf 0x140850)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19224444809) (leaf 0x132834)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6565234)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x11f637270)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12789e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec578ab)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x111e1c436)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12620c09803)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x13d8ca)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x10d613266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x1622bc5582f) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf55e3258)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x11762744c)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150870))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1025fd3f8)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xce595242)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1ba2744a81d) (leaf 0x13f84e)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd95ab248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf15db256)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba56d236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x12363f272)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x114e2226a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xff5f73ec)) (leaf 0x1e634c49853))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1ba2744d81d) (leaf 0x13365f27c)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2bb))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x10fe18268)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x79072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x13c848)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe9dcc252)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x11b62f26e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1318b2)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124898)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10960b414)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12b826)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x12163b272)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe35bf24e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x16228448889) (leaf 0x113e2026a)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc8589310)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x130e5a27a)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b3364)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2d459895) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x10e615266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x6a054)) (.fork (leaf 0x1622bc5382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe7dc838e)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13783e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457831) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x122894)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1338b6)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12c8a8)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x125643274)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x13683c)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x130830)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x121812)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1422744681d) (leaf 0x13466127c)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b9370)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a432)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4d82302)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x12ce52278)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb4561234)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1388c0)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x106605262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x17e27c4b88f) (leaf 0x139e6c280)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x153876))) (.fork (.fork (leaf 0x15224444809) (leaf 0x10760740c)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5d64234)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12781e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x16224447889) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc658523e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12422)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5588f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xf4de2258)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645274)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc6250)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1ba2f44e895) (leaf 0x134e624c2)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 78 [74, 94, 110] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd8daa248)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc51833) (leaf 0x15587a))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023f460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x122e3e272)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x114621440)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x13a26c4a81d) (leaf 0x132e5e27c)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d452895) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1348b8)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x7506a)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf8dea25a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe95cb252)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x20220430841) (leaf 0x131832)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c244)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124818)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x154878))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb7d68236)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x1398c2)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x11361f26a)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x13065927a)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2cc52895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5d03a)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12d8aa)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x128649276)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe7dc8250)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1035ff260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122814)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12589a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x133836)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12c828)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x124e42274)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1288a0)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x115623444)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1005f93f0)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1422744a81d) (leaf 0x133e604be)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 78 [80, 74, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x110e1a268)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc578ab) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfadee25c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc4581300)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x12c651278)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11a804)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x138840)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c456891) (leaf 0x152874))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x105e04406)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x123816)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x1408d0)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2d459833) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x15226444809) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45588b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6d66234)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x11fe38270)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13583a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x12f65727a)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdcdb224a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5a034)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf5de4258)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x13b846)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc6d8d3)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x117e2826c)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xced96242)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1ba2744681d) (leaf 0x13666527e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e821) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf1ddc256)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x13a844)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1458da))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe45c1380)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be35c678c7)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x114e22442)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xffdf825e)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb824c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x110619268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12e82c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c8c8)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xea5cd252)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x11be3026e)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x105603262)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xd259d338)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd7da8248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762d459833) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x13623445883) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc5582b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12b8a6)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb8d6a236)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x121e3c272)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe35bf37c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x113e2043e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfedf625e)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x120810)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1ba2844e89b) (leaf 0x13165b27a)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12681c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b5))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x10e615428)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x72064)) (.fork (leaf 0x17e2c45788f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e80c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x12964b276)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x129822)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1378be)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc48831) (leaf 0x151872))) (.fork (.fork (leaf 0x2022043e841) (leaf 0x103e00260)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd0d9a244)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc59833) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x10c611266)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf3de0258)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x125643484)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe65c5250)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c678cb)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1308b0)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x121892)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1ba2844e81d) (leaf 0x1346614c0)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 78 [80, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de39c578a7)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x11161b268)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x11f80e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x11de34270)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x106e06262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xea1742a815) (leaf 0xd45a1246)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d280)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc45744b9914a124c33f8229089d12c630688450f4512be0bc88aa84b3096445644ab9162118c1aa44a982ea22aa1c6c8a90a3221942a9406f80de0e3445444a78e920edc1f541b3837206cc155449985a6113c30b86968907229419084e3093911e638282530e1511de45488670aa511d61708511088210ea239c849106911c622e84d088df1884382446d8e1a256c385446b90c61ad438244698ae6113a233c69312b21a5a232c8b51076259c41b44638f1a1e3c156444f8d461a74169443d9156050c0838174887307bc0f58705086f218c45a443586421a8c34041f78e2a10d20fac1f503ee0aaa12cc2590dc610d638c82d2886701b40ac443189b624fc26a442f8d661adc156442d8f1622ba12cc8ad0dbe0964371441f87fe10760f681e905550ffe0de835083e307cc0f882aa87f734ac69d4345868a2e521f1c34517250f661a28b9087af0d145c743d1868a2e3217cc2f9154d0ee617c8aa487430be4551439f85f22a821cec2f9153d0c061808a9887370c0454b439986022a521cbc30115250e561808a90860b0c1453d4393860a29e21c8c30514ed0e3e1828a7487070c145394379801629aa1bbc31114290d861888a1286bf0c44508435d8622283a1adc30313e50c2618489e286b30c244f0430b861627521a0c30b13a50bfe4e2834105fe26da1abc34113650d5645888630c461eda1a8c22d04350d3e26f844709350d3620e841f11810d2e45786090f921e9a1a4c6090f9218ea1a3c2d706da1afc1b14345971200045c5433f80ce018a186c9eb13da0c1e1bb88a6860b29bc1708a7086032a3454780e588c6119445480e511610bf653e88f314fd0bee5548aab01eb03d424188a485f32a6c1758a9c81230ee404888aa8163296c52c88ed145d02ae52180ab1489002e0058a551486291417b800b061e0c4452a80b1140a2854513800b06220c0c52a80b114ae28ec51e8a2f1446284c1a28a0285ef28644758a1a8163291452189fb11ba27f2005c34701620c4450b830f14120c344fc830913d20bec17c82fd06020c1417b800b1a7234dc4bc400b8016261a17bc2f713290c16182899e86030c044d642fd85fa26f217cc2f913990bee18389da81630c44187830306120c2c5158a2d1432286c50a8a05140e27ec4fe89f513c6275405882ff05f626d44db89b1134a03644d140b1938a26fc4e080b1067d0d1e188830f060628fc5208a2f0686289c50a8a07068b27cc4f588d913d90d0e5178a1911ca286a1a0c34113420b544d1434185f6269219fc3fb11450c4650582e714190c3e181830d13ed0c0e187831106060bfc17d89c7139227044da89b71362269406889a286230c2c4eb430f86122792186c30d06160c1c4ec430d8612279a185c9cf00062742184c9dd05ae277a183c2f90606272a17cc2fd05f226ea17ec30105fa26aa180c30506022672182c305060e34dc69a8976860f002c4c2430585ee264a181c2f905fe26e217cc2fd05f226a217ec30105fa266a180c301060634d469989748607002c4c1430185ee264217fc2f905f6269a17cc2fd05f2266217ec2fd05fe34cc698897285ff002c4c042fd85ee263a17dc2f9132e0bec17e8d2f1a5a25ba17ec00b12f90bee17b898a85f30be417d8d311a5e25c217dc00b12fd0be64c682f7913e2622005c89b12f50026004891900150bd6004891700150bce004891500150bc6004891300150bbe004890d0015001e00489010015001600288d1000d0bae00288cf000d0b9e00288cd000d000e00288cb000d000600088c900050b8600088c700050b5e00088c500050b5600088c300050b4e450889d11790af644f889b11750ab644e88a111710aae44d889f116d0aa6005889300110a8e005889100110a86446800a853f2224005429d910a002a14cc81b00150a3640c800a8517205c0054289902a002a143c813001509f6408800a84df1dec005426d8c72001a135c637000d09a631a800684b718cc00342598c62001a12bc62f000d0956316800684a718ac00342518c52001a127c627000d09362fc8002849717cc00542398be2002a11bc479000d08ae23b8006845311d4003421188e6001a104c471000d0816236800683cb11ac00341e188d2001a0ecc467000d075e21b800283ab0e7c00341d3873a001a0e8c39b000d06c61cc8006835f0e5c00341ad872a001a0d5c393000d069e1c88006834b0e3c003418986be000a0b5c355000505561a8800682a70d3c0034151869a001a091c34b000d04861a48006823b0d1c003410b868a001a070c343000d037e1a0800681bb0cfc00340db8622000a06cc30f000503461868002818f001c1858004818b001c18480048173001c1838004816f001c18280048147001c181800480e3001c180800480c3000c17f800080bf000c17e800080bb000c17d800080b7000c17c800080b3000c17b800080af000c17a800080ab0024179800a80970024178800a80930024177800a8083092c004403783620012019c1af000900be0d38000805b0374000402b80e20012014c0610001009e02e8000804b016c0004023805e0002010c02d0001007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5f4455417982f222aa203c40711450d8e16b83628807102c45144018802228a1c8c40911450d7e20188a2864f16a4455430b880a228a17bc5a311550bb600482ec8087010c19388a480f70e4403d8a630162296452d8a65082e228c5228a4914660c2c50c8091143501ee3d1835f148a290c17b835f14861e8c03d830b146a28741ae8779061a0d641a087d506ae26bc46989b085ef28bc51982f7061501ee50c807b143520260ca817e8ff7311433d8c468b4322ac2d089450b49046e08d88a4838b07140e582aa8ff3023404482aa8fef16cc1ba83ee88d7188c23547ef910608623eec8a30342013406147db95ba139c56f44b1896222ba3ecc00905d9032606488a286270b54320833906251f563ea89c286bf0d7c5264489891234023ebc48919fd1e8e1af8a4e861b0c344f747798f4627fa36fc8ad0c1a1d5436f46e7914e15942a04235915a08d430686e683cf2fe40f38bfa8e372cc42b48b328e2f311438d8c468e2701b43b188a28d7713bc09a82d30bd7001415e45e196de06645b6459f967e2d045988b33164a23fc58e455397f21a945fd45458aa622a223bc21911c6088a1fbc5dd0b3d0ae640482b911610f3613088b286f3113c3bc82d286b71c5c38988c08687089c11e8222833f22a41c48476833317844558199033e22a42f588a2862322ac0c2863082ef22ac0c28177061f05140a182aa848b090c12288a3060b0e24200430388c21342180c20b0e3622b217ec2d506250bee45385451276150217cc8a7108e02ae222853c814f1afc35d82ac80170bf43eb82f906020c24545830506b60bec0058303061e0c445358a5914da28641a180a71436296c1e689ec814f27cc50380ab1436286452d8a5913f627f405383f7114502ae50a8a03142628a451d80ab14a10bee17d8a2306f202c451b435b86f202c41ad8a3b14a6002c53647d781f22ad217ecac9158e1f5c55b82fd15711f5e1848a8707360ee41c9c0f915650c261c987d706be294c184835b14791f5e534835f149a290c5228a6714b623bc52c435f861228e451b834306170bfc50f430985fe0bec51242ff86be1f5c3ec830906161f5417f47d9861a27c23ebc7a314011f564df833d1381001e5bd800716f91f4e5da8005176d1f465e1864317891dc63b888a318e20924639477198e21dc463947cf915e334c3fa8cd0891322bc67e875b19f50dde68d82f51a390d8669180091a490d6e17d8a2906ee1e8c1878a0485f70d8417d830d06b50bee3d18a0281f32aa407c8aa905f622ac2448aaa81f3229455580f911651ef65d38625175105660ac88a88f63229c423844d0a791ebe45484610baa156a3d1c9fb00de27f23ceca5914b610ac21282d28f171d2419186450cf91dee18e849c8ef3181c342424f8cfe1a14190824f05a51dde3a8874d11811dd62b28563089d170e34c869304aa0cc41694543914e113445388470b86150a3b9c543114d1b761d3831706251546072806f0aa205621d2c3a5074e0ab213fccb704fe32e22bac5770aea13f22bdc6dd115914ee29d88a683c313440f084d48aef15dc2bd844e8ed31d6c45742cd859a22d23b2c8a307861d762ee8400892f125c45240f581ea1224455475b90aa229a3a2c8a3080a1b64398c41105a51cae047821c82eb22ac09b8107032a05d2393c07911451c7603e808105551c46133826505551c3614d82a5117d1b963b888a28db722b430687430d7a211421446d9914610140d3840088531b7c45644278f4622ba211c42708522302210c7cb0f8e1f143e482d30842108c46046d5996e1f3465c46d39156066c073817882d32cc40b48b328da30dac1f546af8c8a0ab2344c45d055919d645585b70ce917f622782d30bfa1a0a33dc72b0e4a0b4a33ac8ab08fe0ea42ee85488ae315c446046738a3e20ca315c40f0c560fc2332cae315f119861be85588cbb248c20546578e1e24b438440cb8196228a328c8ab08fe16a2326c25d116518e637388ac8c6f188c40384d68c6b0974459463383a606c41f4463182ee22aa317c7bb12b21efa066c8a303360332316c485088610ea27cc1a5035e101a25ecce505e2339a01cc45705a500d601a88a509f200d445284bd114e00e401a88a509ea1134457462b834a06bc206462991fa05da2e8c62310c61742313c8a30342033230ac2d30c0e1b9a308c76308d9183e41b894f10790e2e10e890b043101be037838b114517e660e8c308bef31f41778c7e8be3341c2f845f58c1a22ba2aec55d115117ce36386cf043115ce2b98d108be315cc68745ef8f8e1f14460447588fa117423a45e98f7a22c22f3c407124210220a3c8a9028e229c2b1855c8bb7184445745bb90c616ea2a6c54d115117661d283628ba3147c38245c98a1210ea2a5c86b0a95170634c89250d2d16ee31187048b7319f44ae867a8b5f1c9c46045739a160bcc68645398a72228a29bc8a3067614da2a7c5230a420ab22a6c8650a9711842a9451f8d9a147a2a4c5a3129e16a229cc4011262100a29bc8a30bba0ea4200453187620faa292c8ab027612a226ec74909b9147e36582ac8a3b1fcc457451383a6082416944fd8d3e1a8446044fb87d624c41f444f98b7e229a27bc1d505a513d645284951286124a279c85b10c2230226ec7530eb222b40f5821a82c72cc40b18b3289af1a444ae868e897b) (ReplayFast.packedGroup 6 0x22a246fc8ad10a61b7a46ec07f01060aaa46dc5b1118e16aa46cc2b9052d235e15c82bf0d1d234e0a0813f1115234622c855a919f16c4466c47f0b5515be15c82968ad7113c2b7856a91970c6417e48c9891a122c15640ef81de0aaa317c62f1161231e24384850559231618d82fc918722b41b68853103d22f60d581d3080d22ee45788530c1a1e9240fc8ad0c1a207a45cc2d3089e186434c48b7915e1eac3d4860908960b4a12dc7a904b6109a450c44b0a7d227e3c087830559227630187be9137040407588a50b6203d4193489986fa15942ae89410ab1225e042888c912b1f243e582d29127098c12e88af1123211c20445fb8c0617ea447c03b010603a4178411b828204fc1554119823223d408d4129825204b415e488d83260614073817e8eb71d6c457475587760d8a11dc23b0eaa22b2445c1cd039e0aaa444c7870f120ab2443c505114d15ae27e856b089d22163c388218c3a1efa40fc8ad0e8610a22f0c5e1187520766128c3a9037309461b481997fe30523eacbd517d11ef65ea8bee87a30f443de47d3966e2d323e8cb3716a51f3e5858b208f0b2c2c593433f867e2be203ec07d15a91de655e8ad48d7701f4567462d957a2b3a2f0c5e11042309a2f0c397103e305a1cbc3590fa630021acc0070fa22faa003c5e106b20e5c0038b9e8bc317845eb43598c5a0d6440e8b648c5b176440d8b4e8bb30e7440c8b38873b0e543ea8b22872b0e543e78b0c872b0cfc3c28afa867f06cc1ce8ae4836701f41ca8ad081f30b5c00981f1067d01f61c180f9157d00c6007800d05aa013c0d9803080c70b5c03e80670272018a2e4c4e902661aea25ec48b0f060b8422e84450b910fee366836905ae14541c285d887370b843c485210c590bfe17f839a86830bfc52483410ef229821c1c2ff07060fec5254489897a12223b8c771091121d66598cc490e732d466148719966330a42fcc91194521666488ca090af31841ec485598863152428cc4118a9212e6208c5290873074619484197ea302a41ecbf7181520ee5fb8c0c90730e845f0434596b20d1241bcb5b068920d65978b4290672cb45a1482d965e2d12414cb01162d002e0058af08773002c577439b94920e0a17fc39b05fe28821cdca1d14690d8668983608727344c68c407b80f62b621abc07b15ad002e03d800b15b50c261ab8ac080f720a41c983b9073601ec1848a8890530d5c562482786ae2b0a1b0cd1706c115ce6848572891333dc24447d799e61f5a25ecccf09791dc666684bc87c7332c1f143d998de0f621ebcc6d07ad17de63585f70ee231da2fbc5f719052086609881f97fa1f4e5f387d18bc22f4a1d0cba507410e7e5d1839e87332e841cc47bd973a0e5a2f0c0070bc21f445cd87bd17551f463e98bb88bc31f445e3434596d60d121c7cb69071d0d765b3835c87a32d8c1ac4007903a0f440038b610bc22dc2003c00716fd20765a5881b966a206658f87d596121f3e57b878595c20e76566839581f22aea1c1ca5f068103e63bc80f9073a0e545408a5d070503e607c8aac8ef3291c1fdca1d14610c364d8830c86ef26bc186436187f60d841bb8d2086c30d8469443fb87f61de41bb8d1e8ef30d8469344bd897a338c3e78cd8897b12f467643e387c633843e78cd687c712f467543d987b21dc463d43d98bee321a1ebc3d70ee231e21ebc5f719090e861d083d70f7a2eca1ebc7d317810e863e88bce873f0e7c1d087bd17610e863e98bbe873f1f445e6439987320e7c3de8bae873f1f4c5de43998fa22f2a1cbc39707321ef45d643998fa62eea1cbc7d117910d161a283970bc22de21cbc007170d0e3e1f1838f0bc22dda1c7c00717090d761ec835d0bc22dd21aec00717050d661eb83590bc22dca1acc00717010d5e1ab83a100f62a141cc435781f22ac21a0c341073e0e5c1c78a82868303e4557430d86ba1de4186835906820d5c3ea445188a2229a131c26311621e14457481799b60ae466e44d38f121114288843a880b228c2e984050496134a2fdc0010c92187c2fd472d915603cc1884235846208d2372c231115a211411a42498e5a0924372472d8e5a087a3bdc8a509c61dea40ac2d700e601b403146dd811e04dc0ca810702fd108e16a86dc88431f143e3842308411b461d786d0828f04ec0a3434f869e22921a4c0050691204e12e88b48f83296c20b8a58868f0f24285834689f313e445144758f1e11d22a4c5491155156e2ad88a88aaf155c45445418a82229a29fc53f114d15662ac88a88aab1554454449d893a2292101c20311591efe00085fa8f4b1e9445747b98f7222c23ddc7c111611ede3dd88b085e70bcc43a463b800a18ea3bec7b711610bd63df88b085d30bd417445a58b4a22aa1d1c2e707451b8637088ac8dc71b8c456435380060d4a177c2ef0ef9081e10388ac88f70bac23d481185ae018a178c2d5006109ee13d88b085830bc416041198232229208fc11f11490a5e14b88b288770b8421d415d82ba22a20afc15f1151056e0ad88a882c3058445447a78f4e22ba3d4c7a9115d124e24988a48937126c4524495892a22923d5c7ab115d203e17a8886901b20dc45a47a3907622d2004c009111d1e8641988b48b4f169c455453d8a7a229a2d4c7a1115d168e41e88b4881720e445a4409906a22d2061c0c3114505ee0bd88aa82fb))) (q (ReplayFast.packedGroup 6 0xab444489d6946306642ad4a2b9456229a516c77f10c620fa514c77f1451047e228811e945714343d8445188a222ba514c8630a3e20fa513c5531805141e11881ef120909a6342861504d20b4a1dec3bd11e104f6283813d115104d64558085136904ce56e8adf026604d415e4731881e1cc2512c33b0615233e2ee88ce944710744b74a21877e121c19b88c493cf222444e495590021a844ab485791560edc44185a0904f0ea4193437786ee255240bc9e710ad17de4f385f687a3205c413430d932a0f42003c817132a0c340038bee873326541cc45d9902e0c342ec8b52873f26541cf4839932a20e21abc81706ad0c2640b830880fb0c3440b807c80f7205c03d4359902e26541868358873b205c186839c872f0c3440b8995072e305235dc30d102e1aea4f4c30d102e17645a6433f902e0c3419f41b3902e0c340d94383902e0c341c140b1902e0c340584395902e0c341ca8b269053002c41445e1902e265418685e08ee30ddc3b8448986ee12221f1c37707c5217e4f4885e90b327a442c43d793ce0f5a1ecc9e718c60f6250fc9e9191928764f48c8e85c70ebc1d982ac85671d5c40741a385c60acc12381a305d903ee07d80ff05550fde1fb88aa942f03d445280f31165284645682ad142218042144a15820e04241554a138b3e2c145874a0f914602dc19787448ef722943bd831d09c6283a2bcc57d0af20b4a4cfc8a709fe159417d495191620b4c44a86190bd11b8e30f899e8dc31b844a886e294231b0436182ac923f211448f4a0f9272125a506c33b100e1a3a0ddc1bb037e0aaa505c8b50a32219c3d04a0991522194230855a940f296c20b8a58940b28641d68a1a8c5f22543bf862e94071dfc44a87a8940322ac080819302f927fe65f8cc10daa329c65549fd8b7e12524fdccb70fd632e24fcc30d102e06cc3ed866493ef0a9c07989f592220a5a4f9c75f0e8115560f38bed17a22f622a2c555128e15124f8c8b10c5e188c2f788030ef927be31e86410559141e28388a693db1f3414288b093cb16c445343b98ede1d7c1c5400b902e0ee44f68acb13d6279400549ed86ae002a4f5c131156d27a645982631911205e53e88af08a229fa1bbc81711650c36186832506ed279e633875918c92796184807a93c71f6c55c49e181e203623f5c7eb0fd20b4a369c8ab00ee1b4a1e0c3c1066a0bf212ac25505e9277e02687671145277645786090d0a09ac2d449db846208924ecc8af0896275e30184269243248445449d5809e036601d82f081a30364068840093a7101c06f840093a322bc16988b70c1209ac3424207860e0dd410349cf915e229c225853f046e1e92481c411063e240c4e6c92707d9272e2098415118122864e189271141272645182d306621d124e3c035008e0bc24e2c8af114e028c05c844b116e08dc3b948a1914e158c45049c3914e158c22587729383188c3e147f58fea22ba2e2c8a50fe6113427a45bd8b7a171427e467d8cfe095c33e49bf81e222924dec8ab0b8e16fc25780e71149082629e82090a8126ee01f82f09373228c1c4853884ab09543be49b78836106446049b59156061407984ae92db113c4b682d29367113c16986090d09247e3bf880c893b0e242af406380da018a1a7c8a509be111c1a7891f093925e6455819312f126c60d581d306bd26be26f82d292eb1c144ba870f035a0b4a49bc1af034a0d7a330c8a70a7e24dc2a043419152113c3ba866085ff113c34c40b185fe02c41a04989830a262445349ad97b22fb24d5ccb70fd632e2098cadd02622b7a4d4c3850559269e64c8caa931f0c0c230898e934b2b742778ade89b32c1c58742299152115426c82290ab9268e45484550ab608a426c49a1833612ba0f2c55903ca15120e8c63903a210a24cfc6010f7d070e0e481c30555267609b81390555255e34989570d29266e1988692930f229c2b189869333308c614499795ba13a456f4995972e176c5cc49938e1e06b4382499190ce0e240cf81e50ab1263e07084d88acf15842b3498d8676228a4c5c44b0f9616a2468c8a90ac623424c4c44d1149261e453818b030a1dcc22388a4930b10ec156498384221dca2b3c56711812606616897f987a313a4bec243114525ee455819b12f30404254497780a2223a4bac6170e1e09a434c4973832a14924b8c44f05a6185c34c496f8462086a4b6c6090d01048624a81210935258e6578cbe92bb090c23b495986020af24aac77107c615cc3eb83930be20d82369c8ab030a1b4a0a3c13b1152243c4978146929b1594169494b832a228a482c21f120a086a4a2c47d09020ab24a1cb0f164924c633f89510d0124ae1b683628e170cec31b44f791460e24385847909ee101a494c3730dd124862b283810ab1246e451876d11460e2419d840092330c7c33f88eb02a6249c1f8491786d20d8a48ac0850462087a47bc42704221eaa0bdc8ab095223dc0bd4913862a0bf2487c8a908aa158c2ad490d880624b4185490b8c1a185633e81230d090966456825903ee0dcc30a4903863e10441f849019146103c1bf8406828f04ec0a388a891eb22b43068853085123ce19187f30cf923c61c2836291df1d4c19183750b7e0faa0a3c455028d23b64548461071221ac2a248eb82a6048c1f641b18a7a06c43b948e5881e0dbc1f748e3915e225445b48999132) (q (ReplayFast.packedGroup 6 0x1e41104b2f8fea0a5a50dc2ad14c61efa50cc7490eb2088a502c0911146290c50381b287070e0c048ca191436281404888a28a1f2c445928ae2827b04f428788aa96470cec3b6869a963f2c7c5914b2d95022fc2593c8ad0ea60dd42bd4b23818a22c405b87b7112a22ba590c23100f2087a2cacb490b2a2d1a58fc61b11612c5e284850b05592c3658588b287070e0c0588a0714892c2e0798b09854e0a5a4adc1f70de61bec4e946538c9e194c1f542f58bd2256c17a48ed9152179447648cb86720ed44654b03915616cc2d04afb86ba2cec5a8435d932a0d72186c99506190e3e4ca838e906f265441b4345932a0d121acc99506b10e5e4ca839695f30eac3a4874095ef22ac0c984a89237023402682f085d3023c1d6891a85a30b441744af188b6134a577c76d08d51af645a88490d6a2032239c8b50d7a11ca576c8b511061b1c3d04aeb875216cc2d544d9967e167c38d84d8946312bc3148a3093db0a0c4f682bc84c7098c45949a3866a2b1a2bcc579114d23864558a0111c225e2114c8a9045224bc4d14ae5867617740f046ad97f21ab45fd4ae3967a2c143e74a3f93da28fa537c12114de126a48dc91b0bca228a4b4c64b06721a3a3dcc8b10efa25a43dc4ae18bca11842af4adb908a28b256cc25d11652b5e453836d0a2a14f2467c8830a1a233a51fc283147d1c3e0fb870f070211b256ac38508012b462e3819902f911f602c805d08fa110c22d8ac4907f220c41f4acf8a2214541564447888e158c26f847a8877117c21d494b929605ea566c8b50d9e1e824cacb5f0b8e2d7203dc99500f623ec569407b80f62baa47dcadd15be23ec5654ac9914e211c29e4ac78766232a562c88913092b0e0f5896e958322bc226860d0b5225a42134aad8baa179455688aa957f02141c54abd8712274a400c50d04ba22d2355c8010d561a4255dc64712251cce2d38733064d2ad607b89d4956722bc3d289530f51143e28788a6825f0eec1df82ac825704bc09588be95630dac1b147078e0a25843834aaf8e76190c10d4aad811e228a555cab90ef222945738ae902622aa6565862c954f22ac04281850c5322ac31484ae954b090c0e1838a954706d4551497392e622aa181c33b06051c7e2eb83a9080d15660cc81930ab111be365846e8b5f1c7c2d7470f83ee0b4c30d870e954708b41114aa18c0623ca36bc6d7084d0c0e2f2830291ff097c130886e91cf228c3b689b8906b22ac31888e702f90bce42682f2905b20d44168b3116662ca458e88ff16352a7e4578847084d28763a186bd0e81217e4538847036106be1f681af07d5216645785ef118221343d243d987b2217a1ccc3d910b10d761ae839886af0d5c575499580f62bb242fca1d10bd0e8650e8c9e873f0e7c4ca83a117c52a461cf8bde95030e7c5ee43d798be0f5a437c09315010eb604883ad11450b9643782e511510f1e04883c71145171e2e388a6878b02441e288a294fb028c53e49e780be279a317c62f1161280e50188ae828f04f40a34a898ea62a4253ac2651511209e45585dd104d283e0518a0e93ab01d44ea46e38c7a1b8a4fbc9f71165062e0c2818b13121252450c8a1114d26464c888a8937b16cc4de49bf8b6622ac2e385bf137e12ba209c3a90b9e104c18548858d9622123aac50b06da1d522fdc7810bf503e600680f894a7013453a4423866a108a1dec6c907790a0618d8a5284ff32dc65c827f05011b8637088ac93c302044f047698ed2208c166477987a21de2035c8a300d603222a2c54511512a760ca88a88b47218c2d14a9b8ede1db43af88a3011e087a54cc84908152a5e433840a952b097c13082aa952706043864a9186ea2a32547c31f0d052a3630688530dd1247e45a86b510c6247a544c8b504c6097c5444a8b914e0dd42df87b0951322c4543c86308c92a1662e83d694fb29f445740ff81fe2a0e02882f0950302541554a7f8d6a22d253ec89508961e9253dc4450875136e0a880df09b529e60cc817a928f229c4a3853c94ef090c11248d5810e022c15540cb9146032446a80ca902f205c42c4a7580ea03a406c4a7383660cfc33281311595083e10787171159287e62585f7943e316c2fb4a718fc632e24d7c4e3135d29be11582d2841f31141078c4681ab296c52c80d5140e228a4ffc9ff07c524265fc890917f51abe32386ae94db1d9c535c33b0d2529a64518767080124f62ac893d0aad140e2818387122d299e4518195019129861d883690a062982076c0ed01e20aaa4a3c9470a7529964548b1b0e3627f65928b3a82d3229419189fc82c705a40b188be889322bc224842689ef22a44e981e509ed152e2a588a894c71b1436482ac94c31b241c3836294bf22bc4238a0294ab042400681c1007a29522cfcb410b3e2c6c5924a5d91621dfc44a82f48bcf179c4514a5781160bc252ac2ab0e3a0bc2140c281117d294e2408312884712042114a51966215e4599407380e601d41554a4f989e32fc62e8caf07ae293650e8c9c949716d43f8880e85070a0c3e688b094930f2c1e482ac948f1d7c382493f85720ad445888630f7524e649c88ae8f6f22c43dd893f0f6d29062d9837507d528fe3f58003057924e63d289390f5520fe28c8865107d28f6424853c947718843df4a39908e20fa51bc75f0c6d28d6322889c9467201c1aa49d7915e) (ReplayFast.packedGroup 6 0xf1c5c4497d876e25f2136c13b04d9232e32388ca94432c2c45949a3891a268a2fac25d116516e615387f50bea16e2467c3c3119d1c7e38f88a293cf02e453e49df80b6279a2bbc7830aed0bd65bd88ac80470bd4458402180421dbc01189df0715104e3208a2081e3104c451403181e200c2186cbc70619237e11888de97fb228c3b6833b16462b9436c844e97f707ac59045179152145c1c385d50a952eee0c28bba97f30cbc1854bf7863e07da5fac1eb04622412100caa5028207ac552890500da08044084b6d8ea6290418c8b16837f06fc5b649e993d20c325b6c0e916d92fbe16c812a977b2d1c55d45ab915221ac2ea8bbc82c3175427f85aa805705640158160801321a40044bb996761f42287cbb90a1d2fae61a8c38978307dc44a8bc105a52fa62a78ada925b228c05b892c8bb307ac1a8435d8bb20d725f3c8950f751406454845f0a02155a5f1c3b1076a0ab25f0c0db05592f7e118841d12092f7622e84d28807228c39884030e892f5e35183330d352f564258c3d102e313c5428bd3994a22c44578c930daa258a5e7c94d179b07dc5444bcb8cca1e12308c0b90c212f264558195027605ea5e3cb0513d12a8e0f58aa289a30cd42684bc3978622aa5e2c33513712f0e09d8b409783186c305863a977f22a443583890bca2ef6230854493032dfc4c08a8495572aac57e45a9914e112c2d482370a7d2eee076880897732dd459d4b438cca00145a1813281af296c06b8a588063022c0184bb7833605fa5dac9cb16b52dd638d8b1c82cb2cc4599816516e92ece5178ab9114a228c5218a0701212e0645887c90c321eea061c1a10185254606380b7018a25422f5cb1d16762b8c5c08a5082cf2cc45998a5102ce05942f54bad874232ba4fcc18102fd15de28085768d5b28bc55c8bad0cca00144fc46a797f22fec35686a697032694332411d823a0faa513ca2717012ec6455808506212ebe5f68ba896ab2d541c749ed996e27b465c45a589fe16cc2d24ae795ce2bf25d6ca2f157222943328091132e1e725d5c5c915bd2ea66018b80974f1f1c3e288a30bba0cec18586d9174b0d3444a4ba38c5a19921bbcc0710962dfc40b8c2d10e230f41bb4ba18cca2c425cfc6650f9d2e763e787d2973730e45a8cc03170230a25a5c8451695293e44a85e885cf2b7456f813305ce13a21bbca4f06ed2aee5a8835c92c721c4526896306ed29ee18f867e929332dc3f58cb88aef117c53d42fd825e0ab419b82fc88d315dc234432b86562aea3aac3850ea90fde2ee83f712920bda40cc98f11291f563ea88188c03180451d461180e207dc1bf861097331c643704b97966215a459940098bbe002254ec8ab027a141454e84a8972b065404784a8972722ac047897a972322ac58b8b02971f18342bd4ab18a2e2ac25c6c85d1181251e22689469717204c4584b89876e0eac4b988a296c72b2c5b1411d823a0fba5c3c8a706ea0be2055c37510a602aa5c2c3b305c610bc4104ab1870e2ac25b1c6bb16c52dc61d483b716e12086302882096f70dd45bd4b8383a60b4a5bac56905792b6e35a8ada96c719944f1809096c324041694b4b8c1a10a2501c8af014602e42258a028f7f181430f87be89d313a427782d2963318144424b01914617744e4492d8e62283c1978403925a100a579cb311675135606f815109a928463a98a109247248c1694a7394e622aa01ac03516e929ce0c0818f02f91f5e1da831907d51a9e35382d28e0f188c3b6838910d61c1a2f8c7d70be127e65798b4a81232bcc0488a72932b2bcc04889f886ef2d8c1bb481996c22062003caf30122265400345d981222bcc2ec484396c2210a2fccb610bf101f6048807c873b0244579839c8d77024435d49e981222bcc4f4433f81222bcc19f41b3812206ca058c091016119965798664872b2bcc048839490532bcc414400b95e6002c5808b188bc32d845798091132a17822b9cb630ae517c65b185f097032d8460c4aff95e62bfa57ecaf315f92dfe5b08c1a96fb0c941f54b7b8ea623d2491c6191172248c34a4b799146175c398865d8cba101a5bbc2e30a0515d631187ba88d315d423484fc96eb01141784b7387521cc41fa4b719146090c10c48e9843623a41114b6f8486023c10c494d9162115c3e582f48b4304f409d85a0807f158c4a64031807e00c25b6c03f12352dae3fc82189393228c1d4876d120227221cbc5c70c510d665798b6101220d6440c8909072d225e4ce88968fd727b417387ea96d3211c4534913888a2a7a194c32912252d9e3e787d18fa20d725b2c8a30ece2892484c90917c92d8e5b188b11a0621b46824b639a060b946824b61981e2d8460786b918212d8645681ef1821167e595859e96bf0dbc5aecaf516b70fbc48e83f292fb0f141d4897d0715260e11b89828ad315a40b388a88a2714cc3fb83eb023a144a57ac53d0a261502579caf3027a2bd2509c8a9163a2ca45094b358ede2cd25acca4d195d2d4e324864b05592d3e45787c90f5503be07b80ee8fa71f4c1864b4d9156065446a817a84a3094413587b6969702443ed88a5026603545394b45966205945994b4382ce2c145998b0f13f92d064558195011e05ea136c19501e6061403b817e84a7094c13687b6967304f44a788e08caf22c430d87b704da195a59bc243166b01e410e42218486)))) (q (q (ReplayFast.packedGroup 6 0x5625ccc8af04ba22c44538ac190a624ca54bc7f3089a12c2239c8b50a1a220c2394933915e1fcc560435f872224cc1af4443915e1fcc22187890961146645a8519152d2dfe0d08432953322d42868a9895b7143456d4b7589fe175c19340fd820a03f25b5ccc707c529c65388cb692bb071c4ae4b4f8fea109a224c44904d12cd63e287c717492c260758b0893032f4c5408980964f038c0ac4ad5961e27f455d4aad8ef21f6c57343058bae0c12534c24316d503f607e82aa9493229c4c680ab085d29065828b0f182e229a3c6c78d0dc528c659d838e92831eec4a085e8941b2a045e3498197e226024eec0a30896304a4c6c3b3180525862e5855a925b0c7c1f642b9857222ca491c8ab030a2ec4042813d1461243e4b08b26920f301c421480b8fa61c6c45347d5945e0e0a380c7011162202c4548461168622ba14cc997134a0a623d9cbe50aa61f52387c23311d11c2e0cc8aad02f51c0648888b28df32c3c5324655925a0b4a268c41d16fd0fa64c68a6883c30c3c0f043d7915616cc1db8c0c872f1c3c4534293889e243a137c8a90baa13fc0bb42018c7a190460740d181a222cc380891111620a44133826504c6183415c88a5114e214c4f382010572098c1488293122222c438088a70ce209bc1328267122222c433888a711ba2fd417a426f8ea62f3c17a837508220c7c48183e9075a25f41cb420191462f0c3fc826f04020bd2137c8a7097a214c37c8ac304de0f5c26889ef0caa0db447a470192220ae460888a88df3229c54487150c1a214c3a989290ce2228c5e180ab0e02142c4f78c150df11c0645385b301560dd44298753041214f42a083d70a260ebc4f746f985c62db2338c76d0e151816429826e8bf7188c3b68a0c8a671f445ba835c89a3183442984bd1316113c1eb8bc113de0ccc3aa836d0c6e228c36f8b3487af113c4ab833317810f062ee848b119204bc56a43478b660bea17fc339158d0a66227892284df0dcc5cc426983a209a431c4259814624b2068c8b301a2229c15c82bf0c1a0adc458885304c6279c31f87430ebe188c49482fe8497312c1eb41e180ee2eda0a1c7ed0f8a1eaa068c8b30572229452081430e02229c5538347114e1c0445288b31482050c55382b9120e096411881eb14ee228c2ee83c3116212f442987430c1a24a43b187550d5e30543a088c9055a220443d832b07820cd4268889501a2078418584310df22f04169826f04960a64546866d0ce22d3c4ee88c10f6614cc17942599166229c38088a51482050c3a188b1154e12f446186af10a60ae460a860511920ab4195825904c625321a3c8b10bf6214c3a1860d14921d7c1b683470c6e1ba419986f894ef01e453b44d18bba1342553c8ab01e62a9a50ec76f1439307e5488bf09303301c4c04c1d989a0f5a4eac1411029243e19986948e0322cc15a88a51482050c38082b90ebe18fc3068743114e214c4948bc910021c3e1ba85b304111c0645580f3154d050e45982b9114e050c38088a9114e050c27f85d510a6183445982b9056a243a380c8a9116213fc2ea870102ee145c387490f8c7e1d0c3af8c1d02ef22a422a8563121d050e4538a4111660ae44528143115603cc5d881350332214c30682b9056a307a0a1c8b113aa22ac0798bb1028a050c44581350332214c3068177183d27565df88a282ef22ac07989d500ee09940bb4c1f8c7e1d0c3af8147183b2f24494c71912512f2622789710666255a4c2c4bd055924be46489848abb24bc2ae4a418e8622cc15c8bc9076e229c4298a891806290418f8c1d0e860edc520831f0b660dd4400871516b930764588a89179e1be41a3889e946b227c51a82ac98371fe453b4c198fea0a9c3d58427042209a21b8c3710e321ba260ac7810c011be645881f70df21bec60a4bd58bf22bf45ea4bc99166244445388b30e860ae460c88b3114a0ae45e44c1991460eac4818263179d303e156889f088a109a5e4c26704ca22ac46a8bc9181d2926311875f097a292260bc7850a1d305622b87b8949325a41564701916222a42d5886b08c21c043dc460587960f24524889f0c0a28ea609c4ff007e151a387c8b110d61754230870f0f72263c31088c884ab118412a45758126025438843939162218c2ba436187260d82608c8b108c22d0a607c8b1115211845a14857915614342d98856981b22ac27f85d5064d302e30d87b886d70dac2144af3914622c44a68763004624b448088948bd717ac57944d589aa0b4a487c55d125e243a602ca651575300e3a98319148102ae45385090b6602aa600c5b3104d2ede0c280e7176d2ffe058862c978f2fc45ddcc0715f92eae61a881a971307ac5bfc22d11d12dee036881096e322544e048e791460cec2f288e696af2f445714b43916221ac31187b895c71ef42a98ba88bd72c7445485eb16862b8a558c3af156129565d58adc81db03b40bc4a3f996e28fc65c44e995ba13a456f447b889611ea23ec0610a3611f241bc011001e29521cfc837073d0d161a2839e907320dc41c4573868a20e21c9c5730725210e5bf884295ff2dfc6174afd96fe30b21abc35715fd01ee03d8afe871f2d5c1c74ae995d22bf2297c0771775144e297851296970f145b84b0b8e2222d22d2c5a511552a765a588ac87ef0fdc4554a7d8a1a2a723dfc7810f7d20863598820878f) (q (ReplayFast.packedGroup 6 0x1c4435a826704ca2374457860d108a097445882c904c60c1c3178067114e2a7436f881f13ce2b04124821b120a22943218295062208d40d281f7089e06b211ac8a3066e18140e8c44f08cd06b6196846681a307540d6835e804b099c13288dd115e183412e88b105960b241318235114a1cb401283cb0fde1dbc16482cb04ce099446e80d1115e09744588235114a1cb40e8823b04622a74183881100de11aa1e5ca3b17d1009616482cb04ce099446e80d1115e09744588263046a229439681d1047608c454e8307102221140128883107e0f2c45487130e810096012876f05920b2c133826511ba2044037825d08d622c20e8c1d1043508d656088a683a328741e58c0c81a3099c13288dd115e1834422825d11620b2c164826305560b5435a8989046222bc4228235046609941318601047618340e88a1501a2147422440d1914a08ec3068c1901a20a5a300c26704ca0aac16a8231047622bc13188ab153a097445888a7097a0db430082ac93133034455872d142a2294318851d1312109a606c21b110622745f44a1d843608944418a1c980301bc62448f98b8e16cc31841a5908a06921abc35715ba01ec1848ab9156e23e456f42118c2a08420ecc1d91161080610088ae8a6714cc4534bb7836a2eda5c4cc0f115d0d7619f835c872b090c3b7862309ad0cfe19f83949657004459540fd81fa3032149c0a30525277606389dc87830f0445145a98b5222ba584c63f0c860862515c75f190d27964f28a2a8adb31a445742a3854615b244ec78111392be63c08c6093172be4459497784ce22ca182c30511450bfe24682fe92cb3004455493d961222ca0a1c143115d1e8e4c588ae8c0b18144564009900a0022300c6b30c01102645a87a312ca10223c6c93d1151183e30788b483e707cc636455d915215742ad435f86be228a0e4c1c912ed1b06360878c956b072c55a4ab18d6e2ac23aac6b70ea909263ac824892b325646224aad955a2aaa4d8c8ab027629ca339c1bd1711007602d8061116a218c3394019803a006409945918db226c42c085910a81324645388af08962b3c647c88913062aca229c8cb055a114c26948c3912a0b4c30d87b686cb0d94461411982322292646c8af0efe211c4714c8b84c610225b1c2630811168e3bf85a285d70bac3fd472996c61ca24e9c9d305a524be45388af13a2111442f443f88a610fc497452b91162b0a110c1c7044114a6295852916b532264938bce97c31a8c1a941d783ae2f82643c76f0eda1c9c10f4c858bb6080a4accc47041e2562641c8a30e620b4c1bf83908ebb228c19a83bf0eb9320607588a49863143442387a28f330164618845d0f32270263fc0ad014931f645388471141043607d810d16551b9e37388a698f726744044441914a11040b44c7985f2147a63bc90305a5247648e86808dcf0dbc37342218462088228cc519116931d6457844d108e096a505c8b511061b1c28cc51912d6282a639c50d18e3211c4064c6f914e1434453844d0b62217a636c06713a931ae3af88630c461b1c4c94a2b860e28aa634c44d108e1ea207dc2ab01f601440934c6781d60a5a632c8ab07522c0a631cae70fb62aaa5d1c0f3091e22aa394cacb114a2adc3ed8ba28e431c8439488c098c3180c51d4c5f810a2fd262ec7491205316e09e813b08c92c8e4038b2298b322d4282886508c9315638b8c2298a722c440387b898931d7c2dd4c43989a17da51cc50d147128f651e88a6987730ec4534a9f889a2a7a620c90b05a530ee28685b10f6130ce4238c32986f14341568889088a24ba619c6c714590d6655c8358986311744974c2f8362260c1694ad7914e214c56b8888985b171c0c283ea8e3b22ac38e817b028a03b2595c0fb150513665878a1316561362076c8ab030a03b2608c8b1100e30424a3c8a70b7e251a613c3ad043129de1ba87530dd1009e3b78763043d009601280270431143e3a985b8872b0e0c1e88ad315ce2c441ca850f114d2646130825f11b923d63fa84b0869f229423f834e902b0c8c3f9849e8dcb08c453b45cb8a160d8a214c141102a229c183806711e90e3630688850d6a22cc34180dd062a119c164826705961c443b7876d11ba0b5c451821f055a2fec37284290dea0d6c18388151152117c2e5838c8e1322a42eb89908c5f0c1c03386e0834b1c6435a891f10c6188c4c987090ede2fec0d243718ea60dc22a4c5cf0a9106960d281ad0dc1076645780a30f9607643174c259146225459a833106150ac645980eb0562308614d829686f327bc4104211884e1eac1088378982f272c1f64c1584be22ca547c6a3151d07660ec87a48a670e7429949e9963a27a2061c8a300da030a609c247047e04aa606c2ab1116246a368c7530da115b62b6856a8f672f443d948c386f60d8a35fc8ad0d7e230a44ec61f113904ce09987db11490c4609e850d06212bb645a886315d9221e09e8af7110e22a2601c8ab10de267457b437d90ca0df42af4bcf914e211c29f497d838e25f2560cac1115d2be6080829695171abc57c47d984820b743ec493380ea0bc236bca8b115e229c2d88933116a28ac13188b50a1a22bc429844d0fe61b5c2044933915e229c429825d126622c25e3c5f910952ede11981f514ed2e6646e821a893716c4226849a95172e6445a88af129e2a2c45a4ba585b6) (ReplayFast.packedGroup 6 0x25c101403d810200f459543cf91460e243b185d70786101a1e3c94111610b7609d82c1914e2c1437c42b3855a187450d421f8ff6000c4ac4193914e21241ba854083131eac49c87f518ce22920c0c1990baa12ba00ec3b30039057e40486dd0272222c511401d803a164c2ce83af114e22bc020c1811169007600e825d116100760208593078a161c2cc815f003a22d40c9801d116a057c02085930b0e16641e188a304da22a42a5838104c60624457419398be2b0c11881cd03d6190c0e78807153617ec4578601114609b40c9889f043d08a65318af8843f22a42a5838110d61184114898f05a6225430d87c2831321ac23088071032270200ec01d02be01042c983c50b0e16641d483b712fa228c5618bfb04da190c403876f045228242a681ab17910076431826302be06142c983c50b0e16642ce80f315da2b3400e84090f4225bc48a81890a0e07340e7876f0ce2229c30088a3055a31ec21d419385ae145c4ce852e82bf057c10f859d0b26201c1d783b304c6057c43181930d96147c159825d02bd0ace2048799115d087e12e88b48327218c12e87a082bf0b040de897d0c46201c1d783b30b26160c2ce864302be1dbc0048699115e227c4a681931791057e40383af0766087c255845d02be22ba10fc3b70c862f444be8553186a01045658357001628bc1c183d115a6318c58a882d100e2f9462b83af07660f1445a8cf103d622bc649821f1822227c4a68759163a284c6638839114e2c1442084bd161e0b8c5c28b250c062a846118a8f157217e43fd862d109617ac40b82b2858325f43118807075e164c2c183c50b3a098c1dc8009115e229c4a684bd13de1a645e488af0327229c1b7819285670e3c4c0429191522c6c38d8b66849310bc5e641f9839e00d20afc3af076627bc171851f02bd064e45382fb08d2213c3f882b283032224423840882bf18744ef412b839e294a08fc7f30c9501964a986828083010445a85930b3a229c1d983af115e211c44484088083010412e88b0808322bc45387ef03f20a3c148853504ba160c0798443078a04ec44683c7039e164c32181bd04ce07d444583a9114601b4408830705f60ebc1d9889f0082064c0bf8187114e227430180650a6a03cc22183c5027622341e381f9038e187c0de86030c862274030828f052209741d783b3113e331c0e785830b26099c0fa888b0752228c0368811060e2f945e88c57148a28bc0c9817f0302061c45387530eb20f3c1248c23043e296c61a8247047e147c678811f0eb624ec16682d9182622fc1608667100e1a6208fc553160a20a41c183d100f62c4c416807d18c6136441c88410bf2324c45382090a7a113455c81a514820e3c5408bf1180e2bf461e8855102e2f4c5428c4f0e521fea032ca8f1542019409d80f3032605fc0c08187114e1d6c429884712760b34456816b05ba0b643a0861f0c0622fc09582c10f2a1eda032c2090a7a1d34192811f00ca2924456411f823e04a4002803f0af21f340af47ef897a0b8a3e6c2dd17dd1d3631985fc8083228c11f821f0082299a3a0c23f044e087a160c7a7046a1f341604729900e2f5a0fcc8af0a6a229c0fc853501e6110c1e2813b111a0f1c1d488a3043208fc12383b304c6064c0bf8181030e229c2ce82b1117e0b643948a49115a0b3c16684bd0a3d1ca617a82cf059a218c51c41f983f207ac17a4713914e0dbc4cf46a58d46119a221c535115222bc2218c108ab7099c0fa45358e2622ba160c6a5058110ee454845f087614d42ad4713916a1dfc2c9859d116a229c42384088dbf1a8c4cd468d8eda1702342c59b0b1e10220aec06f07120572325ca9f115d18be2fb8bab1899036e455899d11c100e646588070d8e1d7c325862310c6036c34d86a30d3a18bc21688af0f96201c4e08993007118be40380db0ebe192c311869b0d3a1a8c63582d28c030ce431b451d838e0e32238c487118911ae11a836f089d027604e8a2e889322944638494888709744594429916624f436b88a487970984459438d83d61b92188c33b100e11c2172c1bd12790a560d08053024d08d648e868483b304fc0a081c4835b0e0c39441a5932a0244452416b85ca21b4458414391460eac3b185e6804b22bc131825d1162099c16582650592237435a81ad034a228c012864311160b5c44e82ad08862294396854f03b221fc43c816b115e18344228143060e019c54e88a705f21d34222823482d70a5440840258d6a009431f816a852b01bc57742358b5a21620ecc60d079505ae131825d035a1ad401288af108a099c13288dd15860b245cc86df04321dbc0ec88b10d821a34235835502d6117415641d984ba22c40d28671114506960d686b504ce099446e88af108a097445882c9034a076435a81a50c7e00920eccac31732086436f876f0d8211ac431862302d60ab422e8c52834b06b435a826704ca2374457884504ba22c416582c904c6190c44582d710420ab422188a50e5a06943a1883f085222a20d2c2cb04ce099446e81ad11160b5c0e388af0c86098c0e78821055a110c452872d04ba22c45f4887910fe188c431854f037a18344228143059206940ec844f17820e3412485c0835b22bc12e82c905aa1c440d6823513aa3044454423591460b24165826704ca237416a8711035a2044037825d11621db423541ad85aa))) (q (ReplayFast.packedGroup 6 0x11c0938965057212dc4a888ae825b04f4476401f959618b43328add15be04b445183a90bba007c2e485fb1202052c3b18476825b0b9c062812d11560b5445882c704c6052c23b88af027a186c45384bd077a286a096c807053102ce18780b31779011645880a7005e22940228c11115d0116454811b008a22a409d8b4715762c14453802f02362c7405385db058e00b455c88a5000a07f45558b0f164a17ac3168acb0ff203a458e88a9157222945878b25029a17ac59d8a51038217ec0a5804f137628645474045808a07f45554045915204ec5a38abb160a229c08d8b1d116200b44528291161e2c94054814d0bd62cec5988b97168a052415e804501ae2ae445281fd0c5a2b2c074812d024e094c0398a2f012222cc52282bf0bf5094e0e08035042b052c2fd41fd81620e0c5228a2f0bf62ad445941c1948a1f740588aa88297072c45940b382360b02053c02f027a029c0588a450382029c1c1802f0162291452180b3017e28bc0a588b28383046c459825d11da22c20abcad315cd052e452800d005a03bc44580d8815322a458e814b068d029e555829115720c2403d8b15005e03041638521005a229c58284d9161e1c740ed80a915562c14016802f114e2c3c38e82ab05aa0304163826302ae22b4459825d116222bc25e81c1116222bc25e88ad05560b542ed80a70d7e28ec15641c191ba222c10d842f115a237c1b687bf055902a6459802f04c60974459888b1162229c45784bd114a22cc0778cc7145e2ae45d980a9061201ec0058aab162a20b458284d9073e0aac2ed84dd04a607042d982d514c6025c51d82f1055a0c9410a41c1915e22c42ed8c57154a0ffc4748c3503fa201c547894d0ff6070210bca0f112908561b484a68383308c3f74157842e2aac01788a703822c140168b0f0e3a0aac45288b30fea274c077821502ad085e458825d1165076e5aa838f05ba2d1a0abc8a5052e076c10b80d8829b055c0a68b1d068f2cc44fe41db85721dbc19e81db0c461a3a0e0c8a5005a00bc4538aab160a2c3c38e82ab01821dbc2ed8263027a22cc12e88b1115e274c07787a70b42229c3b78935110221ec1a3887b11021f2c45381c10b6608d42358a08868f280c03988a30bba114445e84f9068d16862d088af109e16d43a3880e8b43002445280ef115e0974458802d05561dbc2d0821500e6280a2d0c13d114617741e18451113216cc2d04a0988d20bea501c8a501b20cf43b781df100e188c34747a78f4e22ba38ec14502821c724e9c2c7005a08c446e8b990a56234c0a2871d94ca2ef2148c8a7160a290455d829102762d1a060c02d114a22ac5a48abb05ba2aac0588383148a290c51780c10e39148667882cb19dd10fe45a81eb0599017602c805d00c2148421f499f84c609743db48cd8baa23324cdc067102106ae0d581d30bcd26660c78197117d265645585dd0ca1184e30985ff143515162f283890a89263e5948b3e93131f843f288c0930326ac10f444788aa111a4a0c1ad173924ee45888b504ba22ca278cbe50aa62eba276cadd15be13b427888c08a7b015c45385b3162e0da4225853c8fdf2f4454087ee87eb0dd41fa4939914e14341a347c3912a1f0a48ac9151165247639888ca8fdf324c5f2855317e221043f74915857e06dc49e490d836e288220cc895078d0aa61548419166911464518895166a2fe208cc451023123c62db88a7162e11341b4853c8d4b0cc43524253914e22b452482f484a322c430d825304a20d22465c5b30fb109ae1358234892b125445243cf91460e242eb83ce8217042c34c48c591621dfc5c0447987121d8c23c488d8b661c4a2afc2d3007e0e042af43cf879e1d8c0e989d283cb22a42eb838903c921b638b8998893b175c24e4859914e14343b94229855a1abc114417382e6229a42ac4cf098a008a054c0b30152291452c81a490331bf43db417382e622ca3d3c7ab12761e9a0b9c1730a1a22d4133826510dd127e226849e8b0f098c45a8aed11061b1c2c34393960a14ca0b9c81904c622bc0b983c5012a024c04788a3116623fc38888b1116a211c4318409101a162443c887f10aa103c208883f052e0ae41c948558126025438888b5011e23fc0428173078a1b2c45888a307f622bc42385b304c621543fa8a0310b21f244e448598fea228c45787ab0f5211141568609066a100a42ac29716b60ae41b78392907f1fd44714829921a228a1c9c8b111461db46128392903f0e1448b4819916623fc04788b11166228c32181c70bf51fbe6038bd48e431c8462347d986de2d6a3e8c36f05a51f3645288c702d31fcc22681688f331b344784441914a121422043bd86d20ef224ac32309290d760d28b050f9e0e0c5568a41114e1f441ae8b9714a2001409947958c4621a440187ba89ab2b9426a474d914617741e183e88e530ab44f782fe8e0b2b7c56e8b3116662e5c2be85c88df3254c33f425584aa22c2185c6d90616054c169464b889a112230ec5830fa5161e44988b08b072e5c00142878d1e0a1c34b454d91461db4182454b81ee07044dd4535900e2e2c459452f914a0c8c2e240038e3629444548003168a0af2238c0570d5e11c2255c32f09c610c2221c19705761f6221dc6b50a0e22b2203c76d0c46264c382844f070a27bc5914099827a04ec4764097867a013c51b40818132) (q (ReplayFast.packedGroup 6 0x20bc457864315f22f7415645458766218c45788a7017e2f7428f452189fa23043fe8698859322cc0e382c9169508ce11981bd043913be3dd820506a913a60858974896f202c4f444a1889e019400f446b915623244b242a9855217ba22dc853171d112645982b71279106e45a86b510ce183a20cc25d116910362d38935064d0fe645788470efe3234169895313cd0fc645183350bba20a2126c78110420934371410b82161a3a1f6c54511510f3e45484ff0bae226200ccadd15be00642778948847332dc65c87e714e2228c1af840104720d34460841b13f50f1e217837086a3004c006841d06a10e8e2d9837516e50dde2458aea868f22a42f2845b033d0c3e45a86cd0a310c0e3a98a8e85d7218c63942e78fe625b216ec643038e0b1e2278467100e0ccc45c4033915200cc4b084fc858b27341f842c3827a259445342c18c86071c2fd42bd915e111445d42af8dfe2062151c8a500b6015c3f9831b08910a66121808f03d60892148c8b3037a27da12ac0c70af1094e4ce8b7a842f22d435a8a98842b0abc6104203865e0d4a0fec6471345078e0798628838703bc14b41c195961f6c0ab41bf88360e8a0d6c41911610646453884f138505963ac8904829b06444fc414b835a1f3a0a4c26302d60b14307412d922622ba094c2eb12b103b6311880712d103a63908c448183188c52340bf8efe28e205ec231173102ce41d883d12122fc2054ca251145029e458886b1816157a04ec7670c3e2d4c347409b900e0c0a04cc3830c5902461c4876d0819020605f80d8808f16cc1ba885313b900ce350869f054615c42b5402f876e169200fc44f14f626ca002ca8110822fc42fc83768007000c458825d1165000e017800305860b1c1318ab9114a04f40198047000a290c0588aab0522007c5d985dd078600ec45380990ec622cc12e80f7115e02a40408a4301622ae415c8671057e2b2c316866515be2bcc250896481030a5c3fa80730ce2029c059862d15962a0c0408a590122027404d82028167199448084e88153190c10a40a7915e214c2ee87f50c1a1e9c10b81ab09f216cc2a04073915e18243e487a6800b00bc0028011005a1fe2002c047005e22940538097015200bc0198047012e029c16a88a5116603dc45782f101b21d241928763000a229c25e85b309f60da431082ac800b00cc02383c3005e029c4528263116603dc01a809701b21d24178832500e61774315800505721ffc40282970fea02cc48188a6816722bc45388e30b6621344278c16815322ac00f89e10faa2aaa039c3f907da16cc45340058066011c45988af145e0e0c555874904ba0f0c2ee862b000a240c453400584c6229c44a83c7115201cc0028164814f00bc0a586710065011e019802f00220034163802d015200bc008802d008e00bc006802d1166222c05388af00660b1c453800d111612f400882d50ce229a45d9896f115a10bc17a40a985222aac0588a430152190c0e185fa815329a433840a7805e004416388ab0182025410c4033915e22cc55c8a4501622aac14888a504ba00cc565862d0cca229c3828c1100e722a458e813b160a2d1c56a40458bd62aea019c8a50066228c017803b0022003401680fc806f2a3c351831f0df100ce5228ab9114a02c45558291145e024452d8a59084a10ac44a801f1146229c25e8263005a0b1c01786ad0c5a2b2c459803704ba16cc07482d5001a011415682e306d200cc52280b11556228c55c88a5052228bc0488a5914b610ac453802f003e12f4131802d058e1ab43168acb084a16cc459825d112a00dc02282d5097a0ab41b485b300220034253832501f900ce4458032800b00144a682d2808b2254074800d00e6011409e82b90c3e0f1c2f488a9098a130c25b813b0e66235a022c0a7038a0a5c3fa8044814f04f4403861f078e17a445484c5098612dc09d87330d1d01ce074800d111606fc48d88e9064a1d64403894d0bf9011630187a6806f29140588aab0522229c01786ad003e0b1c131803700be27ba01bc6430b66229452280b1157218b456580e911460b5415682e306d200cc1b485b3094e194c32c87a6806723a448d875916f900be01780b1148a04f4459825d04ca22c408d88ec805f2aac05982651165000e09e802f116609744588045116622bc12e88b10006190c01782c7005a229409e800d01ee00cc0588383148a290c517807301b202fc05e821901da229c25e83bd16a500ce0018aab052200cc5a38abb0c7e00da022c11b01662aac05888ed148900de017802d008e2aac45988a501ee09744588643058e2ae410c803711522c744538b05161e2c942f58b3b0c5a2e5c5a28acb138e0af40028a51008a01340288671114501164478bb3100e0112023c0830ff22eca022c333072900de45988af04ba3042019c8b3115e097409d8c111151007e4558b4905ba2aea001c00304ba22ca001c8b1008a228c04c802f008a290c0588aab01660a445d98ab9114622c405385db058e22944558b471576007c45188b1000600cc01b85fb029601440f182bf1165000e45888a3148602c4555812d160a2c3c45388a501d2098c09e8003114e229407488ab176600ec45188b1058e098c09e85fb071221ac0a58a8315c211dc1e285630ec60c141e784cf04a9000e58e80a9164a2cec5988b97168a000c0a48129057a) (ReplayFast.packedGroup 6 0x1f2442a44cf914627243e4869d069217f439189cb0c3e1bec2678b8088bf0ccc3fd40e18ff207ac2d9892c8187289445686c5115e22c445984cb00e62724339845f0d8a22c445788b3115a28942658073139219cc5e8879d14662f946498cc703d6188c2a986d518ae30d46118ca50b660cf42b083c50752258452285a104ce0384098801d168e030c40388b08187166432188d3111607cc0368811018628bc183876f00fa0bec34c810b15ce1dd451c45998262168466388ad11621b5462b8c35184632945618a2f00fa2b9c1998c11147103861d48a450b4222c44b08bd10c46154c36a8c23194a16cc4528ab70f9a125422680b10c7a180c2cc80dd046a2d1c3fd868701c200122b0c4cb116201cc4e481eb116616cc13282670ff224b222fc8a910d62484169831f065a117c34589a288bf22c4454886b1242113c00f823514061d5c30182ad08be15742b089f09347268c4f74a398ff60012496c91d11a6222c0f9806d10220c1c06f8b5b17060bea48ec7f903d616cc19e80bd09ba24b4169891d139a06bc313832500da03f2519c1eb116625f415f81c712ee226c1328b2f14d201cc4e44a25915e22c43e5885491a322a443588d09443311c0024a1d818a2472362c8af1162261436285ea9437143445a4913963a244a002c7d50b4e2d54002498586722612508c1730bb110a621488b2907f06c441f4a0f8a1a220c61942a185422e32124c0ab072e0922268c36f1196074c17d41bb98462eea00bc017002a06ec2684a0997521bfa501c74f0d3e19fa4fec36913dd25461db888312a127ce0fb826313cd1d6e3d3875b190927a646e8bf493bf2c7459289df071d06d611681b51835155660f8554841b31141068c4690772f6441d49139742244a4d1c45f168506b6458899317cd037e06f89a281c322340d640dd81c203742494429857e10a241dc6bf1075277e5828b9e892b125445249dd84ba22ca4e9ca6312091256226849487eb037c06e83f4939b10944654815889a20524e1c32505e124b606f892c9377112c55949a381ba0fca4d0c8b50efe11c24bac0df15e925a605180b9018e0fe24b0ccf1059233ba330c0d702cd0466453885305f6198408c853e92b318f444249518d8e241249ec5dd015124de45481a1164d206656587670d7620623e0c7671596290c5178a070d761f0238ec25d149e22ba10fc21f193115565dd85550e39244e59287fc921f2dfc454490d819e2c1c26c43f58b660fd2446c88d114d18e65908638869f22942d8834e92130f1410d49058e92176a47dc6cb0bd622ba478c5d71579235e36b81c9114922f64558077134122ee3098b9f01aa2952448c891116922163018884913b03d45d188a48fbf1f7c16944d591460cec26a80a891331d4c54e45b78b6e22aa387c1bd0e1d1f064518a430f8220623f3ccb70fce32e2421c90710421be241ec07f144507061c181c115711d9e565876690772eec38e882192122fb2361c8cf11450dae45686c306d512a60cc85dd095120665d089e30b21203e22688ae892b22943f984949017122c578438387062b9c57488fb01311ff658287fd114d20165cf8bb88ffb2bec332871b163a2e7a08cc5c702311eee3ad8847059917de3af84e885bf05ac16f87ba82671f4c0998b9e843f17dc10f8c4a8fdf228c5218a070d751f7657389eb016119461b483af07d516de2db86508b9322943f985c88937126c45247d58c96284a3e7c8ab091a0fda3dfc5bf0a5d172618d85c881831b24060427584ea2cba3cacb2514611e160b582df0c550de61bc82ac8ef3284445640b181622b9c57488fb17fd1d9e2d08ad315d2070455c8bfe8e6722b4390c60d10a6243c17a45a78c8e192c4168a130b4d01f62d0807c8e3b302457e46ff98122bfa37ccc0910851b8e6038afe81672a4405946bf95222fca356ca8101650e3e59e838e8ccb2cf455d435786ae2c4a32ec3571629002e1ab800a80f701ec589464b80f62c52323c07b001506960d287848c2706943e74591834a2c421c1c3830ef10f461c183d0816302c43bc415f80ee057a1c9c61305590cfe19f839286ef24dc2c841c3838622ca129c50906ed0276006825280c3018404e464580ae23c2159cb53056514ce19f85328ad71e3c2b5445b88b622b210ac21511650b0e09d82c28a7b017c29e45a38b4622d2316c90d116500be01788aa88e330c445a443b909e292a172c6c70875047e08f88ae83730b94459403d837200f202cc05908e118ae63988b4852701c414945758aea22ca30fc65d114501763c4805c8bfb1e5445841f9811a07e22f5c63d11390bfe32082fe84ab028c12a44d58db2135224fc47f135e127a2f4c6450d8a2be22edc63f13e50e6e1cd82ac8b9322942d8864a8b6b1dfc62c45038d9a140a0f1c18503c5169e5aa83448b4302c41e840cf91522c6c38d898e80d3033c03480a48af30e244358ae08ae31b5c64043118916177418845458ea60c6461644b7914e0dd451e439d873a12da277c1c7166d070e15381c285930ebc1d986230592147c15688af13de277a164c48b075e0ecc23188b3059209742b542c9875e0ecc23182c9115a1ad437182ac8593218c1d783b3059222cc2a283c50772118c27788a7097a22ba277c2ad04ba188c365863d100e13bc27445458a8a229a2b5c45d146515161d783b30a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c019829f115200cc45185d70eda0cb4454803311460e2402386230eda10e443584ff03ca0f3c0e882dd132225ba196c00513710a7e45687071145091611881eb1586088c1e28244806722a46088047006622a427f825d123d00ce454803318210646426884f0a4100ce0e888ad046201e402388a909fe00cc45a82eb0d9e25bc51581910baa22a20c8c8a910d6234449082dc80670744456823109de01e4454804710d613fc0f58bfb158609345578a2b072a119c14f87b50eea155c2ae83810afe0b7422588a90eea13fc0c88773109a00ca023c1d1115222c40238289115a214c196864d11610cb6131841a851313fc12e88b510ce211c4c882630a0e20320dcc8b5078a0eec1df85070579011e45482891146011c4548289114622c40e881b90c8618f432083a30c8608c41e283bb15860cb455743a38a9a18d41e5833d116a2644511888f07f61f320dcc8b1051206e445488a30bae0e243b684ff0b660ea438f890107b60f741ef84a10ac60bea023c3a9115a214c45185d707121db4345861f07b60f741ef8047074607dc2bd41b99152228c2eb8389056e074427f81bd03720f141dd83bf07fe2b0c19641b99136277445a81b90e12098c59788a518ea2de2196c1ef116a219c15ec8890c550a2645484ff0e1e22d443382890d7a1e1c3c48ab10e510a26456823100f21c3c45488b510ce211c15e849310fe21e42d988b5108e219c27f828918fa1c4c4a987ed089e098c406832d07ca1d3c2b38938865b1a0c18c83e118f10af645a8aaf0d9e098c30742898b66221442384ff18fa1c4c15e844f07ce0f7c1f2874f07aa25b417c85410a06159c156832d12ae0a241a9470f84ba22c2249c8b103a222a427f870f0c6a22d443388470d9e098c40641d191521cd4505872f0e721cec0e8824d1022124c0e382bf071a22b430285710852121a408c8a91416093451b41d1916222a412e8a0a803f1d2400f41cb8ebe18fc0e8405380a604140e5893281bb1a8c06e86968fef1d8c249475b8eb61ea2249c8a307860c120aac15509251f762b5872881230cc420880908f2b22a458d871b0f291f46597812c8f2322bc44a89bb089d1a56348895f0d2904860908a5e857b223415e454b809a152a340c3150d0110d665c89fb0f2210d23d6c8470a1a216461784690f5a21e432f843a8c33186434e83488f47002c4168b0506ad0df601f837c8f372f445f28553141913c65ec84f08f2f197c33387a68d6f21ec35b4487915e18344298b2f0dd21e8c6204485915e1fcc242848713ad0a8e457844d108e16cc3f982a30882275a305cc6f12d915ee305857a82cf035c21581668f070ea405c8a1c8dff1b8c41086fe8857296c2158a588c3b18743d9472197ca307c390472394622cb212acb3304aa2cc2353c07101461a9a258c7f309611a1e45681f70d0d0bae45a877f05d51c862a98bba8673131419c8c36861f22d4286830f00811bc645a886513411ba6597826300e51b965e88b570f7a1bfa362c8b3028a1c4235bc74708750d9e1bd83670b951a665428cf112c510a645981b708511a2e47888a2870f0adc0758126818321ac1c380c08d0f0db435b86e08bfb214c30688f70e861ac4485892913a1132e0e386e489672acc12d8c2e857b228400f424d800a09744594005800a0af41d788b1115e09344c243f5916a218c35e42bd857a22a427f80050ea60fd445884cb11a221ac49084b28bd7212435a86e8896722c42278bc1115d0af615e88b50a1a0014458891f115d0af619d88b3000a0dd445885b3114622bc56085090e42093445284b3057a2db40f98710857b16cc45988af0a12228c002837511622b0445284b30e420af40f98710857b22bc429875307ea0dd42d9898d0fee17f415e84450bd622522fec85306ea10bc544871512e917ae0e98546857b22bc3c182bc8b3322d43bf851f05d5164e0e3838a8b170c8c173456197961ff2297c8e5165e238a294c5291565142644e80eb0929133e2d987d116e508d63a48164800b22c400288af046a133c00288af075e132c28588b311360da416b85b30a1212cc38845098b6614ba267c33b114512ce0e7812b1236023419284dd07d5117e56987dc846b22d442388630d9a1dfc3074005915e001445a88b10efe218c423860f0d962612070c5971589030e3cb879b0469001645888af000a1e044c240058186143467884ff115a1b144578c93198e07ac2a988b111661b5462b8c35184632942d980e1099e0f141d4897d0b16164c1ff8a4517ca2d1c5e885a108be00140588ab909662052267c8af0186038445886230996166436288af115a07ac06180e10a1227bc27f88a9027a22c431188b3099e09941338561100e22c22b0c561016e031434e834917021bcc4b845999146272419b80730f921a741a48b170fda1fc42fe87230bd6272c378861e8ac31fe40f585b3067a247444581f300da204418380df16b60b4c21287310c4d133e0e3897704ca29a2070c8b10f962152061c8af1162030c3c08984818722bc0618c111151030e45780c30fe62ae418488b11166229426588ad0d8a28945198be51926331c0f585530daa315c61a8c23194a03841e283a912c200741ff8a45168e2f44058845f18220012070c8b1115e030c3f887ed144a188c26584cf116222bc459826704ca22b43628a2501c2) (q (ReplayFast.packedGroup 6 0x1834429835b14ed016636f897080a316b42a440478052009c019826504ce097446e88b1000a011c131825d1162009c429860d13ce001401488a30d6218440e54047808e098c429860d13ce188c451876d0c860324347846710061a8c34f844f03ee0dcc1bf845b06be1d441548796808f2b0c399402784c600a445188ad008e03440e382bf01e2034445682310052228c019824d04ca099c0f589e911ba009c02881c90e22046c07c806f0ec9014601488a3115a08c406881c703d604ac132826711ba009c4f48047049a098c01988a50b62113435b85e90fe601641a58b1700ce041402882f100861712033c8a511461c4403382d70bc6220446d4067914a11342d88265115a098c451871102360b5c03380f9118e1d6c0378a6f0f8a1f1c07040f1916a0bac286884710c6283c36686cb0d9e0b9420481b908ee264443f8879000a03c40758b2f0ede22d4423850d08120bac36586cd02321114394411990f221fc5d387a881e31dbc13188a5118e1fcc452844d0b62228c2b681210f8a1f1c1bf80e1936e0d7a068c029008e19c445140c991461db432186a50c46098c0648467050e200c34f869d01a2190c233869f11461a940e681cf04c6099c469871111ba03e4037835f01e20644207879081a322d4286884710c60fe4204837f01a221e41af846905520bcc4db4047915a00a445188b104ba09844c88801116a161c02381c71446072411c40479162097445a8263115a2004423840910f221fc2c3899104c2097c01980e3056e00a4451876d051e03ac0ad802911460cec15180331162097c14781cf112e2d1c12e88b5061e190c44282611116154c5e88be504c62004423840910f221fc2c38c57198e324c6538c230052228c02380e1089a1114144812f0231038630b82d7116a22145e888a30eda2f944238c93194e2acc21380e1040a131c34986df0cc6197c26740e1968e154c45a8847081221e443f8cc711460bf41448119077e0382023c8b104ba22d432188850052228c3b680470d461a740f08445089604bc64141e19162200412e88b50c8600a445182630546011c423840910fe1a743518ab3053e16043d6415b817a288c59781ef05aa271c44787850c1e0cf442d830b03c218f418984451566056c423887f10f2228c3b6833d10b60c2c559842704fa193c1d4885b067a228c3b688a301e2272c46082ef0721056e06486250e0609ec1af87e302b50c4e45182ad025e0e142ee840083c3216c451876d108e011c0f086170e062acc1af844b0e610bbe37d82ee8617228c351869d09fa16b42e789c506ee0b4a17ec41307350a8e01488a3067622c4400825d116a0a3c1878643110a00cc12f81cf112e1fcc1448b470aa62f4401488a317ca098c423840910f221fc2c38c57198e324c6538c2305fa22c4400825d116a190c442826111160b5c01488a30eda098c423840910f221fc34e866d08d20a8c559829f0b02216217ec04712ae04640978597098e134a08cc8a30eda33bc52185a10a9a0bf452185a10dda1bf408c42fd8c1e1bdc3818119986a0462151c8a3088a112c09782fd0b0a0c2a14fc87f10f211a434f8847053e26242d68858853f1a74451876d0bba0c2a147c029114622c412e88b5047322941fd82a283c3228c3b6804712ae1894381827d04f60d7c0adc34d0fd50526444812c82570f0c484411984722882064c76d09ad027e451837306fe151c0e9835e808f1db434b402980f20a7c196812b008e22d4286891f11620324196829f008e22d4286891f11620c3c01980e30d6a183409588530342190c0e3888504c6161c54a889302920a3c35e841b05ae01b4487815b0052027c19c8885119221e443f850d0c1a214c08c885b0d6a18340f086b510a61a8c23484fd0cce16b44948859089612620f0c6970dee2a2208cc12d11ee0de410b83730afa046417d80430b020c4a064c3270796288c399409f8ede1d4c3798638808f00cc03c81a1053e0cb4095855b04ba0014388806d13aa22c413180c901d6027c31b82bf0486011c0f0895d165e17f2064c25d1162071c31b809f8ede1db4515809f01910cde22684b0865b22943f9829f0c1a11344298263084d0c9e45a86b50a1a214c4418b62853f01e4456829f1162001419388b505d6283c367850716421dbc31b4327846207ac2658a2b0c6d0a7e14f812b115a098420e825d100222d403c8231108e098c2048aaf110a00cc12f8897152a0b5c46482ff0e5230dc26185b305f20f4c19340b5816a0e1a187c1bd08910b7619185c4853f22942d8847f09290a2655c80b1148a09161fd846a842f190424c844f0d01079638c83730c0a116c35c816483c3156c584404791ae099c5db4033915200cc02381e1116a219c10b41e1915209746084047806622a44568047038e078445185d703ca22a445680470512193450541e59162001437887f7048907860e3823109de0e3450540479152011c01986f1049a22b40f58231145618da0e8c6430c7e23a2023c0331152011c45181d104ba22c20e8c30f066e0efc2a64047915200cc456823100f2011c0f081d103ca0ecc18741e584ba22c20f0c8e9158607bc28c41d1806622a414f81cf039a07440f28033115207842d2429f916a219c131847083cb22a427f8033114a16c446641d18baa22a2023c8b11152097450540339152) (ReplayFast.packedGroup 6 0x12564598471099622ac0e388ad03d6229c457847305b2110c0798a73042a0b44113823d044a024c04a871085a322fc3868494842703cc22181c703d60d0c24f8427117e1c3410982d0899722b445981eb08e20b6445388af08e6204c45881c712fa021c265844301e605cc10a849f03fa12c2265c8a7010e17743c188b3115a25f40f58813038e31943e7850b162e22bc30180011162227c114862104ce29a412c8895133e1e9c0b5886910ba1fc43f687bb139614a2258c5e914c608a458b881e893f0d0c10d822f092d0b6616782d90599125e4cc89f9117d125611782d1830e0b42249c90316c1019618f891911d60192244c8af1162323452e82b9165d121e5b78c27160500be45585d5005d11ce3df88a488e322bc4548ad9182105865df88a31152071c2d9897d09fe12f428b81611606123411483dc88cf0da429840d792fe035c309416982d2229222dc81d0c5d08165f58204889330d41004119915a1ad408c443d9146281c5218a2f161e0bbc078443991461d8c480442985722532213c26504ce21bc20641f5986a22c436a8ca517a21ef451386e504020a8c40b8717019a308c0fa428f819625641474413915623544b94411883a08b41124295823a07da02cc8a5056e038c23f805905290cc6208833117c10f5611f83d4881b071c1c543f38ec61b1c545431b834e11b2058c0b1161e28bc5928afb0cca095418d43e79106090c2c942038822138c10143e580f607821f1c1c707bb023c1edc24307150f56113822487a70dfc2f343cf8dfe0efa1e2c2430ff20e2a1dfc20104f60bcc436897e8777146c1a3439b945e0e6a1d1cacb145e229455c809906710e8651787ee819b22c465280cc86732e7c4f183388737228c5218a0702950e463b58008870f2564394437792821eca1afc20f13d90d6e45182d319060dfc1d68a790a710c9e3a9831f006e16e432180e0842f326410b832703960d844ff81b8869b1dfc0d64339945e0ce45cf434189d60d4a19cc9970c2622ec062879c866f2e7c4f18612865b287c105424d943e324c105cc99042e0c9c105824c825330a417940d781ae10ac0944239950a0f6450f8bad10ea072c6498361041608e20a9c15307e5082e65f86d504150c9e10888750daa329a18dc79d0c250c562078b5a862708fc395430f837a1762185cc2305e630a42a98ba885fb188c4038333052618dc32183b885e730d41008c39040a09ea0e0c3d103810a1e45a88670d790a1632e8a12843f06e41b041f598522a1461c81f483af22ac09b8af683170ae437441798ec62af20aac0d115f5051617983828087009c459815500862efc0a24155915604ec47041458c6a22c206ec34112ad03365ac86d5043d010e06680271146010c36988a51581033631a88b08143154c37140538aa6241a021c8af1166009c45581010142228c369807712f6066c0bc85c70d8a014c02185c48143028445740c182460552050c8a3115a22cc14280270da622ac03b897b0202188c0cd843d028a14ac3af8525115221ac06088a5089a05e42e3863f0bd21fcc06e86350316075c15c802711560404451819b00ee1494454897b028a05e421e888b0dd20994388803f01fa0b5402680a1055a0334037850083af1a3c0eb87b883171fcc0c58577063608a2142c6351161087e43882868417329c4588cbf198232dc65c89ab19560a1410f4133984622b450f8c43188a311c107881b041604cc3d942538402206c1cc8c1d04a50bce4f5815685df02c44f5804685530edc4e94027804e22ba151c84b12fe205c34c4287834a32fc1438360853f1e64156428f8eda26a42e8424d83960932143c3e3032109f65f28553108109ee40b8a8504a721c45ac81cb197e09361b0823987c606e210bc3a1196108465268872840b30fc6284201987a21420facc3d18a1079632388328017002c41941e18c8e20b20e5ccef0ee107266778488837333bc2f841a599e21dc20c8ccf10be1062641f88a682cb098c38e415b8b62127a009c013107904ae2df8814824324f44514119913222b202bc0570b9102765ca88aa810f17741294061810e027202fc05f00c1041602f864481f3103445540f18f82228a070c9f51165034603e81a4819715ac458403d801a00f2064c89d0add027e2aa872080fb0e0c2c84067830a057a031c1ed00c50166273849680a3228c31380cb067a0e52013c0271165011e03e8ae6806723dc4e8402997a213c2013c0330052228c131802710a6011c0e382bf0ae2235c36b88a50c1a06245978051004e098c023860d10a6071c15f8571165e109c222802911ae228c3aa826504ce09740fa88dd1162016436b89151149016602c86af0bf901665fa816503ca08042434051916a11cc2868429123e1af4458885b10c2097c1308991112e288c0f28853084e111447b875506f227bc227805b077e084449888c900a20c543ef8776808f00a4451833b004e011c45a850d123e22c44c88261056e1ad413184730052228c3b6875510a6016419b860d114a03ac1878b2f11ee04b41bc82d5042e288c3024059804e011c45a850d123e22c412f826310a6102443c86bd10c2216c35a80290066190c0e783370c1a229444b806711461d5458c88c90a1a1db442985ad00a20efc097805d186e1114263809f00b1019e27e806712ae1fb413e87aa80cf))) (q (ReplayFast.packedGroup 6 0x241c2ca83fc83ff0bfc45884bd07f20b4c31e89ef04a2186458b83690dde1bec1b140f1916219c44514097916622bc4538733102622c40328087075a0ebc25e82fd13de1fec1fc80c514a2021c45788a71026304458e88b1075e0ecc44f84bd06f2308c36a8c930aa62f9401780870b3a2d1c5e88a2f07a207942b988410bf20edc62b8813194a331c582807b131e2d543cd8c350545019645788a7010e0b1c459802f0e6607ac40988b1097a11cc0e380f1048628645a585b304c6099c1328a6918361fe439d87350e7217a4032831b05a609440b582cd03fe2dec38880ef05aa025c178832505590ff658288af08e61b546498bd1145e1e741e38a450d76055441d8cc705450f1e3c18c76864b0c94233431b9196075418d429d897a0ff2078c087115e229c39981eb1166071c5a5881311461e0c61a85dd04b20b4c5e88a2f07a2229c01780870b6622c40e383150382192c0f08a43115e03c42cf88391596186c45187830e6607ac5a585dd04b2225425e8a071926098c4cf807310d621a442e829d0fe61fb458e8b05078e272c6638ab907462c941ae837506d20fc41c78c2304521ab462b847087fb07f42584315915e142415f86e8858f22bc4548c1104ba22ca11ac73b0e6a0b1a0a1c089011a1c4208ccbbf1161021e01788a7010e04644158831104622bc2258ab3046e260c493853e8233229c08c8473115d046618a88b31682228c08c867104ba22c208cc315005e2d0445188a7010e22bc08c88b3104a20ac56c8251046a1cc43a487630e7e31740a1849307fa0d6a18ac8af116622a412e8c1081ab0dd40fb80d484d70dbc18a4227915e22dc169860904d5021e04388af08e6229a043c087178622bc4548c1104ba22ca043c8a71166228c4578733010e10644588671115603cc53981eb0886071c16c821505a2089c11e8225012a024c388447191621b546528bd117b21afc421883b0546109c3fd40cd88920332186c7d30e0a0c32210c9af0255008e2f7802282ab15843ed870515720552162c9cb06320b1205fc6a70ff502ae3d9879d061900be01782ff0156229c21088b10196218c28f80bf115d10ee29e8c8e88430974459435592b20bfc405851f16ee1ca2017c02f114e11cc457402f805e10844588355178619c44514425915e3224259442184ba22ca1f5c071018a0d6a1aac0ab07d622c440388a908c2098c1aa43f391520e042b2878c87d709744594091867622a4282886707f61db44ac8921077627bc1d2809109310f5634e844f0e621f621c8c31f06610466456837502310aa643584610baa157a055c8a707aa16cc01788af0e6607ac1f983910ce212f445180ab0c7a07444f782e30eb20da43298b5b07d610ec32c842104c61e9a055c8af07e622cc12e8427145e0f4458283e500f600bc1f988070c460a4c45788a707aa22cc338825d18222c7465282ff097a0aa462b8a45198e1b54649855317ca2f443fd8c3507f20314055879d14a2308c4c78839108217e415184250f35109e4038263129910965188b25161e0bbc40c43f9900e188c14984bd05fe0b1c16983f90c321e0444f86f50dd62c5c171891687f3201c3118293058e225416987b70de618621f9c8b304ba22c21e3c3a9176902ae4c688530c1a02ac1e343d5915e229c239802f11660f545e18419114619c445843d5915e22a4608825d116505865178b0f087a2e4c0e0408791ce22a2017c8a7010e00bc457816115b62b64458402f914e084c04388af0c1a229c429802f02c216cc3a9837515b222c4459873312fa04741ea88a7010e058445988af0e6625f44c686b317210f5654681f704c6279a017c087115e229c429816102e626342d9802f0ea60dd439981eb15b222c445980f3038e110c4be82d9042a047424f86b10bd22a3458b871516b905860b088a7042711cc4574161810e058401788a70ea61ad41ba88af151a1c54424860d06e222ac5e188a311662b6407988b107f20c7c48184fb075a23e20b0c02f010e1d4c45383751786228c0b086b10756317456c88af1162214c30689f315190586453802f115622bc39981eb116603cc0e382d914e6085410940d58c0e17aa017c02f115d00ce51781c110322e8452d8a5901aa109452a402f810e0f54358860d114e214c1b888a914c21ccc4598375005e18344298753076e1cf445588f307e618541318032805f23bc4528ad9005e22c407985e902c22efc451883507e615145c443f3914a03cc0e38701165d0f5645388b3038e1ccc56c88b1177e058445183dd11550df65df88a285ef11842f2837c845f2c9402240cd902e30a406681af840a2a12043c8a708e2021c4518427115e22cc45688a7010e228c12181c703d606bc286848704ba283c45841af914e11cc04388a308e222cc0e388ad03d60b640d7844302e60a6407983d5045e0fca0d7c8ad1166021c45188a703d6071c1218813116212f44be85b314322c0c28584950d5e17a411488c906322b1c19582f7035e130444a84c904c6008a24ac243038e0e2c04680890e21109e5a08473115d0fce10a8496810f22bc23888b3114e22b424a808715b222c44b4823507f630cc147c51107e508d64538473115622c413180f3168207ac213876f04ce09944378863046a12a41288493074e0a3a043c5dd010e1434575864d091a22c445788471451) (q (ReplayFast.packedGroup 6 0x14344ac833b070e11ac02e844501e6100c597825a8057324c66388a90342038c0758c3518ae0efc54a81f9005508de45a88630efe211435a860e845f008c17f87f30646001445a88a7187631bc423844d06d2056c444825a811b090c0e38089871602240468a94841722d410586cb05d508ae0e383cb0789086645a8847089a05a41fd84848037112440b8c3517a22f640148c29040a30e410c8a8500360f3c4c0824c843308145428c351872112440b83cf06be0932105c44100ae16620ffc7f30c061e2a0fac96b0815008e01188a681ab035416941618ea603520aecb1d145e0e0c5218a0500fa08ba043ca2f07a2192c58284d880cb308c5ec883b00c9008e1318161000a22d401188af08e61d2442388ab116603cc081815d004622bc23981610206001445a8847010e228c62e876303ea008c00288b5115e211c0b08087114607fc39d887d10ee22cc0e38473115603cc1fd810318ba1d2415a8b2f11fe12a447c8439116e089c4ec87e10fca0b1464841ff916a0fec147840883eb22c44b485e910c6119458f8acf066a0d6a0aec63f0ebe256407a803710ee21f404388a307f60cec0ae89550932112c2298ab30fca272c5b285d3097613f45364161800a22d401188af08e61d2442388ab11522984282886708ca22cc3c480f30d5e239c094883482bb09ac56886d88253141401b88470b8e1b9c63e84a113660c643c9888906d22b22081c8ab075a0eac4a540f5916a25643638905076a0ec4567804081e322d442385b481cf040c0738168805732dc4f682710055008e1318c57000a22d4457884719262d244558bd1145e0f4401180a304aa25a44d5844b1162329c559822b046e2b7c07880871146290c50380470c9607842b984731166331c47f80f501e623e43148acb10322c1429d83a10b3e05545aa8bd90d5a1afc0948bd117b22d2451783d1008e192c0f085730d5a2c1445588b301e62444663826318ae22d445788471926071c0708b2f084a045447a85051572308c58e883b000e17e4185412986ea210c0148c230aa61b8c09440f5915623fc4bc40f18046001445a88af108e22a428288a08047098c62b88af169222ac00288b517a228bc1e888b3198e03c404388a31486281c0118be50aa60fec4ac876d08e619c4473833b01e622c465383eb11fe24444bc88f909522b2c0e08819160a14e41d082850b4e05545aa884117b200a459688430dc603d445a88af108e324c1d383a5159e11145c38773184630a41798cb7147e09c4139856902b903d612c87450932182432187d113dd008e45780f1010e228c5038a43198e22cc1318c57000a22d44238c93169222ac5e88a2f07a2071c1fd8161075a23fc4588ca50daa218c239825101e607d445888a3116622bc50080f50b8e1d5c3a7826b05a609642f685d3099a130c01141f59596070440c83a10c96167c0f0883916aa1ab40fa8b1d164a01145ec86bf108630d41e78b5703fe1d4c611883b089209ec4bf87fb0eda188c065880713de2f5a0b0c8af0e6622cc0e380f1010e228c5038a43198e315c6498b49115600145e88a2f07a225e42068acb0382206461a876f048208f423983a10c96167c079821503c220e45aa88f90c5212a458286ad030e05540b18bd90d7e210c0b08b1d07361f4c3728ae30892205c0ce820b021e045456e8358841703844588ca50daa0f3a0ffc8a3140e290c517890314a21f4c582833683eb22bc23988a30e1609640a5419d992622bc615820518722a141058a1f18aa116a0b0c8a31166098c45a88af108e141443389b90dce2034197833505a6052c28f860912221f420a5c8b110ca11842448053818a014a07ac903116622ac5008101057e171c29740f184c622ac45480f105d2001445488b50a0a0a1c6118b4917a22c6c51783d10e3607942b9855317ca21042fc88af108e219c40686cf0e66331c4598c57192622ac07a88a9115e001445a84730e16024207ac8a317261d040e0847318220fcc32580f302f605340678631160a06745aa818702c209fc3cd8c05005230a41798ca705fa201c2308b7081e3001445a88a90a0a098c457884710ce203439988b311560f8c45180f111fe23b445840f1914622cc0e388a90be61dbc23983bb0e162f1428f409784320e2c36782f4810f2d0404e88a501ea05a2032cbed0615014e28282f680a313fc2b184590939001600288af00a209744594051884e22c2017c3190cfd0016453802f010e22cc002894f10560144417805300c901b603880c516bd019645789590e6609741338265116203c43fc84bd0e520bf41b281fe80a70b2412e88b080a3021c0178005104a20ac45788a70e6607ac45981c716961934128805107ce0224046871080a3228c3c185dd0ca900164578065058e22cc01788a70e66204c6088b1d116219c45228535010e0bfc25e809701e2154c5f28ca5192616cc5e88a2f04c6099c13287f905fa1fec002873311620bf46088b1d0ce2291417f84bd0aa62f942d98bd1145e0f44321888b07f2331c58282d700da03141b788cb139a074c03d83e504521e74528805105f6315c4c788190296165441c8b25071e2ee43e98841165a2f6402981f4800b0ee426e8637000a2b2c0e082850f4620e442081ff018a0dbc46581d30f3a294440c8b25186a0c6c5188739085e2cb462b8c2305f6) (ReplayFast.packedGroup 6 0x8c4578473114d008e4568023009e001456c80d10282023407b8710811b001401188ad009e2b64068813f038e023413283c4811b22b4011808d1156013c45780a7163a2d1c5e88a2f07a2001456c8b0507ca15cc03d8c9312fa229c2d9813d1162071c62b8cc71846228c521843d140e17744ca859f04b22ae40018b550c262f64356883b0bf20b2c0668ae3061a1f4c565831514a1029e0028ad901a204fc0a0897d038e229c09e80a702862a92053c8b108c221ac2ea88a304b20144154818b014d03460e388a70232228c0a183da809f0234011800501a2050402780f70e21013e011808d11560edc45385b3000a03440ec8ad9116222bc14e88a3097a04fc0a0874904ca1c443fc82d5009e0bc4192822881a322ac45388a907ae2984246848b1192298c35788af15f22b64458408d80461934002813b115230444574065916a1dfc5434059838a03cc0708a75152a235402786290226295a011c8af00b2008c02c88b5114e211c002813d00ca22c43bf886308c9019645582b50e9222d44538847038e001409e86c701a611cc0798b2f1916098c53a873f0e76119448c8867115223f44ce89bf00da2714113405980ca22c4453805905fe035a032c2b500b222b44538473038e22d404682630499016645a806511621dfc36a8c2317a228bc1e88b0500f601640e084d916922d5445581c7115a0f744518a0715960e8452188a708e603cc5878c57108e001409e83fb10c609444068cc702aa1b2c5ec883b02c22ae46528c2317a228bc1e883e500f6070426c883916aa1ab42fc88a3140e290c56588b5114e324c1798c2916ae0e744d2870502961f4c58e839a80cb229c23988ab056a071c45683dd114603cc45a8847000a04f414b80d304c6097c206876f00ca22ac314899d0226077c178406591520d1c43383890bca203429c83350a3d016645380d1116a039c15f88a701a2071c45a800504c622b412f822b00b20afc2d98509038e097c11588b5108e04f41318409005a0a5c4be817102da1a142c4840d02d21dbc03280e30272267407d811101fd019645188a9033e1314182405980ca22a4126805881cf22c417586cb0d9a1f72068c14d057e22ac0e3898b054a324c45380e7021a22c437482b1198e04c445a877f0daa32946118a2f07a22c141f28bd1169215cc03d88ad07ba228c5038a4305de13645aa86ad0bf2315c4238005027a0fec431880d0d9e1b2c1a18bbf11fa03445988163029e090417640d182c22ae450280d10ffa2f6441d82f318522d5c3e98b9f11ce2c720b0c44d0b7e25140d88420829b11cc453410d838e22ac0a688ad07ba229c07382bf000a23fc60a810d11ce22a2086c8ab01c618a409c813711fa04344ce414d88e6229a032c8a7116a219c4238005027a019413188a3101a1b2c12240598b66142445283230fe60864451820b00b222c2093c111024d034e47f88b2819b308c066402b916a07d43d04005800a22ca011c95111690016011802b000a254445a40bb8d821b44394402b805622ba05ac08f071502ae58e8b2514621c144ef40a186ba269419f406b908e16cc3a986b506ea2a341cb829480570014011802b116a0d544534065916a02344568263108a106a015c023000a229c0ce80050046229c17f802b01ae329a015c255045e22940028023114e1ccc0468be517a228bc1e88ab90706192c0f087d51072154c4208b1d115222d458280ab148a03945968907045e2ae44548b1d145e0e0c1e887d5114e09545828005116a008c45280ab148a0394399808d17ca068c66388470a1a16cc62b8bd1005602c45a38173003a03cc0a68809032a028403681870c86019413f8a3f047e034c035406580ca001445a8847004614342d987530c1a12dc0c983970606058428940659846324c3cd806481432c745178ab907062c3c59288a9034622940b980f3101206541c580e1030e08fc14d810f02c62a4c5dc82db074624dc07180b480572f4412a822f114a001401188a70e6602345f28ab911522c74517838307a21f5458288b5015629140728b2d198e211c62b802b0c86059c649402b84aa08bc45280050046229c399808d00522f445f28a2f15720e0c1e887d511522c745828b0f164a2f6405d8b4716aa2cb405088b5015629146638c3518ae324c00c83cf159632dc07181a1005609c4219419d916212f417f859881af12f42cc4065945e0e0c5878b25186a080413d897f188a311c38b83010e4a160c2248a2f00ca09ec06b8bb881632c745178ab907062c3c59288a9114a2bec02280b1036602dc3304167805202845e88bd9186a22d41e7801b196e32e44d58c230fd2183435a837106060b4a072ca2f07062c3c5928a31071e059c30940bb811a2f940d18cc7186a315c0b980f3029a20241c580e1030e08fc14d827f1926058c39183ce81571ccc4ac82ff0a1a16cc45483fb048a0e1c61b817301e605340ca82e105f2039418380ab039e0734445841d00c102ae45481a30716038411f80bb174a1c3200ccc35040228bc64983cf102e32dc65c8019135606743f480aa84ab001401188a7116a211c286822f114a228c1d485dd07f61e0c12c8255000a22d4011822f114a229c0e382b504c6093212ac2ff12b20cec3b68387111211ac02e844501e6126420186430c1203845a7424d91460fec2ee83a9108e)))) (q (q (ReplayFast.packedGroup 6 0x154c5f28005027a2f4451783d1056e03ac60a82b104c62cbc14b83cb010e09341528a45034602240268b05047e2d1c03d83e502c615cc4c7884116aa2cb4483804f01622f6401486ff0036308c193808c809f22bc423811f020a013a016c8b50046007c45388af06aa2c744238c9312a2315c66388b3194e22c402c85b30aa62f94002813d17a228bc06881a300da034445a8023003e229c4578355163a211c649895118ae331c4598ca7116201642a98be5000a2f4451783d1014e2ae41c1864b0faa078441c8841005a097c58280910046256400f82ff114e16cc1d4876d07f60f5453584c7186d024652280e5165a241c0268b470162059a036cacb03821e8c14288391082024455c809901a605bc09b8139003a2c14445806b00da098c4888b0f016a0a5c6118b2f164a02ac11f829b054a17e41138b2d02ce058c4d2880481a72b2c5178ab90132008c2a98be517a222d400f88a7115e0d543d181c1050a20e44208b1d108e2564649895118ae001409e8b47048a2d545228b2d0066241c592804502cd0246191847f0256138c63782e6809b068445980eb056e038c09c899d111602440268127052d0346453801f0b66008c4518b0107520f5430b868c814f0c8c23f87f30256138c3054087914e22bc423801f07520fec4f78445025a096c32783c680b322cc00f88a7010e016428b89ef097a22ba02cc05904ba22c2043c01f1152008c02c88a7010e16ac311880708c20e041498164810f016412e88b080b322d400f88a9114e0d544574047887622ba017c75301a9007e457801f11660014455813b11520974608401f9166229c00f8473115d007e002801f116a229c09e8059000a04f4453801f116a212435a88ab005e011c0798139026e222c0704059916210b41fa404786ea1d4c3fa85b9063e22bc3068a890b5207da017c8a7003e22a4002813d04c60a1a00fc8a7003e11cc457401f9156029c04788ad116a008c0028047026e04e4459888b0772034c45580a7011e011c45980f30c52171c4568023000a04dc09c888b077222d4453813d01c222bc423801f194e218c3bf82fd0c02062440684450a3d007e0118c231692011c4598a2f1156029c04780f30c52001409b81391116038408a8ab90706043c56e808716aa1e6c58280590226024456580990ac200a461482050aa62f945e883d107ca15cc42085f9089222bc3fa85c7198e229c09e801f116a229c423802312b22c145a4855317ca001409e8bd1145e02e403880c506de1b9c03687fb14a21e7417c8b1d074a2f8c5228c570bc208e200fc0d1116a22bc42387490c7e03d400f887d10ee271422582090f121dcc1b48469005e275a069c8b10196218c311880705fa180428f88af01870d3445840919166305407e4047915e308c0118b49145e229c02381c1012230a40148c05160a2c3a048c0231692011c45688a7115222d445580a7011e001409e886707e6034c6538091148a331c4238b050186315c6498023184628bc1e881c10c9624345aa879b040a2a142a98be517a22c6c45388a90e3607942b988410bf211241cc82f3042e27ec22d842b06ed030e1318464803f18fc00f4047804622d445688ab014e023c4548005027a229c43383f301a6329c0488a45116603cc611855317ca2d245e88b1b145e0f4438d81e50ae621042fc819b026226f42578b050186001409e8c7d160a229c5178b0f00b2011c55c842b06461ec423e89fd05cd030e061807b0b3e1e54602879b00520342069c8670c46201c3bf846105fa1f0a068cc9318ae112440b8cc7184630a410282f3150a28fc107832d186a30e2048c8a90bca05dc04840c3916a211c3a4863f02521192053c8b301a622bc45a802312b2001445380d118462d2451783d111562c1421e807b0b3e2d543cd8cc7026e04e444588fd11460fec09e8c9311ce2c7459280e7115600140688b05087a239c58e8b25192622d4453884700462564611855317ca2d245e88a2f07a20f942b988410bf201ec2cf8b550f36331c09b8139111623f445183fb0eda281c521813d0e9218fc03283ab006e22c465380a701e603843fa826311fe2a544de82d5138a24bc15640a795960e6c05380c30cca2ae4014830d18521ecc102881d186a094a073cc5701ce03ec45580f301c21fd4423826311fe2a544de82d5055a1114259831f066212942568ac481f719c445840e79846008c2a98be517a228bc1e883e50ae621042fc8449102e228c453839b0ce219946538029185208141798a85196e32e410b82830fd2187422d40d3915e11cc45340d191ce22a2061c8a30676229c002813d19721f9c4fd836f0db206ac1358bcf0bda16f4061404f8c12013a053c7f306461d2431f81ff0cfa058202cc383160a2c3a011c8a70426008c4538059131a16cc1ba8753000a04f44578733116625f408e808d90a6092202cc8a7000a22ac046813b026e04e445a88b3038a029c45180d3014e228c01180051156023409d81370272229c09e88b3116a2124455805901a1034e121808f012e22ba068c8b104c60fd2053c8ab116603cc002808d027623f44558023116a1ad4453884906ea1d4c002813d115e183448f8a891162034c25782630b8e273c5fb84fa811b22a4046864d182222ba046c8a90046229c002813d04c60a1a011c0231165013e30181608047) (q (ReplayFast.packedGroup 6 0x1264578019000a22d43bf8863100e253445180cb0176006c001822d116606dc14b81dd044607bc20340318032218c4598003054e1fd445285bf089a13d418e83170a3e030a014c8b304be0984014402d902e2d440d7808c8037006400288b510c602ec45388b3000622bc3bf802d00460ba400d402d915e012401888a9115e016400c8005116a1dfc453884710c602ec4598003011e006c175880d005a29f202cc0190ce2228a024c8a90032001445a88af0efe229c4238863116609dc13c825f04c200a4363803900ca316c5678649009217ec45140499152065460081588053006400288b5115e1dfc45388470c46218c05d88b3000606f4148886f0052229400d83b9142a16fc226880d132609d453e8a5f11460c7406082028063001445a8019114e211c0328039159e19243bf86c710c6188c403894d0bed005645a85150d9a2032002c0051166097460888ae800b00144538473115d0016454813b1166099c13280050126006445780bb114e000c07980490826034c01884bd0e2207c416b8015060e1d243eb82288093001400188a9027622cc07981b7042a18b415d804904c622bc02b82b90126016400c80bb11461d8c05580950126228c454813b00b209642ba80a6812b2254169861b127e0b7c45980030c5a0aec0db80f3042a08b40f58575087e0894167823d05a1017e3e58446800b22bc4598005115209746084005916600140de8002800b00144538473115d001645388af012604ec13188b304ba03cc00182a711b2017c58680591822038c0b580cd024a025400280de819b22cc12e88af01e6006400182a711b2098c04980b5114e04ec02f805904ce0994311816b01a2006442e8869016a1d7c311810b0666033435586490d2a0da435488eb055a1d2c25e845d1182104c20240d1812a06545a684bd14c6034451a40e3916609741318019016a1d7c31188a70efa117453180d50359037e487871081ab1d7c00c8623021603341b48b5281a322cc00c80d10aa20dec0b24095803219c4451405f80b200642e385b3106a05f44518199016a0cec1f48af300be0e143444093916602ec001830f012a024c38840d38b8e16cc41a40bb915e1ccc453404592860112046cb5904220232048c2ff115a1d4c1ba88490b66006400180bb0ef219dc1b54055950a2d4402a408d8116023410f40559872287c1ec804b975a21d403e83610372024464989a68093012402a804b136205cc24b40a18142197204cc0990cb901b64bf82050e2e01b2004c761001103461db83690d92172a066c0df0d22048c0a940b991461db426a40b58ebe03b2058c85f185e03042e140ab9146103c1e940199162006412e88b2814f06642ee817a80db308c5a84053986a01b2003c533073a2f6c003401380e2014a006c00d002502861e88145038102663b385a108bd02466608b6a811b32fc0e4408b997e2daa044cbdb0d7d021e66381a480fb331c0e5407b920e0802036c6f9040101ae483884a80c301f42cf405b884e22c202cc3b702050146435805080af0ad4214404f82f2228a00bc011002d013602d8056802b0054030402b873e09f200cc8a7115e1ccc00188b1003200ac45981bd045a23a40f481ed008e11cc457404791660a9c07780e0805722d44a8802a8033228c01588b5116616cc28688b1000622bc0de801913ee11ca00cc8b30752000c2ee85b7104e123c00c88a4806722d436587870c1d00b6455808f02ea042420f402b915e000c45888ab052211cc453402981260d42011c8b50a0a31c200fc8b510ce1414015401b8d9e1b1c1ff4019854e0382002c08b0a95000e45980190c46001400180b90146201c22b8164803322cc002825d11610016001801f114e0bfc45a85b3000a04f4457844b108e011a001c8a700061ccc45740039166229c03580230aa62f940028059006604ec5a38bd1145e0f4458283e50ae6210403d801f03d6006433888a305fe229c2d9813d009a22bc64984bd005a18fc31e81d113de315c66382e30eb20da400d811d064602340278ab90006308c1c180290bf213640ed879b019900b6453801f0032008c01981eb000a016445784bd028219c445188070b6604f402783f906de0bec0e988cb075a0b8c00088d3023603bc01684dd067a270c319406b88e622ba027c25d0065013600282cb0067007c00c88a705fe035c457402d8046006431188a7003e16cc002813d09ae255c1ca875f089e309c268401b914e007c2d98650803322c4459825d114e006439988ae803300644538473115d006600f8023116a254462b8cc7194e154c5f288a7000a04f45e88a2f115e0d544ac8b1d009a2b2c0e087a3050a20e4420804f1572026400c804d159628bc0e0804f15720264011855317ca2f4445a801f114e22bc1aa87a3050a20e4420802d0c862c7464982ff12a2315c66388b3194e22c402c8005027a05c40b7801d012e0384582806b0fea0a6c1528b0f18462c9405585f9165a1e6c01981a3047e006c0b18bb9067229141fd8889010d00ce45a8023003e229c1aa8b1d12a2315c51788a31486281c050801a80332d1c1228b55148a2cb40198907164a01145ec80290dfe0062027c8b5003e229c17f8005027a22bc423804f020a2222026c02d0c8622d4011801f114e22bc1aa8b1d19260bfc4a88c57198e22cc65388b100b2) (ReplayFast.packedGroup 6 0xb4c131834a809b01a4452809d00de0074459804d115a2b02026c8a9115e01340e782c11146018c585404d914a113423f85b1090601341a784bd03d6201c0428ac313b618fc3b788b900b20f241144069813a229400e88b300d2071c03b8025115901de042823105321b0c5fa406980de229423a801d013a0b2428688fb069e0a041568077069e229423a823103d602043218a9b00d102060f58475010a2b0c4ed863f0ede01a203bc8ad10921ad41b6892b0dc2201c31186870dea0ccc26b406f803a22cc12e88b0803b027400e806f116a021417282eb115d01be4588081003a22bc45a806f0d6a027417a88b3038e0ad413188b5109203cc59788af0c1a23dc35a860f0a1a322c2ce858900ee256c5444081813a22942d888b500de22bc2268a97009a2b5a037c8b3003a071c45883cb013a22d42868085115a01dc03780f30b0e2f7c20681df01b101de45988b50a1a161c1f1406f914a11fc45a88b3010a0b940e382b50796143445185dd119e2f7c20681090ede2cbc45782631126126c4238c750c1e167443f887909ca13844d784f30b5e0dfc0d584f9037d019e11d88ad0c1a212446f826906da029a00ec8af003a22b445a86b505e9007604e88a91166007433888a300ce22ba034c62310c6201c300851f09d1019e45a8a0f01ae023c16a8067009900761188be5013a22d4286801f15961e8c58e88a9116602144588ca700de154c04f88a515720614148801d17a202a403181a30dba2c1444580e1054a0a6c4578c9312b201a445a808500c6061436e888b0a1a161c0c28abf0102057a034ca450ece2ffc1428943107221040348951116901a662b896f157e0c4c0af86cf02c600ec06c81f9146201a40568077005a02945dc85b3060e2e7c17c8a5506ce1ca2054c8af1162027c45288a31166027400e876d0bba0cec200838500de22d44ac80a90c8602c402e87288163228c3b685dd067610041c288b512b2232436c844f09321a3419486fd0e060af2054c8a3116600743b685dd067610041c288b512b21b6405480e10fea02c445a850d0b0d02c600680b102a20e42058c0b100ba0ab416a8a9481630b4c24c8609014f19040a489ee813f01bc45a809d115222cc04280a7039a073c4ce809f030a0074404817f0502228c0cc833b0eda100436c8385115e22243f98c750646056a04fc09d013d029e04e88b5116201bc45488b301c202141dc8231115e279404f8185022e00740528951157e029c05689e102bd029e45184170241027e45785b1013d01be118809d115222cc0428109020e05bc20e8a9b00de02744a888b480df288c047888b133601bc29b409f85ba229204ec8a9116602140f18473115d025616c88b4812725fc05f806c811f041c08480851446018c445401b915e211c459808503c6229431485c704c6047c00d8603159d00b659689ad005902363b1833b100e188c5a9869a805b30d4504806d00a600b203bc27f13da060c034403993f600e202cc04d007d013e60888a880930c840ad4043916622a4137804300ee0df449d4043830a03cc3968181028d00fe5318367045100f61848157160a250a01cc97f005b2a1440b808c803f007c4568043116a1ad400f82f5115d00861078a3e803f22cc0808043116a009c0428887115e211c00f88a9154e18a42e382630036229200fc8b3003e071c01381cd039e036c0168643008622d40428101110e228c4338038803f22bc00f8085008625bc0f7808e803f00b445188b30202010c45a8027010a221c0108aa7026a22a445781990d8e1d8c4338389003e1cfc27b4021808622d4013808511660404443805911620adc01688a3114a00fc0de83cd04c62cbc457825f0ada31d404a8847089a00844598101008622d41318027010a221c457884710ce1192010c8a90c52300c2e38837007a217c4c18a6f004212fc058403f808622d44578847004e02144598101110e1b1c5b188a5115e1fcc2268043116a211c013808511660404443872f0e760124397873f008622d4363802d1146219c23c803e809322a431485c70a86217c13189c5009100fe31f88a5115e113402188b5108e009c04288b30202221c01688a310ce0e2404981990ab2013c01f4093914a02140808887095e171c2a1898710be012200fc8b50d8e007a02cc02d114622cc0808043116a009c0498059010a23840eb88870272222c4b78abf144607bc3b782d510c616ec1c28463101a211c45740958e6e1cec4484059812601644574093805a2efc451408f84c6008a032c55318462e6c0994059808622d442386c7116600c459c85a2806300c445a4049914a1fcc25c8321136500e645483ed06761794263845501b900c64238064804722d4433802280532cb404f89ad0aa600a2016c8b30202009c45e818508e622ba00dc8af089a17143f983210965005622b87cb09be11ea002c01500320014453801b01e222ba00dc0151166006c05d83e311cd005605d801b1152005400c88a7000a22d445788b307c6283c3bf884710c6316c00188b3036e023c121809d02ea0424208402980a600b200ac8a7000a006445a8863115e1dfc4238015005200e40328511045100a605d800311461db400c8623114e001445a8863115e1dfc4598807067600a406588c5129a00c4024889d01e6042408388a5083e16fc1d6877b1905))) (q (ReplayFast.packedGroup 6 0x22ba00ac0051155001e2d98019000e006c24687490029006e00c89350b661d241958014800f001c131802d00322b64403894c800f098c00c82d30c3600b400184bd0b66001c00e874900e619e432d866f094e119c1c9834905aa19ec0f8822d040e06a40194015863e119c0104007809a228c457800711460eac00c8039000600b43b1887b11021774228825915b222cc15381b7113a166c2c6826301920a5c1de846b00ae2bcc31082d3006212d42ff885d0eca20a43d386fb0092272a003c0070eaa010a003c005005a22bc56c805b0072228c1d58003005a245400c88af12ca142c611803d000e12f42ee8259110221ec56c8031002a21743cf803f0565005600c88a3177e0b0c1d5876310f622042ee845104b20b4c018816b10ba00fc58b85ff0f4a07ac3b44007800a00e400189150032228c5038a43145e2b2c05080151572018444188af097a0eac3b1887b1102177422882590b660e840e083d1168e2dd44b285a716aa057458e850b016600f43d3800708960b4c12b808c800f281c5178039000600b448a8acb014201845aa801919261b5456c8ca503ce1ea4426852d0a4e2c145998b5b186a0ce420a89cb061a13b43ff8089000e25345dd805316a2024c3fd801a809b00144554049851618ea021c01903fa008201fc8a30bba00641f8833513960a34218403d914625942858019115e07f444f4015800600e448a80191146005423f85dd09220cec2184015901e228c1d580190ec621ec44088af0bba114412c800508fe006425e89650a162d4c00c8423113e0e4c3d482d30a4e005201cc473115d00ce0f581b48063230c00c402d805a0014455402d803222d44318003116606dc286802d115e00c41758847006607bc366822d043623a40b9846b114500b645a850d003222b41fa878f0121007e00f88a30ce209744584029816e1fcc024401f803e22bc12e8c10804722ac2868767148a19d4144401f915222bc399800900f207cc133852a801322cc00588ab115e009c00488ab114617741e1863f0e9a0e1412e88b1100e0084311848d17f900264578733001622ac03c851d0c7e1d7c00f848d091600b40048a3705fa188c01184b50946170401c887b08d222bc01f8029046900e645580230012298c31f85db0e8e19ac334866708d222bc01f802912d900b612e88b0803f14743af863f00f2002c455801f016a0bf44038623004622bc25e803f12e2115c0b2401f803e002c45588b1100216cc07c4029912a11ea011c3c9115e008625e8228803f22bc399851d001622ac2e685df0042201c51b84c10c7e1d7c31185c10d3e1a8445782630d6e17bc00f402184ba22c200dc399187221c4125801a803f0a844e0401d84ce22ca004c8810011006e5ac8087011606441b040138ede1d7c119400b803a008423088b310d6002c2b1801301e6248c27f87af00a2228c13688b512d1004e0058021003a229402f88ae8017002c45a801d1166097460888ae8017004c00d801d11660214005826305ca22bc0118ad904da013a00dc013114a22cc042800b05ca007401081c7115e1dfc011838d158222b2009c8a30052007400f802100262efc2f288b3010a002c172850510d6118445788470efe28b432b802305a60cbc016801f003a00845df85e5095611fc50b8481003500b64528aa70592166c26d882880530074042800b05ca22bc13185f500450086458800b003a0214457864d116a098c28282e510ce31c2005c0291146008400588b3009a25a445a826d008500a600e80210ac6002c459804d01e6007c04d80290af1008600e88af00423042014c13d0b1e2ec2010c8b30042097445a4021803a002c4328505009a22bc131880708c222cc0798085030a060431189c10ce21f24451855f05fa0ccc14983950c860082005c8b1116609740054021915e008404280290439002e00e800b116a0d54457400b9162002c12e88b2805322bc456804d052222cc07980e10d6a1fd40334021809a0a44456860d0c7e1b6c3a18373089e0f84341400b91660214026872d027a078c00e80f3030a06040bb804d11620a4445980850e5a04f40f1801f003a22d443383f3186a00b455c8b1b1692329c38d8acb115e324c5828357019e2d5400588b5108e0074433826308c9002e62b800b1846098c143400b97a22f9459685531692002c2b988410f3601ec01c89a5007a2bec4d680290042015201cc7fb007100b64598085009a1cb409e801d005a22b4131828680b326b402a402d916a22cc042804d136a22c40798185003a08c4473802d0c8618fc10e80e1015e045c05288af060e2da44a3402d803e0214459801d009a0614458829103c61cb409e88b50462219c1f980f3030205dc2a98be516922f44565871b1636002c2b98841194e22bc64987f300b21d7c3b68a2b18ae291436787670132008c58280cf12862d5457d8435005901562a98bc70f3625fc02a4059889e2f242e089250c2e093c24c89af06420f7c1a9404d88e622ba00ec8b300b222a404e801d00de013407981c7042a22bc39981c70276061404280f302fe065c0c781eb17ea276c507823d012a0b4202cc06f11660074454804d04da19c4451404d80de229402688ad15810136459804d038e007c04e88a508fe01bc00e808504620a645fa88af114612f422685dd09560f0c1a787f300b2) (q (ReplayFast.packedGroup 6 0x22ac4578007002200240168015046222cc0e38007043a2294006800107960aac0ef8026801322c401788a6800f005401688b3038e00041188b370016098c46e83cb115622bc4588035000e00ac4038b8100110016131800b115622bc00788a68003002c131801d114e005401688b1116607a41108001038e22ac01085dd115e12f409780250032005c23b876f005e00c4002801e804b22ac00788ae803f00cc3ae400f801e006c012401d84be22ca005c00b114d001e00388a6800b00d41bf80050eba007c00e403388a20aba010c0151146090c03c88af1166071c453802d0065004600a80110a0d00160028021116900d600284368067001402e4031800a035a017c00505d500ae0028050804b00142044023800a013200fc0050091007600280328037001401f4019800a00ea00bc0050071004e0028024802300144b388b4801f286c002c8b3000a22bc39988a68013201c451876d0bba0cec188812f078202e2002c005001e0024453400f83d6001400788a700062fd403f87108007007c00188ad14fe22bc17a80039166000c016823118ae002c455801f1436010c5a38553000e2b2c17f8041115e004400b80d700a2016c0118059194e2c743d18285114629145aa8079068a30d400c80c7018a185c34e87fb005e170461180550026007400d8ab917fe011200cc01f115e014400588ab05fe005c00588ab0b66286c015803f00160064455402b85a600f41b782ad05f222d200cc04f0a7a0ab200bc00715962694457800b115600a455c830902ae1a8c18f8333016e028c008801f008200ec01c82ff005a315c50d8043168e000c06b805100b601644aa89571602329c14285a7148a0ae45aa8bff186a244c00b803700560f7c00c402b8aa600dc00d8753184500661a080e8802f22cc0de80170031004600f88af007e001c00588ab05fe22cc001802d0462315c50d8043168e154c5658be50c8618f4006805700f2074461a805d03d2035c02d802300b208fc12380ef1162329c4548b1d0f460a1452280e1008e2d5401582a505362f440b18c93165a014c40b804b1166010c321802d00060034118805703a207a4077800b1156007c457800705fe035c45880e11926315c2a98c351596016c3d18b470c7a008c1428b5500562f940238bd1165a014c40b807900ba08fc12382a511520a6c0b18a1b00b2291458e8ca7006a00440148ab917fe0184622820d03f622fc0c680308097288c17089ef160a14f4082803d12862ae457d8bff135a28240368a850096019438b8061005d00464a488710022022c5ac8a8500be26b457d8b05128501860058b47000e2b2c00f88ab115e000c016805700b61e8c31e8023050a2d541a280430c86003411881d103d20bfc06b88b1008e22cc07780e1194e30d462b8553134a0c7c489801b0a1e308a02bc63d001622ac00f8a1b00b2228a020c00b003e22ac17f8a1b00ae0ebc02088ae80bf2824036405380d601ec38b81ba808b2c14022404388e622ba01ec043075e00f445a402980e200a2011c00b000e008a00fc8b3003e000a008c01100a601f2018c0750061017604b88b480b70d5445a402f805e22d202cc00b048a22d2013c1cf004d015e0058b02802300441b040558ede1cd410e400b8016000a008c1b900220642011c0231169014e008808680a3256445a404f80ba22d2026c6b51169012623788b480871b3445a403f908e22d201dc879116900e643f88b4804b253c45a40138eda1c9c00940119166004401280048043228c2ee886306fe13e4237875d053d00460088007114d0046002803b115a07ac11888af004222ac01f81c70a3a088c008876f007100fe002801f114d004601088ab15b222c445782c91146177445888070efe218c5c080b8801f003c00881cf017900ee01d88a6807b148c1b2403b8012000a01cc8a3067625641e040338a9e22d2018c0f7007631fc06c402d802a00b445a88a70016215a016c0150012229a013c0f701060362010c0150016229a00ec0c5018e190c0de858a800f001c001401b97ca2f444208058803300340e140158006229a003c00b004e22aa002c8a70007000c00288aa800700640038003046e22ba001c003115a006c45740038032001c4568015000608b445981bd11d207bc17588ae8037000c4598007116a228c1fd80190a1a005417586cf0d960ffc0b9846a800f001c39988ae800f001c00c80031166005433986711145005600a83b7000a22aa00ac01b000a005200dc8b5000a215a00ac8af000e005445585b30032201c25e80d5016a298c4598623003a0d9c285801b02c9007600388ab003202d4010401b896a130407c4015800e28dc00c4007800e00144554007915e1ccc459802d002a001c00181b712fa28443398aa311460fdc44e847f114a0a9c0ee8296802b22bc3998015000a22bc00c848d076e001c2f48b90802b001400383b7005a0fdc4518003116600741328032800f001c00288aa800f22bc003802d002a1ccc459800312fa19cc551876f0155005600389350b660dbc00c872f0e6a1ce41f781d5034e11b2003c8af0e6622bc01c8003005a22cc0038aa3054e06dc00a889d03ba0a5a00ac02d0072001c00188b3061e15d44558019122a12f433983ad11462b644b2850b00b6006445185dd04b20b4c30d880713de2ff2003c015000e) (ReplayFast.packedGroup 1 0x8a70006000445388ad115e008c17a4001801622ac00080050026098c45788a7003616c422680290fe612ca000c0050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000080a000000080002000000004000018084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000080a000000080002000000004000018084000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000080a000000080002000000004000018084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 99, 100, 122, 157, 175, 205, 207, 215, 234] 0x4000080a000000080002000000004000018084000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
