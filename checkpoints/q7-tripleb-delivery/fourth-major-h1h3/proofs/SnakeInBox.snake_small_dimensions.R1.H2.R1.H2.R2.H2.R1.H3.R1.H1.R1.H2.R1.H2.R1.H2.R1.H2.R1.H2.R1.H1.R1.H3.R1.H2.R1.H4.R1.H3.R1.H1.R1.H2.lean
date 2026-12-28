import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1822c457891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x124898)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122894)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722644b889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x121812)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1622bc568a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123896)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x11718d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe05b924c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xca58d240)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c457831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1181dd)) (.fork (leaf 0x16a2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c336)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f45682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc357f23c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c678cb)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xce595242)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7506a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbf57723a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102169) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10415f) (leaf 0xb6565234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x18624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd5da4246)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc6d8623e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e27c4888f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12781e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x420740c815)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x120890)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c428831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb956b236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd85a9248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2544681d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2944682d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1422644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12689c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcd593242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x72064)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126645274))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc56891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f88e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da394568a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe0dba24c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107145) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12581a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da39452865)) (.fork (leaf 0x1b22844c889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625449883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xcf597242)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x107147) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13225c4a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x107151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10f1ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1d22a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6785f)) (.fork (leaf 0x10e195) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0x108175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee39c5b8a7)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec578ab)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a625c49883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11e80c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2744888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x121892)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234467891)) (.fork (leaf 0xf61dc39833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6a054)) (.fork (leaf 0x1762bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142854))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11f80e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x146685286))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba354668c5)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd259d338)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2b44682d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1da39462865)) (.fork (leaf 0x1722844c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744680d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x145683286))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12e25449883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xced96242)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x101147) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbfd782ee)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x107169) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b635c69853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12789e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346584d)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc48831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd8daa248)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1141dd)) (.fork (leaf 0x13a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b45282d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba36c668cb)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcdd94242)) (leaf 0x2023045f8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x73066)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11d88a)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10416f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba372)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234467891)) (.fork (leaf 0xf61d439833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5b036)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11a804)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x123816)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc4581300)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11318d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xdfdb836e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1be36c6b8d3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3986b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b44682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x111195) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc54831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124818)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea35469855)) (.fork (leaf 0x10c175) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34fa20cc41918b9146620c8c5a8a2f106462c45158832315a289c41918a910de21b8c4e8a2310dc626450f886e312a286c4371891142e21b8c46887f10fc6184509887e30ba283c43f185913b621f8c2a89a710fc61444d180163082267c48b179113362458bc68997122c5e244c989162f0a263c441174d11262248b96898b11245ca445388a62e2224ac453170d10f65bc8495087a2daa261c49516cd13065228558897f290429d44bd948213b212cca4304b1095e5218256825728fc0954127947e049a040ca3f0101091e12387c314a912ee47f8b19120512e613983fa896f24bc47e44b58c4a1ab2259c6b10c2a19d2258c5ef0be2299a256c3a10a5a21cc29244ab81c62922253cd3b000234f2252cc330c3a30d2251c07900e9124e33b867510460a3c2748045148d060e0c18676805f0a44017829888af19d45698672888b2e7c5d084438a6e293221fcc25079e309a21bcc43188a05163188633149e051452b442f98662a6c61a441998a20f8c62944138b0a294206bcc11181e2f8c54a8be481a72fe40698bfa8017002c6058bf917f6063c00584590916302c06b8bb917922f6c005848b0882302c06b8c0d17e22fcc5f18be517ae2f1c2518bb6831f2f345498bce81af2fec5fc8baf151a2ec2005c4a501ae122c5e58459177a115c5d68449173a063c20c842f086e10fc209800b1dde3bb4596400b80162cea209c413169110fe2218b52886f10fc5b0442f886e2dc220cc4191701063e2228b8e81af122c22c84410892114c5ef8be1179a2f3c5e48bb917762ebc5d88ba9172e2e2406b843d085e2da45b58b6516b2063c5ab40d796f22dcc5ba80d709251296245845908822fd45fb8be317ca125c5ed8bc91776128e5d38b9f15122e8224bcbe517c62f345488bce892b12545aa839116ad12562178b588927170c524448b977e0f745e044598882115c5d5444188b2122c220843d085e2dec5be8b7516d22dac5b28b59031a2d5a245c453171511662248b9888af115c22984451719115e2248b9a88a72e0c0018b8488932e441d08b92888b10642208b7e883310dc20c8b6e886f10fc21b8b5e887f110c21f8b508887110c2228eed1dd62caa222c00b1671110e2098b468883106421e8b6c883310dc20c8b5c886f10fc21b8b4e887f10fc2208eeb1dd22ca2220c00b166d10fe2098b44887b10642178b5a883310dc20c8b4c886f10dc21e8ee91dce2c9a21ec00b166910de2098b42885f10645a5842f086e3b947718b22886f002c598442f88262cfa20cc419085e3b9c7728b24885f002c59944199682104e5218b3c801728fc597400980122b4400543ed80122b3c00543eb80122b3400543e780122b2c00543e580122b04005400780122ab40054005800a29dc00343e3800a29d400343dd800a29cc0034003800a29c40034001800229bc00143cf800229b400143a1800229ac0014391800229a4001437f948a29045314371948628fc530436f9482291452f4345947e290c52e43439472002a1a0ca2700150ce64fe800a866b27dc005432393ea002a18ac9f300150c3e4a3800a85bb251400542db9286002a165c94100150b263f8800685771fbc00342b58fda001a157c7eb000d0ab63f48006853b1f9c00342858fca001a141c7e3000d0a063f0800684ff1f7c003426f8f56000a136c7a9000509ae3d0800284d31e7400542678f36002a132c7990015098e321800684c31904003424d8c7e001a125c63d000d092631d8006846718e4003422f8c6e001a116c635000d08ae3038002845315bc00342278ada001a112c56b000d088e2b3800684431594003421d8ac6001a10dc561000d08662af8006842b157400342058a46000a0efc5210005075e28f800283a3147400141cb8a36000a0e4c519000d070e28b80068383145400341b18a26001a0d6c511000d069e2878006834b143400341a38a12001a0cfc507000d065e2698002832b13440014191899a000a0c7c4cb0005063626480028317001c26380048313001c2628004830f001c261800482ff001c260800482c3001c25f800482b3001c25e800482ab000c25d800082a7000c25c800082a3000c25a8000829f000c2598000829b000c2588000829712b40044149894a00220a3c497001104a62498008824b110c00441178882002208ac43f0011044e1a1800882230d04004410f84de0012086c26d0009042e1358004821309a400240dd84ce001206dc26500090366131800481a308bc00040cf845a000205fc22b000102ee11480008173089c00040b7844a0002057c223000102b6110800081430554002409f82a6001204ec1510009026e0a780048133053400240978296001204ac1470009024e08880008123043c0004089821a0002042c0a1000901ce04f800480e30274002406f81360012036c097000901ae04a800480d3024c002406781220012032c07300010186038800080bf01b4000405d80ce000202dc0650001015e03080048063017c002402f80ba0012016c05b000900ae0188000805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16bc52d45398a6a14e4268ca47019629ec06344cd94aa090c2388384898f10b40ad83fc892f1e34528448b8aa6174222cc62f0d49110618d88d114a510fe52a835108060e121d6c3ad14ad10de1c884d4885f293437e8af70df1106652b83b10756036c3ee8258859b184c37a40d390e621c41b740cd9b560b346d640ab92022c7447e400b885e28e420c84370892310421f84cd098e002c2208459091630846078c23179a125c0668bcf179a30446078b9f174202ac2cc8a46819b2e9c5dd80d3179e2f346088c0f175e2ec406685bd1491034e5e48bb7178e2f745f880d3180d131e2638bd709a2035c5f644cd89a2035c2668bf11812002c6114a398c9e31aa217cc7f18fa28e4636842e9473112461e85110a3214263278c688893142451c84cb181211242668bf29473307c2658c0317f22fec60e8c11152e303a265c44917de2fb424b8453887a2f4a224c43d098e2f6221ec4cb147228f42248453146a10f251ec445174928e64fc8bb4946b2dcc2828b74946734b40038d2e944f359c0028d68943b35d44018d76926b389c49a8e249437286c52a8e8713b23a2250dce87080e3a22239ca5b1d6211cc7574a119da20fb476944cf9db2002476d44cd898e2f7426789f908b22ee2263c4cd142211142634a1193f22eda222cb9f149a2e84222861f148d193e62f8a510c9e31824ffcd590fba356a0f1c1e3149d27f630d86f493f7293c31787830e3927e65d7808f176127de6078c110bfe17e41bf49f59b4a36e46dd8dab1b5a367c55e8d9693e7136c2d849dd86fe276e1ee83709397138433b49b78c4a1aaa4d0ca55050a09fc4b8485390a6299a4b9c831107613e44a3837f1096299a4a3c849128d258e37d8a4c928f213c1bf494594aa0aec14e89748ae715cc26d84d48e270514047871303c50f0e73583c31cd9250e35488f903920dfa4a0ca5512ee2c344bc49399492087411385d2925b23dc39b8642912f225c52946f38de6293247cc6a5045a1aa247bc73b0e7e16fa47ac2d9059e0dc2474c04105b20a4a472cce519ce1d0c52641ed83da293a25cca59084612e2239c473115e2952231c46314b522d6524858f11671e242e848b18c9e2942457ca11149922b652485d510fa22ae2f0837e91530a640178a55071a0e14086809d06e1036606c8370881310042048a64914f1f6c46248a594b210340ae83f28b6f16dc52348a18282078a44cca55080a0d4c1c2488f87720eec1b8486386d60da41a2485d90ba218c1bf487f94a62274586889e90fb29242ea82190ba1219e29b829290cb2264529486192e6295231dc8c50c7622ea42fc76b1499216e2fd85fd14cd21664d789ab135226b41bf85f5105b17dc533482b9cd626c4736482991ca23a41bf4825920a2bc448346c18d82299a203c40714b1201e091863c8fe329641fc8abb07e51fbe52a83bb02460e2a3f6cce503fe339a3f5cdd3110a3752399c7330ee6294224fc49f14a2160c3b986470f1a1d723f4c7fb06dd1f9e3b9875a8fcb238446d837e8fc7326465747e1918a2b9445f40e781ce29223efca510c8e1d8a3e1ca5906ba108c3d147bb9142294a0e8c54f03a217ba3d9c7db13d218d2396c34b0e591eae52c835d084a1e8a3d4c8c515ce230a308c6110c151e9e52c83f115860fd23d2c8d914cd1e8e1f88a588f433a6c1f38e9c8c77087431d479d86a2119a3cdc7f712091e667358e6d137a26fc1bf40e994920844074479781d229223c9c9330bdd15561a58a5481c7292454580e2811f023c2aa8a488ef7373c6f147719c620f9471947319d761cc23a6cabf08c91c7e38f8a4e8e970d4422f425d88720972399c49f14a215d432385568d1f1a3c76247318d1e3b0a397c9ab1352299a396c47108cd1bbe4d08a568daf175c56c85d88da71c9438f46d18c2e0dfa366c6db0c1519f650f867c8d9719c4364c6b30d6e299a362ce6b077a39b2361c83b15ba20e2357c8dd14cd1a3e75f83eb1d8119ee33d8a488cfb18bc38a467b8ba22ba42e946698afa16c2333c92f11851966112824906fd190e420884314cd19063378aff0cd918fe3ea88308c7b0e24559838a8c770b241bf463999ca07d46734637828610940d4463590662c544184633948e1dcc31945718ae2294a2abc7890eb912661f58498811f023c2ab8a4e88c3118452d4633948e246c2c185b084eb09d413883448c630dfc2df87cf1071187e03f853914a5183652a8385071a02741dc83708ad709e42b5460989ca1ad433b460782860eaa302ca4f026e07b2300c6cb0da215ba2f8c62b0d4917be4618b13118117260e78a4e8b8b1cd42df45c3906a2c4441c45bf908a20fc1bf45b58b6a291a2dcc35d0b5f122422e45ab925624c453345a7891a288c52745a1945a16122b7c8cb0add1616489890b14cd15e652b8a150fa626dc4ce45718ab222742b7c8cf06fd15b62dc8a468ad709dc1a2407b80f61bd22b4ca4f0912159e04681e28abf1abc57d86a886db0d7452b835106da2954507855e8acb293c52d845d00be078a2b1c0eb01da0dc22b0ca1308c9157e3df89ad12e91576435886d06dd15665298899055a227223ac4750de9150e523832700fe030a2a0c2e105be0d1225bc869096d14ee43489028a6f0af416183708a473b8477844a7894e351a290c4a71a89147e2538d428a3b129c6a0451b894e)) (q (ReplayFast.packedGroup 6 0x31da0c7cacd0a121464288818f089230fa566c4c318f52b2e2618c78899f3b2c267468f9d7a1a3a239cead08e52b06755847294f73aa453d4abb9d4e29ea3d0ce850f412ace74187a0913b3a0444e49359cfe2272290ce7d0a41147e711851e8a3b388428e47719c3e1dc449a8e2a8ee31dc471b4a859b8a29a66d78a459b32289e4ff8d848a2b355c28a450f9aaa143a286cd530a1928766a784ec93ff146c50e8a271a9a27fc6ae4a27944e35aa50eca1d1af1129e68e84a689d3346c27444c99a321322519cd150989146e51a851b1466344c5348d22946728cc6984a3599fa286e6748a1199a627e665e89cb995a26de64b864f9906144e2698c708a17305424a44d392e6193c289850b186e304c269464f8c9e318a4b9cbfd129f2f445f3444596ca1112291cb630889133e29184cf14223b5a267c4cf1dbd148e291894f14223b524a7c4cf1db91e863d08e9914363a3a3d0c7a11d45227644e8e9714363a3244ec7a11d4114862908e9514363a2a290c7a11d3d147e28f89351c5d147e3b88e3a8a3b147449a8e2c8a3b1dc471c45178a2e24d471445178ee238d228ac5150a2e27fc6b24517944e35ca28aca1d1b01143e287851513fe358a28aca271ae1143e50e8d7e8a1b143428789ff1ac1143e5138d6e8a1b28746be44ed89da14344ff8d5e8a1b289c6b644ed943a35ea253c4a709da29a469544ed946634e2274c52109d229a469444e9946634da264c51f099229a469344c9946634d2262c51d098a29a469244c5946634ca261c4c30a2e063c61d850e8987193c6334495892a145428684ed187112563278c64888b13244fc8445098a12542618a3486c713a40228a4686af0d8c52b8357129e2952429ce91084e3a4a118ce1b1c3208c470c83291c3508c648b8a5281b31c8c39387290e4a25cc3e8837f09f220d44a38852818b000414c802f01b208c2061ca4700860314061828f150a23d2360c8cd11921b042b7448d891212344538a5682330f3c0b1813d02311eb600087ff0fae1eb2197c32714a60cbc434889c90b71ac44db485994a21e24522434f879e0d3c08f8118900f1ad44e540758742029404680748f3b296c238879c8ae70e442b94611879e184237eca550776201a37dc9a91356216c42c45c9800208e41a6823088bb296c5108a1f0b9211722dcc5b914b50fc61f88a58895b164c36e84ac8b67291c2d98ae10ad9039e52686fd15c61bea071c0e301cd18f631e8a5481470f74051446588ca296a556c45d14b5119e2338a5a87570eac52b471d8e3a293a38cc719149d1be637c8a4c8def1bdc5264a298dfa293238dc71b149d1c5e38b8a4e8f3f001c3cf43098612294a500c0010f5926961f38a0092eb25d452a499d933a295a4d1c9a514ad267e4cf8a5687d70fac51447f3800a1fca4cdc99b14ad12a64d18a5687db0fb425440c7818e291a2d8c5b1148d2a6e2d98a468ebf1d7c528475b8eb6294244fc89f14a5226e44d8a528983023c2604a97800208c253ec89d14a525261f28948870b0e1452a4a77879e0462183c30714a50c2e1858a52861b0c3452943118622294a1a3c3e5068d19161f1864494770e8403a40c18182291a065c0cb148d28de0618a4692f7031452340c98192291a4bcc39100650e361c68a5487070e0c52a4389871229521c3c38714a90e2e1c58a5487670ecc52b43b18762295a1d7c3af14ad111e1f3844680c7000c03143f987f229621f9c3f314b10fde1fb8a5887eb0fd452c460b879e182a0f3c1e7149d07a60f48a4e83cb0794527421f800e087a0f5c1eb149d0fee1fd8a5892ef25dc52a497192f229523b1c97b14a91d861f68a368013002451d475d8ec229423acc6f51499176e4b88a5481c3038452440df81be292222fc45f14b5175e2eb8a488a4b0e8429245d98bb629222e8c5d1149117562ec8a488ba7174c52445078ec62942265c5d5149112be3ae8a5088a71d6452843c5801212ba1dfc3bf078a29920c7c507031e306460d8c11181e035c265818f1832035c6078c111836179c5fd8bff17d2114c5e68413179d132e52380f314922fe45ff8be908a62f342c88bce831f29dc2658bfb17f2063c2658bf9153629dc54b845317d62f4426489f9088a131424a8a3509862d8c53e8b649537132c5fc8a77148e2f945f48a9708a5063e5f18be9031e114a54bcbcd01522f3a3f2cdf70fca37e254aca510eb62c0c3af4a93922a2a462c184ba951b09ec13e83449513291c3b685350b692a0647e8b17120527ae52c83f907ee28bc4f5463799261ae464a435586aa0d1202bc057005a18da072c0e5149113561c887f90a02135225ac6b10969239e2af88f90d6a0dfa471c8e311ce299a51aca3516ed132e2658c0288e711cc75a4a7b88e63aca53bc4cb180911162228ba293f327e45d94a759b560b146d64a7399ca1cac6734a719bee23446fc4a6f91fe09ac43240dd852203741494a6d8d8e071c1bf8a6b800a0dc2534cd21092e347a531ccf319ea33946738cd915563342530cdab108e36b238ac715149d297e52380c3151e030252ec917122209cc1484a4b8f121d62522c58f0eb1290e3b5875a93d7200c47e442793d6109c52b4a3f82860ec251ec29914f60a5251cc243061121ce52781eb03c60ec4035888e8f1b10941f8c3f915720fc22dec8cd1192299a2d7c86f0b33) (ReplayFast.packedGroup 6 0x2192570cae10f75012e01a804b12f1301e21283fc934f1f6c4d349d793ae300a602c9d50c361902601c40714a92eae11d892084931d6412486f8927329343bb8baa9243094c54b432986522484529403b807625e233dc32106e117ae52485530cf517a62f585e914cd085610a8938980310141f94835884e20d2163c2c706e12ffe358861509662b5c33b4bfd8d620dfa5e3c8bb178e231410e837e95e7399459a8bb90eeb39cc73a86c51cb63982110c2d9051d085611082150ba51c8e7308e6e8def11dc24c4495949a1dd439180e6887b293437b8af30df1035e21e80d709292fde6c58d9e8d9f324c3678c9497eb39ac4e48e6c8367324c0d98c948d831b044a48a66956b15bc3f085ef0fa615241bf43ad94ae0eb455a83b097e7393c7304bf199261b1c64a4bef9976330a5f6c21b06fd20a60768a48845337dc4148df8844708a41118a7c97d71c6c117871497d3095445d40a38116028a4acc9590eb12c3e41a8b0f106d2f9e3a08ce697c3324c35f8c9497bf295c72e86c5165e398c7398bb8876f00041a243b5876e0ed25eec8c5043a22ea5ebc72317ad2f6e2818a48927324e453e4bd98f8218644d785da8c4f293c3928626820f14b41b741019822303c080810706e1092e125896297af1ca45334bd59bde38025e9c07714752f467008e10979735241228d4a9793108c1fd425584aa2a5a5e3c7cf118a0ad441d4bc58b7e0dfc5e1c7cf10752f0633781ad0ce92efe7298bbd9cc639ca5ddc44106e12ee659b89350d1e2aec28487310a310ed61da8a64976f1c9c1bf4bb5998633625d9c35514b12ec630d85da975f140c3d94bad8a66228a5d5c6150eb12ea6393854b0e35136626c8436974f293c31187250e392e962ec8ae509952e8e27185e10b6d2e8652c84050fe1175e52485df0a92175a5cfca530f82283c4324b9d8a9e14925cdca47123e139c5ccca470a6a1ddc2d84b97885a1e8a509c37f05760a742ed4479942611e45294b958eb2088c4b14b9390aa21445334b5f94aa2d545af4b9194aa186c4ec89708a8f151c5274b8f8ed61f7a5c6c42707e90916123824514a52e2e487891d0e5d2e26213842d10612e1e039806f01911ee63dc87ac970b10340218290953b079c54e81e897070dbc5bc84368c4f189c38e4b818ed6191c3b24b7f884e0fd25bec7bf0bb52c062298b010ebd2dee26e843696f3194c328836e96ef19541f94b7582ba0d125b9ca470df62d5427085b296e32954533872f139a25da3e4c7b10f9228025b7c9e30d6e1aa25b6c7810f1e1cba5b5c87d0996070c5aa4943906220d4140894296d31934325836e96cf137c21b413f827e29da5b2c29315620a5a5b1c02f13b1184632586108da7293c31386d296c30dfc2df87d110752d7e52a876312e21ef430c837e897f25c4157886080ff294c03f84be96bb252c4a6836e96b7294c29986f9045229f25acc76b1162141a2a3c5470e4e2d5e38f8afd0e352a8e4a58aa296ab26b44d7837e8fcf22c43f3407f80fe110e2218a4696a7125c3af4aa38f6e1eb21aac3f315460fea1a9c35306a92d460358370969f08dc54b472d8e5a296a5a6caad1697073c5a4c1cd06892d1e01d88ae968b08ec54b4b4384720d1408f835b039a2d0609e8a76967f0d9c1b28344835706ac0d78370915f090c20a829088f322bc23c8a54967b293c09b81f903cd2cee01c816512f12ce62c38524959b245c1948a52950b245c4888915148e1034021829294db2944323876b0eb929a652886530b2a114a522c40314b20d2425c40cb948e032c543897a9487100c13983f6946b393472f45179c82387428b4a339bf6382a3d0c7a11bd928c66eb8dec944f375c6f44a259b62371a50ec4c51b35286e6c38d9a9423361c6d049ff946628724fccceb19fd27c66758d0493bb193c66a49cb997e33524dbccbf19b514fe29f8cae89a7134c645497398e6322a4a7c4d319091f1e6398c848f431e845428dd88f43146c5348dc88a3713b45228db289db13145138d9c898b1e8426284ed0a3635423d0c9ff1b1113163d084c5146a345a3d0c795143634023cac6cd142233b2366c64f13f2335a327c64f13963302327c53f136e32c229fc5130c9e326a289c4d30a26321a251c3a10026150425144d38a16134c63a427594a2059c5214033801e00341c8805504ea00ca19bc93d066d14f616c884d10ae0b3c4ee44f18d7e06fc53644ef8ca225341e7862b0c261b32250c79509e112464f884ee887327c43e3433f944a14fa10bca310a79082610b8208867b0cfc19e425f867e097a1edc43907b504be248812e87b312841ec412d894204b2041c4a1010510f621e8acc892b10f45ff849512e6305a285c43d0a16253c60044738f4211ca559cab308e52b063d08ac0966f2acc5604b359cd239e2599ce671cf12cc67348e76965f399c73b4b2d9c8e3962595ce471cad2ca670a851e964f37d47034b259be6381a591cdf51c092c5e6f98e04962b373c6f24b119ba2378a586cda71b792bfe6d48dbc95f336a46df4aeb8a2a364a253cd0b094d2ba668684a695c7338c67b4add99c633e2568ccb71995002e0058ca6959f002c6524acd97fe142a21ecacd087a2f52566cbd117d5133e76484ce8a333b1c26745119d923b32284cec71d99063e0c78c8e8987063c646400b831e002c64844498986))) (q (q (ReplayFast.packedGroup 6 0x354637186e106dd353e130837e987f37dc1908df881eb008400f8c11181e040407a8a470bce2922610ca551c92393c7328b35166e1a3c6108731157630fc49a4d4d90f624bc5404d4b895e2c243ad4bd19bde2f4428e4d498d8a1e6452b42d79b560b5c6d64abd96ba1ec450042d39b5a0b4c6d54a339b562af46d645179466145a6a3ca510c8e1e0c3ae4d4590f623f26a1ca59081a350a3f4c7fd0fd1350e32a83f6978724bc5e14d41945e294269fca49126e174269ec915121117e607985f9148d11e623c8a4c9a77295c1dd813b075915f62be852b0db234a2063c0c7148d2c1658286f29a73042c1b84d37949e333c5398d3599b233ba634ca4717ca31a2699c935177f31745df4d319ce624d2576c90715da23f2604cc0914a534be3f6863914c9028e2b180a29a5b0eac06d83b08d4f18944f486a716061aaa33ec67d149d34ae43b887906dd34a643c85510a49349e16f8d25846e09c44904d2380720a421dfc0ef01e20efc2b14a6399ea298c6678cd88daf1b5c5244d21846e0a6a68fc5010c93192468ec4db086d346e1e48a649a33192426a4d17922a23fa2b9c6490ae5155e2ab8a509a2b33946298ce6955f0a5455782929a27100c4334a39959a245451c8a529a1b029405383449a170ef41e98a5706e226f46564d05864a2992680cacd120533fe7008e731c22398c28e8cfd98ba394a4e8c76f13a21d821a3c331068d0c36557830c99f314c41bf4cf7885a290a676ca57084a0eaa675ca57084a0ec2674c3cb1362295a671c5950b260dba606cc0d0d852a3e06f8a8f01c1338604788ba827f058c09f4cb194a216546584121949a048466dc76b0eb1335e49788ba99ab1edc1b74cbd8ffe318a543ca5306222a1c18543e587ca299a658c151029a32f45284afb996229524cfca5713462bec4cf4cd3809e038a665c5370529187e3b685350b61110e30f8442998327240018370990b32145284cbf87ca299265ec76b16d21d6a658c97515ea1d8a433c27310cd32be0268370995b000c1bf4ca7845e1aaa652ca55048622a264bc7d9140120a649787b28b2f160c2cb8829192d2a2e52781eb1516079a64dc583123623fa64cc3271709325e523803f064e0322648c32718f5323e45883f6914f24bc4534c8d8c8e155a641cc8314a1322e3238674990f163c5244633948e139c3194c858f0629a2414c5830b1e20a45234c838f0629b263fc13502ba29da2c8c4ab00d2037a054c0a90b22292263ecd971b6a36dc5308d831435162615a837e838f16245ce41bf992632540df81c706e122ae2ef88aa98f7090c201829098f31fdc48d890098ef08f414c4c758a06132a639c0ef01e22992638c10f06e131be2018a550c3627643374c6b93b209cc1fa474b94b611c43a54c6981ae142c60c8bf898cf162c32684ff16cd319624b878303d52ae61478ab9052d318e49b858f11f92f7e566893d120d155e2c7855697730f8c1bf4b298eba2bc42834af393c6210c5874ae194a62b8444d45239652148c5794b2994aa148c7328b35187e2ee2565c5750a0d2ace2918bde93ff148c5dc48538a462aca118c2311651145e42982310a2d148629185208ee308c43b844a5894a2b2a262cbcb13fd11162528bcb088a13146d0450d979614323cac4a5088a1e54682450f9796143a575cbcb15d5130e25284c28893129422444d3888a1294269418f894a063a276c4a5179611142764a1d888a12945e58a1c93bb129422289dc8d9b129422286cc8a3711142528bcb0a36371a4a7c445094a253a630c445094a1e5467f453f894a111429f4513894a1114289450b894a111428540d7894a111406b464f894a11143278cda95a3002c56847a1894a2f2c22287a0966f148c59b44738a4611ca560c52315812276291889c926b148c49a4b2d90a62cb2595c85316551476118851c8a3f08c470b851e98bf214c7214c5d90a639122bdc57b0afe0dba62dc14114ed292e5258a5098b3050c0f54c578692295a62aca631972330a456ca4902fe13dc4564c4d900e138435a8c4c98a71d0439e837e98a3295c1bf8b550fa21bba53ccc2f068e2992063c0c914f2031a585c89b161629f2627c677189b2bd43384c4b9b5614f46d64c4994b210b40b287a2981324546044c4780722d92622c50313d220c2621c2c3007e0a5a30fc61f1499310652685330e7e1bca2f3cc110bce303a07fc0ff01fa102261fce731cea20ac72e8e60987b1efc1bf4c3b89b61ddc3374c399cd627247364c37888a129428986370fc530d648a858111fd2b1e1f98ac707e930ce566890498630a4c617c2bf05822992616ca59081a056c1fb4c2b8a4639943ba8b35158224d4614c68f15761cc46104c278e2e2c1438a47f58fea1fe41b74c2593620f3452b4c1f8ed62932567c7b710c1002e2528acf184a32046118c1f00153096261800a984706cc636485394b238f41ab8e3e894b1294526452390a62962222c44506c6148a610cecf099d307e224818e983b108c1fe4c1b88460eaa156c2ad04fe230a4e4c9c9138e0dfa2c6c58d09fa10da60ccc1101e6303a60bc5890b1a0dba5d4cba9149d015602a8036982b0ab413f88c49827288c2334c0d856a0a044624037806e25e25d1c60f0cdd138e52385e109c62e8c56fcadf1535302e2f185e514cd2e8e5d18a46848f294c1238c098a6a) (ReplayFast.packedGroup 6 0x2004280883685030a0415d899e9c6333940fc8ce69c5f07f465c8ce7198634d2716ca4700fa0c9c0634c6985060b244cf48bf979a29245fd8c190a2522f645f8b1f11792f3e20783f494030dbc6958a008a172f342858c68979b2f340548bce855f331466c8dc884ff09fc157899e8dbf1b7c5284e2b8a0624ec41e4e299446368a44bca53123e14d444b4e2788e20d443a58aa908cd389643d874a8ab735a46994217842e156a711cac508c52c7636d86dd06dd179e5298897163a226a285c50b01ae179c5fd4e218aa6231a70fc40d07e914f629e86c289531bbc58984a89c3b291c0768e049c3729443b68a949c3336ac47a8dac9c2f13246778d029c2b36ac5dc8dac9c27354c7274e1194aa0d2c2664e0d922a3832707c11f070901c618480710621383629a88a2869f05041a744c997961322262cbcb098913a65e584e895d32f2c57444a79796129a276cbcb09d928765e58a1c8a372f2c28d4e0b8806296241ac4231069381e72d8a570ee2398c2918b351c9e27fc725882b1ce50fb623783ec9c0b291c01e80ca90b3294432888589bf729641ae83f69beb12fc131837e9be729641a48ded880a0fda5dfca47123e139c2d847a7885a1e9a588cd8b1b4a27d457c8dcd1622377c58b8def1abe38045978d69177e27fa6f4c5750eda1d925f7ccf314c629cc5f74ce999d230941b8435786ae29625bdc4fd16f52d26233846500ca2d22694c4fb1a5137962d384891339378e6298a4c9bb3189435d86ac9baf103c20189409ba3140c3c488f89b9f36ac42b8dac9b9333c465c89ca9b8f103c20185da998330946604d4f9782353c33a4dc5900214044184dbf94ae266c590899c9b7b24443fb8824971f1b54528878319062bc45c74db389f6215c4194d859cb60e5c72e42c79cd639b44df8d84819b36ac6d680cd058d36c652c8bc915421f0a56bc67715ae19d230ec61d149936be4888d889b532e545fe4da789f61ad43544da1959a24445c24cf999f2294a6cec6b30d6e16aa6cdca550ade0dfc4e489a18f7e26843f94cc199d233026ccc6b509ae313a6caca571836108c04b83b29b2714cc2b84d9194aa10fc2018d8f813a0e322e8c54f0ba133e667c857095c3294c4658ae09837306c52b4d89925e1e6a6c3c08b1505344609d8a8a8ecf1d9c3bf875c90bb36ac42e8dac9a1f185439286b10c8934161968d04994318b4305443394ae10cc30345fb8bea17ec3cc4bcb9a221de4687418f9796063c5538c88831f063c6504aa7992632545538c809b0b39ac6858e6c96f715fc5bd4d8194aa186c3e08d738bb6359659088608be72ddc52845ed8bda17cc1bf4d61880608e4148460794ae122430344d98ffa13625e4c35d179101560af80549a2f291c193804314bd0036686800c8dbf1b7c52645878b0e162c1b74ccf91762c6c45e4ca39bde398c62ece011ad233f2618ce5b132e39725d1ca53122e29f246ac0d31a2d1abe46a86ae96fb1ac430b867496db110c2b64ae3808e10da570c7bf15c12b762b7837f0fa623122f5ca49127617aa555cae315ba33946738cdd19a22aac66749c39a8212ba4a1c0a90eb5196e52a86b70d66196c358858506fe270c5be435594b20d5425c83fb084e250a01bc037072225e41b7804517452dae2048c30965b29245b68b6a965729543978a67140a25d2203c40714a921ce4398a56846308c4596451f8a3e2cb2286c51f16551326264850c8987130c6504bcb831e328a596cc5d16591dc662e8e548a2b1dc46fd8e0e8a1f143c5e585151b29317e2878d909447143c6c747718ee2317a28ece130a39060e1b18182891f288c2478a4e8ef31de45264a13949a295430d89d9172a19d44b181c9049a284a67bc1611ac12af600a8d648f9b1f3455e40a38042028a064ca4701da34340644b5b96b629320e3c8690a5a071a63fc91f1ae531be67b8a5896532ca45284c57881a31ba5d5c11b18fd2b2e5288789159522b60b088ac80ab029c02a49ef94b227bc4f48c5707f50d361a68baa8f73252c3dc4b9188062e4259dcb8f14a12ce636e852d1671290e5218a58947f09e459d44a394ae122451f400d801a128a23dc47908f5248613d89209a4f0d94693457389fa15ca6bfc879038d2ee642688f510ae2ee268cc4df1a31346e7358e6d0786346a685c3d51a1504fe1b0813e96172c2c5294b0196022942551c6db0c1e192c3054a4590e22a8a520ca4514b11f161228a410f890206221808092e712944b946d9922a15dc48140e59492022c072453b8db214ea613cc27149d35f608a8a649af70d7c1b083449af31e0c5bc87649aef296c431845e9ae714d46b94d7590c62a5a6b9c7c1141e228a6b8c60f0eb135be1ae8a569adb29642b58d6b88060fca490c35f124135a6708851c9ac3358452a4417882e0fb26b3ca47007203226b2cb3f1241358e2738363052135865aa861912e934a635a86aa8ec328343b04407870e0e3430e84070cdd0d661ac835b06892c165268b050eb114ee2968d288827245429d40a98152104c5234d5f84622caa6aecd831b15356e4158a569ab310346178aae987f30fc5388a5282d72454481412f825e05aa541ca4901ca2a0c3cb4d518ffe20046a84d5781220d126aacdfd1aa7317c70687709a971dcc6a549c1938239b254eca9d149d2b4e52385b515a616da5fec6b517f9)) (q (ReplayFast.packedGroup 6 0x3aea794ca0f1c193b6e65c8c6092c3396c52b882b12c22cbc7248eda9e4f047c2a04f2589fa1a92767c537052d25764ae8ece9e471f4c3df87f29e43293c50f85530f22372e3178c269b6f36dc6e54f1f8ed61d7278ec4970eb93c6e67e8ab29e333c4c6774e2f97f6035a479c537053506fe3f180051c5e06fa07bcc1101ee303a10ac21511e621f254cca55071a2a641c34e139c26148a432c47908e2219278bcc0f1da703e47694f1588f211c432c4f1394e633421c4c3890989276e7358e6d0f320f541e989da9d3333946738b4183f23a620abc15716813c4610880de9e1f062c0bf818918a13c166688cef1b923c1468a4f0d87a60e320fecce519ce34540fe81f914d53b5e7318bcd166a393c725882b1dad3c2e6728ce703fa07e429b4ac58ee2398a4fcc3630b610e2653d89f887070e2456283829e1336ac6d68dcf1b853c1e3eb8c449e0b2fc43f141a7834e16c2685c9bf1a1531f66e58a3318f93c0e6cf8db49e030f8c1b84eff9a0e13a277ece6b19d239b277dc6d50eda1d7a64ecc9d196531de15e8c769df335a46fe8cfd1aa630826dacdb51b953bde4d589a914921e2428184cb10fa3bd62588b5485630aa41588a3c9de724f44124ef1944613245884227844e228a777cecd1cd933fe6dc8b171b9a357c6ef8b2f1bde33fa776c7e3198938fe4b5896910c929ee3f189ca8e6329ec3984a259c7e2892775ca1b1c2a2892774cd8d1b3d3b9e6f58ee59b6a372c6ed4ee396aa1bba35fcc93192a06fc1ee86be99ff33fc4ff4ed999fa3a9476c4ee19c9e37ac6aa4edf9a06132276ec7e3198a336276dccfd1db3398c76bce731dab24d46144ed381f6299253fc29914fe0a5a768cb2f19fa2ef65de89fe9d9f257c3dd4ecd87a60f541b84ecb9cd639e47364ec98d62185c3394ec780a6029c51f4b41839a2d0247bcb1d01cd171647b85c49d8b31cc0744033807200ca26cc4f309b13b0e3b58a4c9d8318ac55149098b0a2422506ca0d140e299a59cc36f1497153c59c4a1d8f12292c58384ae8877287453a8a24867b0cf421d4ebf9436289275eca4d0a66088c21e4ebb82b215bc2a487929d731efc4be4eb7948e28f4268810d0ac52a3e5478a4893fb293450789fc9d6b33943958ce680131e2c0044939949a1ddc49c8b5b06fd3ace6d58b931b59239e25a837f09ee239a73ec38d071211e473e47d18fa221344194eb18fa61f82757c73914cd3ab65288b1d1c353aae35886150ced3aa650a8a669d4f295c31289bf09512c165268a0f0c362c12751c6b509c219c2750c2eb05fa2aa274fc6df0eb53a764de87f29cdf320473741a7834e16d2166c535141e0b3274dc9150b6139be4a78e6e973f14d45cf4e998e560dc2737c7e30c6d24fe49f80089c8704cc7374ca794aa1efc72146c795c233e235fc6bf0d8e0dfa456c24d194d22ae45588ad09ee2b942ec4e9799ca33ba740c7b716392b562d9836300932b5474085b4806b00d402442a7943a2892070c2a701c13a564da89bb14cd1b4e2c084dd0b6115362a686d29d2720dc56d883a9c0f1edc6044dc3909a0dfa6e0c869125e24124cdca5b08d2120423347098e4e1c945eb884b06fd1c1e3848707133535f62808ae295772aec398411385220a540898d7c986f24544348c36999b296c234848308c932de234846d14c932a623c8a0f070930de2bb893312091b6643489330db12c466e08dc3162130ae6e18e069843370c61045239b86148a5e6cdc318552f2e6548bcd186d2ace6e18ab293ff370c4ff4a259b822892222cca9179a2f2c2224795979a32a43ca4b159b822c523bdcdc10ef5134e5e684d2943b2f346548a1c93bb2f3465489dc8d9b2f3465486cc929f2f344a74c61979a32a4630453f979a32a429f4513979a144a06bcbcd01ad1f8e65487e28c9f32a45e6864e95a332a4568400b9952002c65b8ccc8f4337046548bcd17961e82347cdc30d1d1cc66e187309b9737046e54cb5995232d2659cca9196537366e08dcc89d7022c0f2404789d6011c14c44eb923e13ac2d84b9f923e2e7a741c5350eda3a0c0d385b09d071db45448e830b653a46131899c9d1f24ec496c4ff1061171649685c50c85012602489789553296c2338aa908bd3a365108cce9d1709242b84e89854e038a32cc5590cb1011e19480469d0f295c31289af09513a1636f8a94976f1c945db4e8386c63a0619482909cff047c53b4e7d8c3a1d6228dc13314ed13b66548dc1179a13b45128e670a3530a66e18ac1185139e667483dd139139de58e8b3a800f001c53249f193e2132263aca49126e31d209ac1351cdf046c53b4e69882a0a3a733ca331b2d370e6e18a571d6e288475c4dc39d6e123c75c4dc19b8221ec6e14e5f99be298a56ac5b515aa15b2125c26304951cae39581fd149d19663ac86590df12d0608f8b409957294c434891514f932a665486df1955396652c840d176531565278cd119ba31522f9c3570be5388e52d8e231559395e7308e559bfa384a729c04105862aba726ccfd1cc5391e3ff880106dd39161b182909a470c9c6914e4394aa26b43b14e35864e38d2720ca55048610fa5bac15f16e938fe50d8e3d93f21312689c371007e344a71cca55048638e271dc905032216c271cc4710719011e02385b09c6f090c14c4e35807e0a6a719c5811002347a15dc9e90fa2) (q (ReplayFast.packedGroup 6 0x35c652686d51eae039c3ae88cb0e021c0c3e788bc8abb163c2ae4b398db635c23b0c1cd0231157636a878516b1131e2ae8b38850b29343b58245085a29547c48a0f0c36176c4308b210c8e131c7c18bc10ade21a413486df0daa3e54527889b094614cc4e4426990d219d419c8bc1149a283c5ca89631a9e27241a08269050a128c52787a9126216ac2c28a2b0ec13e060b28f809f3b103c1fb497f9bd6357c4bf4ceb8ed62ca2107ca4918e629941078a8296e7293c1088f929613308c64e45b39cf624d209cc13919d5070627085b30382313a38ccb730df614c456947178e2e1c645848a4e938327047354b71941e091a504ca5516e2274c52a8b71141221827cdc54f11753e6652a842d0daa283c30d8b591f2f31ac4304ef5935226ac77a4e1f82b6387a7cac30105de117a7c9ca4f09123e460a181e298b3293c2448c589f1f1dac58e875a9f1b24443f489049a6b34d476f44c7881a131a7c5c9730c6e3272245c78509153bce48887e91de5361e52480eb1b0d3e264ec83fa9f0f22c43d14f85885a31247c087a29e8f3d1c7354f8394aa061c0c586171a9e176a7c0c16306893dfe1a883fa9eab32e46618f551499039652480eb01c93df63ad8aef0eb93dee3b68f798b061d6a7bbccef09d13dd62228db495fb24f448046ef93462bf43774d6d8a1635b25abcb57149d3d7e3fb8a4f0daa3d7a213c42714b12c6e5238be5117d225e58d88969ee736e458a4f719c7a29cc5264f6f94c2360a6b6c973193931761a88ba097b70d446b6497b840225ea384c8490e112176578875c819b03341ee885c845305641144ae99c9232cc6f78b251abe2ba2559ce4b14aa2c8c6f88d5f156514465ed8d3e899f14442674ab398ba2aca7b6c1f5043d3dae528876d0b063c1277dcefb14a13da60e781cd1ad93d9e29a8a469ecb1b7c556434f839a0d3a7b1c47915511af652787830daa1af2451c8a316a93c5e78b8c10975f24ec5d74f138fb624ec62249f193e23c4c26445d18f1219445bc85870ba13d865ba83f28f5f05843d74f5f926e1e142a385bf16c213e42e14f5d9bfa14723b4c7690b693c963c48f24857716fc15d837e9eb7317c6d14725839e01d21f6c20307d91af652786230e4a1af25d6c8cf17592f162df8bc509f62c3a7acc24d06fd2b9e277836e8e3f2b9c38f4f338a623cca451c531119e228a7abc6d5176e039a7a8c7db125e13bc7a84f55936e3c6222ccb7908b20dba7a9c1cd0b713d466e2836e9e9f073c2dc44598a021e0c22c4f4d8b2a164c6718b5d1e831edc64b4f3b8daa2edc37f4519849a15ba284c5090a31389e52b862f1c4d2e9e3f18ba69e6b18944ce4f0594a21b5474bc7830a0d2e9e4e58a2492ff38046b4897e837f06fc74b46bd8e3e2b9c5d345ed982217b460746bb8d761af453342cd949a1b6c3b682cc9df7035c2858bfb17ca2b2e3b68aca9df3035c3e34ef19b7232ca76dcde7144d3b562b787ba9b9f36d46db8dcf1436345471e45eb9492140c3c885ea937726ec1f54e8985463a2251ace49146937862778de09d7b24bc6de4e2794ae287c3ed8dbe809f013c0314de1948a338a6efcdf11c0137360e78d0889d71cac2758a4e9b93233c46141bd837a087a684ca4f042215a20dfccd1149e3c140df8dc89983061c0ac8cf8966b39ac6608e6c95d3376c77c465d8ee2308473186c51ce62cd476a465b8c3219120d6c4f70d51005632e81ad0cb50036009801500191f360a881530f99143e574850e894f129c2874aeb95d22baa347c4a715d5144634785108a131a3c2844b159b9a2c5265acdcd1bc132ce6e68dde8987130c65a418f831e32d2274cd0909d1327e64f8cb29c273cd452a49398ab224e256acad5148d101e54c84069a0f3cec52d4d039d7a294a67bcf4114a1319e77d8a50943b287452846d38da6291a5e4ce2714b52dee3298b7a97572f2452c4b9f830e33da55ec0111579028e00f80a2840f1de4103415786b6055a019c0a700652e3e5cf8a52895312a452b47f9971e29420c1c61d03051b863fc8c6686c30d845d546118dc225343168610824f187409342578fba095a12cc7dd04b104ae30e812a92ff33f46fe8e128dc700f407681af009a018a262cedb098918ee31d8e6a87070e0c52a463b9cda25fc4df863a8cfb293c37185510f0619f2157ccd118aa0abc6838d0309d23bc2669ca4901da334a6ecc77f1bb13d2e27b84ca9d2b3a5473644dd948e247c30f84dd16393d2652b89af0c4212a27a2ca551c9220ac67e8b2f1cc63d12127c24f152d0886020822092c338046b489608e27295c25489a314421c4a630cc6109893be67008deb1df1011e0238a469ddf3bbc7354f47936a39b27a2c82b1ce63a9476a4dcb949e287c3c18dca8ecb1e0c36a87649e87078c03581ea801328640044dc39b8622aa7a0c7830daa114a023c04705293cfe67789f0905b39ac73689bb1cda1e642fd89b510593c6678c82ae9e47379c6f548ab8ade2d54791837e8f5f29240bf88aa8f2b1ebc44f44c98f2a132230fc61f148d3cf62c885369e7711c42a08aa89e732d544d14f37832a0dba757c84509f620f2472cce519ce2394757426184c226725decb2f177931fe2b78c7e9e6b296c2388aa91e4e0e12799c8cf113d3cc63f189b69e5f272c35f87e29e5b24bc6e24f2b922e0c9c43f4ebb830e) (ReplayFast.packedGroup 6 0x1c944fe86f3058a3e147b2824d04aa169c455821b117932863b58a4c97d309cc0288a2f14ae296c21687a312da293c6d883fb15de3e1c52a8be9149a186c50786d5178226860848a131eae09a44d04c3d98da21a445f8be516fa3a8c48a86c6960b29545268b050c36283c2998941097e353a5f4c76b14991d264348a5b145e10b41398aef0f4632840ad8a571d7630f42d38051145e2954499886904e6328452b8cd51d7610b43d1815b15de3e1c5f48d650e9235c469b8b5c9ae310b43d1815b14aa1b445e0861b149935965788a2f085a09cc7c38d650ed629326b2c7890a0d30f67c38a55155a293436f876b0c3602cc51d8bc1187934de5be8d990ead33565078a4c97d30e842a78be91f093286517842d04e61e8c52d805112da293c2ae8a4c8bb3292452a8a4d0ed6186c2ec4b6b949a0b3430d8a0f187633546044b3d963a27f2577c40f07f52af60478f928eaf15bc758837e8bb319bc5268a55141e250443084bf0f6e353c2a48b950a661d443ab8b1d0de6063411285d8956309441b84a3b949a185433a824d01cd26165e08e7892db2af47a78f8092c314d44fe46d194aa2d544b88ca70da1102661784090531230e52a89d51b011756265887d1de9174e2ea8aef0ba5159e3b985669183023c461405180a2296a2b3c57b0eb50416108856681ff03fc0828ce890bb354c7738dfc80a309cc02847ad8352181630e86b915ad146615f82928703295457d89ab14110cbe52a83f7081e0a166b28dc6838307c46174193926e391c05540b990ba2d62059ca551f12283c30d8d7280a332e45688a4d0ed609142168de714e201441ab80b906ba0d445648a571cb62954724882b141e186c4308b9f18d6275473d815b11623e046c18cfb18da0e84224818f198e2aac3478e0910d202cc028835d14ae0d4452a8357048a29345078afb10d23aec5aa8ac9085a186c4308c6b0b1e056c458876b0f1236645ac87ad163902ce5248bfb01ae3e2c6618cdf14c63bfc51181c1039e02340598a55085a293430d8a0f10c231ac458876b0daa179c0738af10e0a3e62059cea50166291c7068583032507064348e0914aa293430d8245141e21844ea8d8314ae2bec4d58e7b139a274c4158e491cb629c43b58a4f1a6e1b54582849519423b7c2d58ea51622374c4498e471049064e0e0856e8167035c7c58c19001a374c60482af17ca2f2a028c647050a29343b58051156208e411f898503260cbc36f86d50db61b740598a4d0dba1b6c51789330b1e391c05540b394923b1c4b080b30c36293c5248211149a0e045078119068a34340fc808d0de62a0c22185630e4a04dc22881e28167293c5248211047e08e4558886901662302197c869145e29343b5894316523df43ad84970b26146419788c103f2039c4b6860f0165146652687f9149d064e028823f04722ac41428869145e29340c985190dbe1b5436d86dd1476187430d81190c0a292476382111a1a02cc1a24a3b949a0a1443480510326146436e86db0daa08fc11c8ab104861dac1228a3b0dba1b6c51789330b1e391c0554a3b98de2924108805910d228bc526815b02c63e0468681f9016602345078a83151e1bcc2b1893d088604dc2b48724930b28bc5238583125e104a29dc5930a75258652480a51f0231ba460cf8118dd1d864e989cd0205181652686dd0db624cc2c78e470155146611f8239156228bc526876b12862ca47be875b092e29242c98ec7065e146430e861b0c1e02cc3b083448a3329247638497047e08e407381f91f022d0c28c40b3949201646c3849b093a02340e78a83151e03bc07885631de602cc09b8d710e491466343867483f3292404681cf1506158c0fc8604865f1fe45264193949a1fe4527410981ce19d45e08518816b056c6f64051850a21a45178a4d0ed6091452a8a0f00a2274c4e680b514aa0914142805113aa10b46168c6d149a186c4e989cd02060cbc5278a49042227641fb8163093628bc24e81090dbe1b6c36e81930002338c7c141939f0234340468d87150603bc07880b3147611440cc81e28213293465c8a7514aa186c4e989cd02060cbc5248c1913aa360c67d8ad10892063c6638aab0d1e2fec06b8f8b18aa3bfc5118aff149e08444ec8a0f1c92382424d8a2f093a29c46f3876b085a250c7bd8cb10eb6039c4fe8d8717ca110c5e58f551dbe362c4fa8b15162e357c08485930002338c52a8e7b048a02b411b84331ba62d746598ea515f62a8c6f7898512c104267c0808d039e1c945418451167a078c0f485630a6e064c0ff8109118102d652385351c1a24542c185b5119a270c20982670b5502ce52780b501662dac43381f70c093e0e72384b69183111c639432f90d228bc3b589330b1e292c7be80ab0db6391a081c869149a1dac36a84951652039c3c387030e521c042de85ab118101465268a550c36283c434849b093a1dac21685db10c22c8452b8c2d0cea3e0c5e0866f0ade0d8c7948269148e1b5452784a30792272473c8533175a014416181bb00c60cbc4888103020a2daa7cfc9330b1e2a027cac7fb16390a16216828515620fea6b8c1e30c0a112c050809b0715179e52686d50eba1c14073456987c6017c0328869149a2f046b8856f0ad2078c3028a570896169c050809b15ba0e2c2998a0f0bcd35c65e08d708e47295c72e86c50e45))))) (q (q (q (ReplayFast.packedGroup 6 0x644134426d94aa293450783570c3621843db835d14ae1dac032875b09de338a134ca4707b62a3a081cea501fe293452a806500a210b4134840f13aa3e2408183f7093a126c36f86d50db61b741978f8284d33a9413680ff14922954526861b0ed6019413486df0daa1b74164842d18590b26337867505922d742ca8191125e02aa164ca4f042201642168a570946181c62c81431f26094c128806b014234247c08371037606a2134ca55149a283c30d876b085a2e54134842d185909a65e08a3b06fe1efc2ed8b21149a283c5ca8d4f059209a2136c0ff149a29540328051085a09b420789d51f120fdc24e849b02061b7c36a86db0dba3e0c197ca49149e0844054858319c6291c000847d147a361c7c082bf0a6e023409b81e30906083a081ca5513aa360c65c8ad101fe2fec06b84a5031e331c5558cfb0d1e29d42168c2d18da3e2c6618cdf14c63bfc5118aff081e0fdc73d89cd13a62924526861b0ed6019402880e712862ca47bd8497148e2f9460c8a3d17963d5476f8d8b13ea2c5415e8e0919f629d452a8a4d0c3632e472480651bce040c5388a4f19a207e458b8f0b13963e046af8e3d142236d465a8ae91bde374c7008d271ad2295c72d8f4484db21a452a8a4d141e186c3b58065085a21844a084bf0f6e0cbc36d8b1d19c630b4526866f0cea353c0c88339188214cc05588ff0de624c4495891304d90cbe52a8a4d141e186c25f89410ed610b45ca8c2d1a9d09b639b8a6681ff296c526876b00ca163c43489331496240c07f8357159209b436d819284db29545268a0f0c3610b44fe8275111a3e5a07fc06501fe1b640288a470b1e21a449989031b422b3462180ab149a292c52d8a55141e186c216853b04da0cbc434858f00ca293452585d90db6064a38ccbc10da10cbe52a88b1065e2da2136ca4f149a21a4525858f0ed601942168a570c0e128c128871904da2da474f84af092e31647c980a116a11c66526886914962954507861b085a1c646478b69081e2b3a38cc42d149e181c3ee84a314ae244c52688691266163c52a861b0ed6019474f8719139a12bc24b87810f1e3e4c2de88c08e3329544c289408bb329343b580651ef914ee2c787850daa2c0224ac77b162d11fe4348a92865f1edc197447d880211ee1608a3c87b724f405542af8026005c1574381943224fa166c3dd0a6e2ae2157c36b1f0909560ad8213835606a2105c055068903fe4348f9e80cb09cc52d806506a229541ae8a5706ae2bc45168a2b149a1dac50780ff148e245429a861f0e3227f426d81499d022bea08bc52d13f903fe0a48cd1197210b45178a5b00ca0d7452b8a4d06a2295450788c31c3e31b4224818f198e33745688aab1b06186c1b68a4f1056392472d83571cf63a9470480511bce29c408b8ec71832218c1d081cf011a00346e980ff081e28f47858cfb19e61a3c77f8a2316223b7c6778cd919863e2c06b850b17f62f941668e47186d03fe6e9886914e2379c6688cb918da11240c78cc719ba2b445558a4d14aa283c4618d830c361dac4158e491cf63a94517894110c21edc5b48bc11a9e2dac68a8ebb17ca33cc5fd88bf01fe33ec2698aeb193e0aba08bc86914e2379c65c8ad1085a28bc52d806506ba295c526835114aa283c4618e1f18da11240c78cc71556360c30d836d0ed605246688a4f1056392472d83571cf63a94704805114922fe475d8a4b01ae3e2c62a8cc315d6336408b840f18d628f44588f0b19f633bc77f8edf14462c446e9832705220d8c5fe8c4e822f29545268a0f0c36218408b85d884131dac30d8674840f29545048a030701079e29986fe829309cc4348a5b00ca0d4452a835d14ae28b45158a2f085a05244e68c6b15ea22c4526876b0daa02e424a80e70b7a1ca438085ab0bdd052652d806506a229541ab8a2f085a387c526876b0c36283c29d8b0510c2045e3db8b68816721a44998f8c80cb09cc0328a2f085a100c1fd406584e6019412a8e4914aa21a45388de71cf63a9452d8e09145e10b47c38aef18921e8c67d815b02c631b42a084491ba6063c0058a4d19721dac30d8a0f0166230c6638bc10f7e360c5558f571a2a29d43478cd119ba33cc77f8a2315fe1dec58b8d5f022e29343b58b6b0a6a1b744fe4117948e2f942858f8b198633646778edf1b1627d46598def1c0235a467e85231c9e354c6fe8deb1bb636d45088117149a295430d876b0cea21a475d8bfc822f38f44e580ff97f629246368869187a30645e587e317ca1b3c48a8cf88183121c19983c480cb09cc52b825514aa21a452d8a2f085a3e1c57783fb18921e8c6d881630a8229343b5861b0cde0d8c0328bc114aa293450786d5134101965278489094610cc0a18117017e09447c283a100be019402e856516d6079c23282130416291c05081470292299423d847d08fe0f6c10483d7040e0c9407f80c084ab09cc5f48a55145e10b47c38aef0f46056c6508255148e293430d80b30a6a30ec3db8b3c85fb252c7a0425599421d245fd80d7094a063c0058a2f085a1e8c0ad8c6d1f1633245558cfb15de3e1c52a8be9105629247248a711bce39ec7528a5b1c1201445268cb90c36283c05988c319862f0433786750f7e360c66f8a6306c63d5c68a868f1dfe293c6688a2312da2aa466c8e5b19de3b7c5888dd305fa0c1444388951572) (ReplayFast.packedGroup 6 0x200c72c4ca194a22a7e5b48f8e876708dc5ba43af94ae0ecc54f83ae845708ac79b4c6b8fb62e22037c06f00ce0792630c24115312eee1228308916737e461f8bba8b17292427e858b116531363b98d630cdd24861b1829286e70ddc0918373150e01c463841ef846e2482042c40d155d01b6042806d03dd31062b181f718e530f62c789370155114e2578b0708a530b63b98647189930a63238b7c980729640b1836b07e12fbe52c840306a22eca5f4cd7506892f6e03c872496c727545b14bd7880638da15ac2530b910a0e14182b510652f4e1fd8b6b945e29425a8cdf1164e357c5978b37099e2aec49a8b3d9ce6398c67e8d6916233c8c7014117822e29324ecc9d918052c1623c8aa895eb29442ba8e1a95d3327431b46558caa294246fc41b084231ca46bc8d711be299a56ac7771d55298e3da8c9689c7291c48d84e294bb27a47154a35873a0e3250cca711ba9019652b806506e1282652b89e91b7d280e52a8371047e18324fac64f1dbd10fe52a8239087d04e652b8371111e04e24f8cce10f2d18fe497863e936b37fc6a949a18886307c3ac49858422361a4bec443061125e652a82431b21011e51e804692db1414418430d80de0c324adc07d018d082e546820a927f10b41398c2c918f19541fb4087810e2f4a461ca55080a23067078a54917b38140bc8062915301c445441fb814607cc0fd8a64911b00f452f48878efe1e2c2de4861884a30b23f3cb9504960dfa04ac09514b51d266a08aa88e571cac051430d94a6021418687488fc7330c62a8cdf17dd1e1e52b89e91c4d0c2e033806d06151d865238535122a16d23a4c08500de0c2a394c7790dbe1d6a327c50b094a322464e8cc50c9e3c6452647039ce60f6e49a83da8e03191c5ff461389ce275433c45258dba1492298ce5b13063972083c613020d089e5238531044e16d232ec6cd13e115a66688c608a773a54735448794920234788444b94922fec60c894e87b72b046148abb145e1422197c5450a49025e050809703c90a7e3ed8e8c84db2f6c52c420f9236160c43d8d8883f312ec48381b58ffe338a0c9ce5d0cba295a07fc723146a39c204fc4e5189d01461398050812b1224230405180a2296a032c88f04a20eca028c051148e160c48a806510d212ea028c0ff00a20d442168a4280a3025436f80ff06a2019402885d9080628f416182bd013e064c5248a4d0daa1b6c36e8a4f04223e0c0548ce3036a361c000844d08960dc47c081370ac906d60c98a49012a293436a8a4f04221b6c3b5805902c6059404f85410bb2014407f8403147a0af416188b102b61b7c1a88065085a02a46718d8700020dc47c08d91026e017c30d87b703c62a3c228893d1f1215a20c9c09500ca163c52686db0dba064a04fc5d900a203fc20180950dbe0d44032809f012a0194526858f0db61b740c9409f949a1b5436d86dd013e11b404c832f1f05027e52686d5149e1b7436d84030dbe0d44230845f090e126c1978f8281331b54527849d090e3d9204ac0ff06a2019404c80ff06a201945268095015209d46374095812a03fc1a8842d14850266523826d18dd025621680ff08060d4404a8099089a0fea04cc1f90a760194524809900a203fc2018a3d057a22c4526876b06a236442b182a507b5026604a88751d790256526876b01fe0d44032842d0806323c4a185d900a203fc2018a3d05860af42168351191e11f4526876b0a7607e403280950bb2014407f8403147a0afc15e842d06a2323c23e8a4d0ed614ec524805903f202e424b8099057e0b0c15e8a4906a20ccc14f8a971f021c046c8846908da083c04687f9149d026625580ef0ac6364465b849d07f502561fe849d0eba125c04c82bf1492016465b87030a6e027c0da809507051c0e6c387f9149d02665248059085a02641b88d870ff2293a380ca490ac60dc40438a828133027c1c38099012b02540d446d99b1e0e122f3c9b5134917664348ebc813f027c04b81a88b63185479d453b81fe0d44032858f149a09d463743db9492016478e84aa83f307e407f8351116231ba0fcc1f901fe0d4463741f987b629340328f7b148e1dac507861b01fe01440ad83e103f225544ad866f10d20d8c52e853b10d23af229dc291064e04243dd41f987b60f840ad8065149a1dac7be8f7b148e2ca424b875b1286186c028853b147a0af407385b10ec2293c0fc8f810002338c34c8aa28b6321a4507861b0ed62f04337867506c6297414883270b621edc3df8ce3154608b46c9837e8b63283c4be8bad0f76232c6a7453b90d23af21edc0ff06a210b420183fa85931dcc7bc426d8b061f9a134c92b0e5d052605f8f808207029c4bc40ff94b6191c07f8a55149a283c30d876b00a210b4081835715920d741b48a57118609a42078c6b1f0209b436a81491492293c046821100b228f41528a8e8293291c29a89150b061bcc56a85b11d06089426d8b55029109b607f842d02062b245268a55141e0d7452b88c304d231ac1b48f81074227344e9840f0c361dac032805101ce09d405c8f7b196202a424b8a47147a0af413685e703f109b61328a4f0e021844381878706de034c5eb892b0b7a1f64463426995920d5c07f8a4900b229545268a0f0c361dac03288610f6e09b436a86db163a293c1c8821110c602346718269085a387a134c66f1876)) (q (ReplayFast.packedGroup 6 0x288c5868da30ef633fa7afca550f7a26b43b1454d949e15347af41bf837e3b7a69ec8691a793c0607a80f71e0227da7dbcc8919393ed667d8efe8ec71d8c52a4a9784ee2a5a7d9c35706ba267a646cc8d14a13ac613c8d22803b0084011801d14aa11c475841db8992362a0ecc1db03b206a27d8c48f0912295c56e86b10abd3ebe21384250c8e1aa274dce9b148d35ce6b98a54959f29544a58ace9f5b125c3c181e49efb29443c487de9b9f294c43487ba9b8324bc3ea88ba9a1f28446e747cb8f961ec45004c27922a37023c8c7910aa6309a679ccdd19e5188e3118d0e9e07365c5308f029b9f3df46e74f4b846e2e122ddc9150a6a16ea1f6ca59085a09cc1f645d58baa292277ac45314a536f65248b551dea3d2a556c453155a294c43a8dbc9f571dcc5268b1d0c3614ac3ac4511949224cc3c48f130a22140c40087ff0a9e17442f8836e91af140449040079bee37e418b800711ad3ea648d8d88834b069441d472186fe2edc2a5872097d7293c3c2855317d53e6e4a6892f0fb631845ae8e471d1d3b3e52b86251411318643c8f9a849f296c2448452846b08d41274b1f86de1fa46304af79bee0c5c6fc46138c2e184a4bbc6a30d3612a211ec2bd047923fe6fb8c3f0fca0b941f18ece916f22dc4cf47638ec62bdc4bb467992022c7c47f41ab8c3619e2035c1e303d601ac0d54ba5974a29227d3c8d71bf13cee52b8f3b0c4a28241c64fa5884e0fe2712c811101e19ba70fc91b0bb236247128a52980f100c6034477864e010c45743fd880610b41fe431d94a611dc18e830686530a641948a9a8093387c0244a9b852a0d8c51e8a9a9aff14ac6bf4fa3941e1962264ccb9099218da59ccb39149935ae6b58a588a37047428d49b188e2133412189b1071d3e862138aa09f3327542ed4c1d86ba30721e3c76b18090f06526876b022d064e6f38a711bd638046fe8d691aa6147c0c943bf877e0f041e38c729f2f29243c4858f0a213256723892f1061324e2478b4d14b508ce119824d0dfd13c664a8c9319ca339c75a874109e13e3e45887a29e1b10341398e529d9b29542388ecd1e1a18f409183709e1b29541208f0c899721f426581c306fd3e1630d8e809eff04ec1d84f7d9cce36d27bdcb671c7936b66cf884d9b6a21346d647a784e61e9a5b3ceb516cd1c0e7318b310e0508f611e8296862b20c418a88389ef33504528858f16013d9e010895a9eaf02a447e4f558ffe18fa7a9ca3d1ece011a01dc15f04f200ea711c48f1c453d3e02e8a369e9b29642018f7e850b27641424f4589ce30125b3ca731a2a293c0018e3106e11aae0a687e916cd13ce35a84f30d553d063e988d31189297627b86b50abd1fd649d87db17ba22ec2df854f0fea297279dc9bf1e693cde52c8a8d0f453cce52b8a1f0fb62672675c6d519d501a6034807303c91bbe3778a569e3b0dbc3ea8a009e371b7c2cc4629949e18a43c18bb70e3d38b652380eb1c593c663f280030ed130762068c1c92b3103c3f8495792ae2562630cd2b14c530761398c1c8dfb1bf4630479d891e1e720d7c1af009a03b401e805700c53c46497883a9de70d141a98e7e9db7295411d88989253103402180dc8883090422083068943248c2508928967b296c238834b012913d652b8489069634ea26bc4d709ea10da4ffcddb1be22c9c6af8b2f167a27fa6d5c06915392486418883d086e0b14490484d9b6a373c4268daa9d7b354c6ffcedb1bfd2d9e3268b669d6329541a58c6081632f940588be29d2b23f4576890701522b344ad4c6194aa0dc44478c609d1b15ac5f74e838bf614ea740cb690cdd312652c827d189139c652c842506ba0fe2722ca5900a119665298a470b0624543b685350cb22a222f8c50313d217c271bc21100b206a2713ca55080a1bf24adca470ac6256c1b84e1f86c615b2707c279168d38360e681cf151928860ad8c06891f123c5108a569c172e8c12282908bdb06240c38c190bda2922702c4e70ee616ea6f6c36f09fa2e0a552c2731c89130e2618c93031e11246368aa5192905a645881689247294c5238327124512f652380450979102613984088cbb1974526464f90d23d32264c53f099101260248a468a7f14fc3274d9394ae293c09d8a8b01420eb24fac53f13e9159e2b38a5099833e1452c45d18ba22922068c0d1148d21864308a58930b26145244a639296298a05ac0b514b10abe1578a5888fb09cc23e42c985922942245c48b1491316e7bd8a5095972b2c52843ed9c3e2962195c32b07d92f6e7a78a5a94973d4c52d49e79e66294a004c9e70011250e0c48cc0886b109c21a474d86ce073462d445394b61d3455642b588a62942138c2e117b5029613882b4810f0294043493f927e296238fca4f0e3e1c722e9c5d3149122ce517894280ab09f402a486d90da292a3b4c8b31bed178e0a281990d550eae605856c81a3178c3b440bb817603441d54c8794aa392c78d4b538422321c5a94077948e03ac03b80c68ecf1d9c528452796aa0dfc3e9899e865f149c1974659834e1962550ca590f462a841fd445f8dbe11e422f4d8f880600ba6c0c51d1bfa37fc5388dd5144d35d65268b1d160a1d626b8ca470ee6069a2d3c6df0b4e2ab26b2cf810f55358e7c78a509a6f0f8c3f24cf98c2e115a677c7730aad338612f813099bf200c7058bb299ab) (ReplayFast.packedGroup 6 0x3b7a663ccdd19e9130e2618cc69993130c664400b8986002a0c7c18f198d33160c78cc89797063c00549b7979626da4e5cbcb139525ce5e58cc48a17142c4b944a58a16129206bc0d712e51f2e207842707f51836139860c850b1f2c1b74167850a295205cc16701710a2e7ea8a5885130a241454de98db637a22ccc59914b538167f18a589b8305547e44ceb829a3eaa633ca4f14ae025c7bf43fd84e60ff2603c349180d11062208a5298c333ac5284c5d9d1a296232cc65914992d7e7238f1c8cbb39dc52846298db618a22c3c5871bd914fe29f865c92c325845264ae99fce29424e8c1231d8523b662e8a5890d721dc6e0480d98ce29423d3c7a714b11e6e50589d08d57053c35545b78b6e291a2ddc46314b515364998c6085fb21ac17e44f982c23f6a253d00f1ffe360c57887f70a9a295c253818f094a035c68c8b5f17f5129e27c8cfb094e32e4661454d94b6403c52c835d15e213e467d8a2f1ffe360c65c8cc3094e063c25290151c5d129e7fd8cc9094e397c77f44f9a01e2bc47ff8d830a9a1dac8078a5915e228bc52d8fff1b0613e48078fff1b06296c5178af115d21fe43cd8a4f14b2056c7df8a571d8e09c45d7892f0b751e6e2ec8a5289f331b47c580d70a161e6c5fd8be510f6139c4068a5914b628bc5788ae91d8e13e2406ca5706ba109460183f10aba22c45278c5717b63fb22a6cfd30c8e129406b879b1df638145fd44f994b628bc5788ae914b21fdc49b90130a161e6c5f2887b11da153427c85d914a513e649b87f714b62f241388a5510c6186c4ea8b051ae613e4406454d8ed61532702c6e10db634aa5afc9370ed63f9c7838b1c95d31fdc5248bf9126e035c80945bb97f6035c2528a5910c62ba47c58fd31a32321c6368be51cb2246c2b58fe9079e34aa27cc4e70dc21db427c85c11c0a16ec297852b14a62f2452a89d516ba2d7a2a6c9370fee293c36a87850a0e27a4783854d16f14056252879b10f61e2459d87f91e36293a809c4a514b23e2c7e987891a3231b40ad8e771f7e3c1c52b479b81ae142c5fd8be512361e6a6b7ca59084e27a46b783f0a023208440f866ea01f403c5f290050ed6191c2ab500599f6142c252818f190e2ba480286d51905403e2c18fff1b0624bc63c500d9a563e7a805c64717fa06aa531c7fb10ee298a802cffb2009203640685c29f0b1dac7c25009991218dc64e4fd195563f42802c4a7200a3bfa803ceff094d3f467e884a6a00b332462a4fffa00a063c2618449094a320463680d70a162fec5f28fff14a21dcc32387890aea141c4e18a5b0a0638cc52c815b1f7e295c4f48a4d0dba1b6c7e48b1ca00b002c65c8cc7155633ec34750038ad63582800c0d7094928861ae8a209fff063c2618449190231b449f8a5a9ffb08fc51e4ffb801633245554c8794922fec60c84d284a3295c1a482508d9b28bc6248d06851b0a346c1402d805a0dc22f8c6510f1217c22b4c6cd0ad12f467258b231abe2f446434ff99236160c33c4ac395863fcc1a94fd5881a3f52694c9e91a513fde3218a6713be20ea145c53705161b62665c4031b22332a40ccc4f033e157a402c805103220927fac2731f020ff27b8c96b1fc910e64918439124d2f1e0d28bc693e327a46d384b506fd12ae255893d13e115a67b885689fe7090c6914ff18b0a16ac4124a6b81ea03dc53589f69de72dd40a08ef288b327a422c4fef96ea3bca7f6c56b17653fae5288b7915953fa6401890497ff24cc412460997fa191c3b58bff06fe139430486710c3a103c1c24fe78b1e3df27f2c045008619ba567ca55141e2b3a7ebcfd714b537fe5238d0d0ac601f46b3475d8eba2bc42834db79baa28c46ff4ba5949213f43c48ba498fb16f439a856e834b06944184a1b8fee2f123c8c791149d151e52786d50f0a151a218c8b107e900c663e8db4805b00b401880e2882f2c741e043c59b6a36dc7338a1a84070cb4101841686670ccc21883c49bd319446f44b9794b209d45cb443394ae094c2194e21943e3882761c61d1d8619da4cac98f132a20ea5b0c5bf0b8627a427d8b608f3724dc3cd4633948e14bc3194d4b94a2160c6a54fe386a62e8256fca470b06187a2dbcadf0b6d22e636f8acb149922de45c88b69fc309c44314fdf885a0144601854114a53a060a8814d13aa137c7404fdd891e114a2fccc11181e03d42fc8e148c1b2954121840306921b6430685371c693f6e0c58de29fb329641398db09faf0d74127438193ca1e3c51683808e0733f438148a1949e1224450493b8a0624ea5bdc7fd16f53f565ba83f482f705ec71b4fd3990218dc7db4fd18fc63bfa6facdf512813f3e52385831d3512e64ec84b892073504481446388c62b24230493f94b20fb4564893e8ccf023c33344c1843613022cccb4b0b313f3620d842114c939be73789ca979f2f3c52c48d79c8e27a43ed892f11ae3c727e5c7d9140134de69b876887670c9c13883b317093e9e26d8c4e9b471f6c4f48dc499af3e9c6fb4bdf8fb6335a128ca5704a20ee41d74aff927a2f7c57680c695f32be457f8e671b453f2649b87d71c8e20c27e3ca59085a3cda3e3c50b0f8d32a6654889e9f8b30dc5294fc38aa624ee49d85dc9f83091444f4fbf94b210347384ca9848a32a2633c58318cd3ef62c18e1a9f77296420683f69f73160c4978c7899ff))) (q (q (ReplayFast.packedGroup 6 0x1dc476b8c20843729ec61189ca842f0d7c1298c1a840b295c21183ae83bf15246e441d7949a072e14b84c10396075c0ef800d1316261c4a58a51040a085c51687f714a21dac26f842f145617147884217840a1fdc14b84c103ae36ea102c2970982075c5288647042e072c0ef876b0c362cec102800d1312261c2178759114e086c4a8892f04120a0c5fe421789e629441ab8617042e296c5278297098208140e581df07422b9452c8aa1114a34d420683a700220fcc3868a5114b60ecc5298a0f0c361dac37a470d8e1a15045a7470d9f46294a30bc2970982075c6a08a5103be2a543b544f3852e1544260c00d1316261c7968b5c842f296410b8a530982293c52d84f31a823f5c0e681cf0ad513ce4c5800d130e200c4a5894d14a2338c6dd8f2d16b9130600682971316261c2a88f2d16b90dee5278b4b16e5085e14b800d130e262c7968b5d14a2077c1e041e994b21094601400d801a293c52687f8801b003460b8a5908460a5c52d8989129a252c1ab870d03d23f5c52886df039a38346718a4d1f1e0fec7c4861b04121dac5e085071d3e1c3c5168a2b042e29343b5861b14b22c8450789fd112a371a10bc217160a281443d854107222d743588d9d0d9215145344217949a1dac30d871512c62e543ac81cb00fe085c26041e986ae00343868a59084626244a6894b14a621a43ef8f8f1f1207a436f8a4d14a2186c5078ce304121dac5e086b1152a2e5456e837f11d63b220f4c00d14b2108c1ab87df1f1e294c4c688a11a520a5c2798b5d0a8a15441ab800d14a6296421187df11420fec52d848908ca0dec23c8f891f1e023c4c689871642185c6b987bf06fe2ff425a8645092e378c0f44a699e820dfa279c357001a1c345298a5908461f7c45088691f123e3c4c68989130e13cc6e2856f114d185e52988691312185c2b788a6914329640288a508fbf09cc52c470d9fb2296a352c7730fbd00360068b0116ba0e4452d8297011e32144c3894d131a2b944a58a5119c61a94387849711420d146a08d271f06294a26ac50109aa20443da46a59a8229a436f870d14b629440478b730ca61404352400d94b632145808b5d129625345288ce31a822b9414b808f039e00345288ce31c8e347a006ca47001a3e0c5294efb8fd23fe276fca5900a132165278b0116ba35046428a510daa293276acfbb1a4e2dd2580c29703be252c4a68a5119c63504580875b149a1daa450c1cd11412c065288b03052e077c4a5894d14a2338c6a08b00982f2b9414b894d1296173476a8c1716ba077c7bc4ed59dbe294414b8ae50b96173452c842314b626344c383570f463e3c3528ed51f020e8477d8b5c9dbf09cc52c4ae5931626245248ae50a9a2d72572ca4915ca252c4a68c169acb296c7068b3c99b7194c7924c17982e35045d88a4c95cb292414b8ae5130e262c52c8a4919b6294452d898d129a0d5c4968edf04e6359276fc987129a262c524892d14b2336c5288297131a0d5c77d8ede9acb005c0098a591aca3e3c7924efb94b209cc1c88a5914b63e3c7928fdf17b6154c527492d829a391c4964edf930e262c52c8cdb0722294452d898d13120d5c1a282771f1e3c947cd8ed59c8a349c5294e1393aa384a764ca5310d21efc76a4dc59d92063442d4cdb884624dc6e2446788ce293423c861b19b527ce2bd877313e5238e4718bfc89bf294432382b509be358a761ccc518a93a3610681f3011607a273bc3911ac5137e4ea84de87d70fac46e88d906fd137e329876b0d56137c34181aa976329443298a1c8e2b293430d894b187633ac5ae44378eee3d1214bca51131225344a5871517be37b443d88691a56391c5bc8a53149a24bc28087b5129625346718437130e262c6e28a5916420d5c6e5824f012a2cf46a0847912022b34408827306c60b144908297081e09145d84e2f8f8e29ea069ce3301a62a4a055cd410155384e26f8f848e131c245db471594b626244c68a4d129625344c3835717be21ec43488791a56294c7a883911a4a1c526f6c87917bd36ee497887911f9286e4978a1a9b4b13e432247158dbe2d2c38a4d359a6a296238aca51149e1e0c38a42838d060a0a69ac40d1ec131c64018273125e06923dac9e90fb620f212ac42504a9163671c86d918e1129e6c18ef11966312c6cf86371c62362c7768d3484db295452c8a5b06a2105423882431792230470982e102be09b21f6c3ed1902002c67d87f91b4a0fb43fc8a4f0ed6403c5178a5b094e29641398c810cde36c452b8af11ffe360c7e98d6d094a2fec5fc8be516f62ba402a86dd0db62c743f48dbb0fd2139c32387b50b1a37b45ae8fca9b772954476835102ba341c7e24da599923692337ccfb18da1fe431b84491f6e36e21f6ce2f201e296452d84a7145e0fb46368dbb01ae2fe47638fdf04e610b47228a531ffe360c5f78a5513aa186c3b582af04e20d144318b0508663e1c6b9881b0cdd38be3fc8a4e81af035c64e8c9f154e3be26ddd00f145e129c1f68c6d089233ec6628cb915a135b68008fd28f831f045294b8f98da18dc6b648979dda18da3e0c7c1141e225c5c74ad195a23f426dccbcb198a36965558c55200d134e80084d2996736ec6594cb59b7632d258acdbb1629317e6dc8cb495f3317c57c4cf598be3692511ca2315f133c65118da489d333c42744cdd99e2) (ReplayFast.packedGroup 6 0x14f22fdca4d0192195473b8877125e2a021afc35f1c9d0e1e1c38a5087b729443e38ef917ca33bc5fd43878bb2294a064ca5115e20e1c5288af1145e295432a83db02be059432a800f00220094013802914b601bc06487f914990f6e5238773041e2f243a58a4f0dbe3a5a1c3ca5310d236ba10ec5fb1a9217f429d40c98192244452a8a51145e2bc452788d11791064e52a847106a2100c4bc88f2819329540648acd128503266ea8a5118da11247e98cc5190233ec0c984970f121dfc3c1874717f6293c6688c551b723be477f835515f21dec3fb8a5514a228bc5e48de71baa0d44238887b149230645fd8e0914a239ec5788a2d145628bc725863719f631b45308fa9125e27a46c487db17ca3084757890d1b1a33d47788def164e357c10e80ed019212ac1768a150d92299c3218ad7139e18741c3421d9d4a34dc7008d6919fa148c7278d531bfa293465c8deb03fa0f6a0c9ca5506a229445178af108e228b45158193179221ec1718c1f1b12229c5ef890d043a27c446c86c915ae1874720494394a22bc451788d11792293c3fc8a4c91a321ec6c448a198aa1f8c3fc8cba90bf29d477843db9eea376a1aac6371dda1c0a171cfdd0dbe2cec5264193949e1fe4526406f9c1239ec0c98dd519f6057c636844902ca3f4c6628637190201bc5f287c71dda397c77f800b1556143c3818af90ef600ac0128a531d4a397452b8a5b0caa379c4978a4714aa3244530847119f631b42248fd3198a18dc6408be50f8e3bb472f8eff0d8a0d447258a5105c6291c52a8c910fee29447ad8cf51b2e3634610840310be18343c4858f0a06270c1ee835485c73bc46f78b271abe2cbc1ed8e731cc633f46b48e01148e2954648835114a237dc6fc88db11c22ff4201885f05c61332381c63719f629343fc8cd1072b336438642e38c3a2b5a0c9c15f18da11240b28fd3198a18dc640806f17ca1f1c7768e5f00162aac67d8eff0a1e3a945288025005619541718e7b0bb238245288a2f148e29546c18c911446374c3bd8193195a29320c9cdd317ca291c31b8cfb18da29245fd8c21183227d46c58cf5142232cc0c942e382be0594037802500560b8c6368a5514ae290467d84491fa6331431b8c8117ca1f1c7768e5f1dfe360c6cb8e2914aa002c555850f1446291c6488dd30ef60e543fc8a4c882737bc5918e011abe35a438143959c12365c5388d830f8e3a946688cd9149a32e43868a7b1b16367c659884d1bb639ec55942e38bb22942037ca51082628bc2c1815f0ee6295c52d8a5502ca31b42248fd3190200940158655125e01bc4508dd5072a295c52a8de71cf629442c187731d4a1124662863719f61b7c57486a517f61e0c77c8a4f19a231546dc8eed17923bfc66c820f1c121c346c18c7b15f2362c52082e30ef633d46cb8df717a2367c65943959fae1d2c5278e1f10f61e0c63d85071aa2262a037c41314ae296c0158391072a294c5388dd314a2104c5168a2b145e160c0af87731d4a295c52d8a5518da11240b28fd3198a18dc67d8c8100561b7c57486a517f61dfc3c18ef919a231546dc8eed1dfe3364526870d15f21dec6f3806f140e3acc2018a571ba639ec5d58d971eb63bc47048bd080df294c52d8a510b06057c36f86a50f06293c52685350912125c3b98ae9149224544348a5506a219544a18659048e156453e8939087a2ff444388d11d4613ec4f1840f0bc62b94037872a872b2934529891510d22944517858314aa0d443fc8535149e12242b0824718f2294c48a85590ee6295424b875108062f4c57283951cf931e632e87ff184d2286528858306a221a445086df0d4a1e0c5278bc91d42083c63d48a18e963ea41758c7a872b0e547a144138caa352c52782c90dbe29442c18a5714aa0094015892f1142104c63d8c791a01104e2098a5298f321ec59e48a1925e31e2242c40311411206242848114c936ae3ee86c29a3f090c14d409f93aa2df45fe809f06fd094652b842304a11f7e73d8a410fbd0a961528a8e992f05440a98c7b052229541228b5d192d340e3eb81a499e329743ab4cad94a2163c50e4105820a293a009ca590026003c0ae8e0480e701cc6d54c9f94b210b45504c859b1633c2610ca47149230645f28bfb19f618dc6368a4d098a305e3fc8cd0980f3e6452a43fd86a20ff2580cd4111f91d4e3aa875311f92b966818e7d049232b44474add8ed61c02553c7c714f638f46cb8ebf0bf213b22f3c00f169604621c3c5e7070d29a631b84c493f3363450849c584f20594603498d945e23f24c5cacd120910c652c8c8f159210c2352c6a514a1262673589c51cd9261e7b988e71629064e0188192929b18dc53d48eb9de232cc473ce671b3d22466e988911ba9230e2018bd7155e2b344fc4353868a0d4c46146f78806239a1e8c2bd1ff907de0fb83d10ded239e15e88a1847e0a52424c7890c8e239a3efce5b17791d0e1518f3c8e37295430d8a0b13a635ca38bc71b0d321c5a39cc61d0c3629542388e408a17142c64e8c9f154e1f1a38acc2506bd064e6e98a531bb637c459381928e1b32e45268e1719ba29cc6688a7a8c2f314c39c87431092299a1d3cdfd074d13ce36a8c8289bf24bc5e344c1891e12244d143b394762e541bf8b551d710ebe29b803f16c90e9e6a9828286bf354c78c8dfc852f327461180d68507)) (q (ReplayFast.packedGroup 6 0x16e0ca891b0b06016c43c8d8880b7295c02d8a55032a160c7d488770b45043609e817b14ed01c6138820a80b7065452c858314a6295c34f876d0486100c3ed8fa9125e387c3c68a5b10f61b7c5278bef08e217ec3ce80b9050e09e4038805b1752189c3ae822b04de342c5aa810c8f1b29642c18fa90e8721ec5e4439599a20e520d9d0011d8613a40d98c6d12e61f5a39fcec31b723bfc67f473794aa283c3db8afa8ddf2d0437945a38a022b9a1fec78d1c79065652d81950b06309c0cb87ff163a1a4c34f876d0eb90656349819484df0d441fe8cdf1f4a0692115ca57143e1f6c497835107fa337c7d28f330dde2f1c137822a832b1db434f8195149e1b543ae42e39d8e3f82136ca55172a208a0cac5830d3e1db4497826d145e270c3af81950db634ac2d1426d85c624bc529858314ae1a7c3b6869b0d12140434989e909f60ad42838a2d14561b6c36e826d1a56391c5ae8e87120a12a462886fb0e6e2e2a2fec3510e85168e36e8e470ea50b8e67d8a57125e37545298a590b06360c72d869f0eda31b439c84491cf61cfc3fc86890a021a4c281879f19a219dc32e8ea517f627641b187ff10ee035c4c589051d8636e464b85ad0b463bfc1398be31822288c289877b0bfa295c4f487db06a211c412182e31e762f1a2feca551c9220ac2fe473f925e28bc4e1875f032a192c36e8d2b1c8e26321f5c73f07d52b962748a731eed208e5aa8b908f3f1a2464544e99dda13a239bc7370f3d0d0e1a18ea88c3f208c30f4ab39b6a32d2548c76308f22eea51cc0a90eb51e9646987a4944b32e43f14a119b1623ca034ca49149e022c034879693ff27fc5a84a0796da28e206fcc4b01bd27fe4798dda93e723ac4b98cd889d3334466c878d09d1278e121847100e1273e529832700f20a6a42fcf5b10bd25fe6fb831f1bf123ae31b870c8fbf33443ef46cf9b162362253ccd1149e360c71484a711d61b3c3868d8a92873bb431b48f39b0636b431b8a7a909b294c121830917ae363c0388d38872b3bb41ca474382ae341a2fecd971baa38246c18cb9198633643a18d8b11b2367c2fe884d14f618da0d1ca5717ba3ce20cfc1a3033d236667a88ea8fbf32e45da87428faf334466c84e90c6e1e3665c8a7a8e8f2d0451447438e1a18da2fecdd513fd17ee5f782870535164652c835d0f19148e52c8351180114762128dfa8993010c1b18fce86a729541218e0f06a510d61ab8e5886b70d6c46043db8f0a3d0a0cfc19f0ad90cf62b58e5886232e3456483f68613294c121847106210a6e529824308e20c22111cbfb01ae32e46618cd9149a29242648f3f01ee07f20edcbfb1492360c77888eb0bf2076a0f3ca49011603ac3cb414b94a6088c0f3410d94aa0d641c640c9949e08447c8406f829e05444f9402d86a20d747718a548057296c5268a5100de195465687f9149e2954064840306a200a4013802500560e4414d847119222abc63d89791c72052c5238acd021a127c2c18ead005a1ffc57e429b82be059463684491fa633144508c8100162aac67d8eff0a1e03246c18a230caa01bc1ed83551b1633d44c38a4d195a392c1c88a531ba623ac704833d184228440188ddb1be22c9c6af8e7b05350cf652885831d5a21c4549414b992231ec5e4887b148e2b3454841119d7e38c475a8e1881bf2d9c512406f82be059452687f919a2294465c8c6d08923f4c66288a11902002c5558cfb1dfe143c0648d8314462954201806f14b60d447258637004a00ac1c88a2f15e22f4c73d8ea5084e037c63d8b6514a6374c3bd8de714e22c5c1548d97022238a45fd8ef906aa29ec6c58dad11d6376c6f78deb1c0237f4286851d19fa148c7278e091aa50446528876b0f122ba4281865d0dba370206fca510056296c0648af102be0594526806f0052009c01283910caa037c528802b14b629541a880c908062f4c2138af1149a1dac037802507221e24574865d0dba140c3ff89371b820aa45578a5310e230ca06fc0df092e197443b8acd0ffe24bc48240df94a229541a8840317a6109c5788a4d0ff233445278cb918da11247e98cc5114232040058aab19f63bfc2878d831446392c31b839117f63be41aa8a7b1b1633d44c3811108f211c45298dd311d6037c6e98a531b06362c65c8a4d0ff2334431b8c6d17f63be453d8acd14a23a9473d8a2f149e1dac67d87511bce21a45388def0cb22d6c58b8e010a1a38246b48cfd0a46393c6a98dfd1bd6376c6d68d970fbe361c16340df8cba21c425a8acd1b4e1ffc3eb838701be24f441241119d4a29541a8840317a628bc7048d831b1639ec52a840306a2392c6f3811117560e5c6cb8e391b3e294c6e98cb3109a29c46f7833c8223379c6c18d8b1c96295472d843514aa100c1a88aaf12f238e4086802d0296044221aca531ba629c44758b171bde357c7008d6919fa30ac5de8d531cd639b46fe83d3137a37ac5b38ddb1c7a343a1c3c56f0ccd0cf65918ddb12fd044608a802d0e86044419b833d086900b62c8802c853738247258a551bce29c46f58e011bfa35a46a98cfd1c9e3a945e641938ade229a064c15f0caa03240378a5b14aa0d445288029004e00940158011001e0e1c2388a4d0ff22b746568a4f149217ec2c18a4703260c9c1c34193880625e41218e39053604342b18dff01c6064c49e87f70fb6) (q (ReplayFast.packedGroup 6 0xa0c6a98dfd1b6e37dc6fc8c3f0ed2238470a86371c622e9a136c44900ea35046ea8cfb1cf63a944158d831ffe3824724826d0ed62ba2136cbfb108a035c6628c551dfe288c3bd81de82173504658858f04ea328443c810b173907463b58ae91491042e2218a53064e2b24201829b08e22f5c1218b19005e116c2a0830703a2146c085867a83bf33446ea8d971b0632e43ef8d8b0d9e27fa0e3c76b1bc21d6a0a5ccb10b1e071c65040758c361f6c4978a5b00ea1644458814b0dbe1b6c36e86d51c8e293c7eb85b914a621d4522864f104a2c7425b8c271226135c516878d10620c544c0898f132223142de81df0add052e52d80750b221dac3ed892f0172052c34f89e91061077e30081de8297296c2c8815b116205941ae842503d2186c3b587db125e200c4008cdf1f122ecc5e0814b0ed6186c5e081cb0fb624bc50788690da225044c18bdc8297294c0a58a4f143e18447238d2b0aa222ea0a5c54106ba072c582826c80eb1f6c4978c5f00ea1b6c36e8e4713d220c203ac71b08aa317c3ed892f0c5a115462f87db125e2154507840d02b6317c30d87db125e296c401880119aa2fbc5c6843506da20cc0a58ec7042201d20a5ca4510d2283c206861b0ed624bc524858f0702131c7a484cb0ba61e04103824519323d4c6d088570296370a42ac9e9106118b6529862d13d220c238dc787149d122e524858f091518b6206804302b6317c3ed892f14b6200c66a8bef171a10d45578c9905c620cc42887d110aa0914524871b0b1e268c69f84cb0a9e3d24723445598be1f6c49784550db61b7472389e9106111564978da318be1f6c49784550fb624bc3168a5b10062fbc3ff8adf1d8e186c3b58211165a296c56f82e310062ecc4ec86470c361dac33a86870eb92cb65298a0f00ea2ecc4ec8c2a8c5b293c50f86111c8e34ac2a888ba88ab27a441840758ffe1dac1ab88630742391c5b4860b0c5a05141b488631696023403d81e308aa01d256fca4915be1b7436d8e470fb624bc62245d394920c3c4a385490ba5268e5248781165a0d0c4d14adf9492163c3b58f7c8e87160c7dc85d91f5228bc3a18a52954f295c02d8c6a86b70d6c52a48e79b2e2fec52488e7154d17e62fc85128bef291c48a8ade843b3a0c2fb821c9633090c75842238bfe088a41bc833163220da1d9cbc1076531c61ff841f07f129ce3e8837e8faf3ddc53987d68c9b193468e40fd9a3603f459a4c5f80b61e32628c00b155632e42614c3d86d6179a61cc76b1a8230f440187ff1002163c58e875b1942323c296840313fa2952615c117172a2da45ae871898232da43ae4c018daa30024a6c94d1c7930063c28f7897a328bc73848459636160c70d4545908e21143718e78881728ac2a2432b88160caa5e6cc4b1dcd17ee2fd878c977b09c4193856b1e960d125ddc5f909892db61b78b691a392d6e70b894f01ee2d662ff81fc96a3160c6508b6910023472473cebf09f238c4625411b868a218c08d81188383070429b48d598be239c65a45ff982217fc60745438a8611d2209c9c11312299a1b3caf916121dec209413586ce04d21fece9907f901be5238535122a01bc46a4b099b2e3d6c3cd45ed8bda385256dc363155d00c66c68d9f00610a9e7b782a689f3339c27c8ce48047008c0108e1882c305640b08f088b9f06240c58f088037006400d8e188b8f173c2e38b588f373bc47b786ce8f1b04a452d473f84ee3e22393cb090a1504a63b581290dbe191c34f875c867b2964763886306791a6e27e84c68a8b24643cd45298a8a14a429243d994f603d44a743d79ad23a9476843c1830e05643f2437588662d2a12ccce3056904a627d812883bf1cd432241298d3604a452285a30dba0f02094ce7b14b21a6c3938d8317ca129452b8e5d0b2207a4212835d00a2056c0b28d9718da33ec28587f9149e12240a1878d10d2181c2518d2d1ba61f740948a59149e050c2c88d091f0202fc2dc412994922b6c75285b908ca38246f381df017e0dd40948a71187227241a282591c92017c12d873f153a0f6416b80a107ad28fe3ed8c708d3728fc52c8a53148e1f6c5a88fd70a0629241718fdd0d461a6c6df4b51949e1fe257ec94f07292ade0218327048611dc55b8e68947f296452b859103d2294c3c687f9149d1e363b581650a820d7478d869f01711c9e52c85d90e4e1dac4ea861b0f3d1c9e523872714a614143c6836906d6140c52482711a1a28fc4314ae78ed61a7c349875c8f1b1e3452b87db14a63f7457384270d3636fa573c15b07e11c9e527878d0f0d1c5e52786d50a961c9c38b4a7798e612aa4c6c86917fd1e363c689d50c361dac3cf478d8f1a29623cec5931b751e360ad85908b6305840c585b084273d0c10941978d3e016c2c181970daa065239ec86918fd065e527858300b61a7c0cb869f00b6122452c835d0b061db422986df0d26141a0cbca53184e065c3ff8b1d03291c3671e8d0e8c4f1cf430a86f28bf717ec36e86db052e160c7238c268bf7016c2c1869f03290a5e14b858314a6016c34f876d14b23f5c36f86930a0d0a5e52786d50b06016c34f819596b2164202dc1950bb2016a0f9c1f3043d0a1e798870c84df0f146ed426199120a5a116ca4f143e189a115c22d04c105ee213842d1075016e0ca869f0eda160c02d8a2f1ff2065c3fd8b1d0ebd) (ReplayFast.packedGroup 6 0x350424e849b07c20fbc0ce80a10dbe3a145a580b9116632c42c98001015a1a1c34f86990d42079c1b78a3d04122a8c4198951172a2ee2050c92f0fba0844244814306ba34245458f431f0202840a38001017e02b41b880c5147a0b5416c82d1064e1b0c5328a53100207d447b41279162295c1ae84250c0e1dac09486df169602e439f8148815f1fe452b8591093612746a080af0dbe073c0e6856b0c8e29b43438209024b276428e40af94ae10941ae8489028634b4251821115163d0c68480a1028e191c1b8804d007e015c0d486b9024a06e41048a6513b20c94147851d015e0de42b584190e9a096c0968126836f118c23c8962832f1c443878a5706ba109430387dd199e072a0a4c687041104fe4588ec7027e3504656413f916204fc2c78163125e295c1ae84250c0e1f7425182110286186c3b580bb1f1208245e081290dbe073c74f8b4b0b8e02e43598c5d14562f4c05f85cd160a2e544b18a13049a20e4419837f11f60c8c15689c90f4a1fca094c1430b7234240a4407994b601e4527800d14ae0d7452484250252294c61c85910336292403c876b0b1e003452b8f7d1f2e1b7c55e413f8b1e1e3c51682b48177295c244835d017615ac5a5856482530034323876b1492295c0948a57084a0d7424481430ed629240b281630a8204fc52b83ef0176166209fc13f07c23c6c574413f9492295c212835d0ed62f4c2ab41298b2235042ab4079949224cc2458c0100eb065c094400d94b601d449f807500f2003409f87f9149d04fe52d805114a6349c1388f810ff20742006ca5b00ea24fc03c807500a20034524893314b6122c6008297025100365278a490c8e296c139800d0f863504656400d94b60d740288a530912050c69383270c361dac2c7800d04e610b40b281630aba3e045a5854117b6273c04a849d09360f844e1846b18ee125c3c0878f1e8631640e08293147a00fc0228fe5048a0dc462789d3139a06dc0f880a11656111c65f407980ea296c49f8075027e071c0e886d50ed601e46a08d4680f301d40e88a1f1d8e014452983270c361dac139842d14b60fc45e787a71fbe0d5c17188630e2e01e40ef89ad0c8e353a0efca9112e107463238a5b085a01445298a4f05c609cc3d18d4107ee27641388ec70c361dac33a84ef0d0e1ae415a8e3719c604f41db41c7838e1fe20e5cec714a615041718705160a258a0e3c13f1d8e01d40288a5314b6058c2a088b1064e186c3b58273149e0b8c1388f81046e2d3c0e3805114a60c9c52d8a4f04e23e0411b800111621dac6a083e1154a313c277868704b1071e139842d1f123f941508ab8827f29243b58c8d0fb604fc52489330c361dac03a8273085a296c51785fb07e22f3c1ab8647116a35bc33a8bc10a921a04016413f949222c46568a4907021f6c2ae8a4f1162163c499876b00ea09cc2168a2f1456317c0cd88b51efa27a40cc8ef7011e1b7c0f18713091e0d5c08b86811411045e57782088217200c43040c38b1e27aa03ac92f14b601d46a08ac901861b7c36d86dd0daa391c527810b14a60c9c08b8143091204fc0e58a530c361f6c497858f18c60a0c6a2867910ee3a3c27f8b3d012a260441c8b5108f20b6c4b88975128a274c21c87c4827f29247638b7304e22a2c047808b1b461b5452786db0dba391c3b587db125e296c58e8d2b00021ee443587531f020d144c789950e9a20c404d868911ea060c55c41179bce24bc6d18e5b022e2fec80080751a82030c36d86dd02161b544158e7b1baa33447238cfb0fb624bc7528d831ffe382458e8d2b16ba2d7c3e48aed17ca32e4643818f0e4e31546618eff19b227a441881a51d0e25dc68a87e512ca385c7248366822f030c36d86dd1c8e1f6c4978c448217391c3278f82818701d46a084f30216294c06181cb14b601d46a08cb10c361dac08b80c3039601d430d876b1a8204fc325862b0c1504fe0da8a94822f1e741418a49022e21dc6958b690c56182a08bca4f04e23b1c5a98143064e10943ed892f022e192c30586211322265c26f411786de00043dc837b16963e041a2808f0116316409f886b0136263c4ca883111ea141455c81a90c8e1ae40c1410b80ea35046588a4502161dac08b410b86de030c0e5861b0c9618ac30540c38f0e296c03a8d411962071c1418bfb2002292476381d114a60c9c6ea879d16ba396c67d8ac91cf6186c3ed892f1b2e3a944158d831ffe38245278cd104e2030c0e88a5314b6293c03a8d411962071c1418a4904e23b1c72d8155079e2ef42b58c6d0215030e695836f14022bb447e8f5700021ee45f28f81068a2d2c64381191bce1c9c6628c551dfe288c3bd8cb9198633640ef8a491d8e2d2c5f2892f117e2b9c6368839081a046c0c080c283bf23ac25381df1b1637bc72488f3164e25bc28d8ddb13422c446f585971ad21da411883a685071e742c78c6310ee32820e8c075038e24bc6f080aa838f396c0e880751a821ffc3b581c7022e2da20e8c1d1143e184472385511bd9074640187ff03a23b1c5298a5b00ea35043b58a4f021631b45de83cf036a2a52136c3210919042e5298a5b149e33441938dd500ea33ec6a08e7b125e365c7528d831ffe3824224826d0806090c017810b17f6211406b8de7198a315477f8a230ef632e43ef8d8b0d9e23cc6f78ddb164e2c446f58d690462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c2448d2d0ac633ec10886c51cba392c09c863700ea01346368797108a07840ea828719a2339458489cb099638f46af8d8d165e3c0c2558ddb099e37ac24384d30ab517561938403048615ac45445d394aa11c439c8e411d8e3c9c80845cd8ff2293a2e1c4cb1bd6357c26985c28b8f035c61182548aa32cbc77885508b872cbc6b48ed887af2c5c5ea8d5f07ad16c6739857b8af614222d1cce104ad15962558d690aca14222bfcd31090d15ee49a84868aa312ac5ea8551099d159669984868aa3156c243454b9ad2376c7708e4b14aa135c3ba8935090e1424239c4730a8b2ccc26c86c51cb514866aa89351c9e1dd228ece4f09ad14566cb8b0d1ede288a27fcdfd0a2913ce3b88b3089b333f459844d799fa3992269cdf11c05132e6f78b2489632f2c555400b80162aaa255cea5166d122e7528ac0890f3a9455d4455802237fa168cd8705a100b61ab802c888f1dac8054311884e0c420b3c40302cd05260a48a548873278c529443581ae250a219c627149910663b585b0882b147452c414d829a384a1f2c14f12590f6e8028a50876f1e246f443a782a637021c0c15319d50de62bf864c8657126c19543758eba29421b3ce8d149d085e10b8a5686cb2b1c52c432389e62942190c2e3136d0c7632a8b7e862b217c58442e38a1625ca16ac40f0c790b4607281e7127a25b215dcbfb18da035c5f28b1b13e50ab631b89f485432b2c5f24297932e26643f0427d949203b402684aa84f715ec5b642599972330c6688cd914aa295c3628e5d1b0637545298e4b0fbe129c6c58def11e62c9c6ed8d5f162237ac5978d6919fa398c739893508e6133c39885210e46393c6a98db71bfa37e446d88e106362d9c31b8e15174d09562698c9c80e7125c1ed406780e62e1c0638067153909363bd8b2283bf295c1b28432835f105468f40df8796271c61280de830b2b5c5e08f5882931efc4e385da824f2f045ca8a3b06fd02762e186a3107501d60ad8211035d014e0798948801b2964006805300ea0274093893f14b504965d8900c821b10b40ab8a8d0169027653188290fee1e742d14075813a00340298a6309de338c52d812702b6102c5168a2f00ea20a44768125029224cc3c4810d116a17542a787e91706077c1ab88b7030a2ffa0efc12700a6296c04e810d001a298c2778ce300ea052449988b50a9e28bc0598a530fd21e2443e815b1052049464f8e0d1fba1f6c3da8ecf0b7d0616402881d0ec504360a4800d00a601d4414809d14c613bc6718a5b024e043402a836906d6218c03883a10166294a0a4c00d00a601d4414809d14c613bc6718a5b024e292402a8059021a0da41b5886300e234341d08a53090e21a449e8f8c821b00340298075105210b4517809d14b6049c0ad81850fe207340864125945e0d743d584891c1a052204ec00d00a6298c2778ce314b6049c0ad8a4f0d7a19f46e586d50f06287c5bc836f0a9627ec26c82bb06fe2d543de87d31f660ad42838a2f0de21bb44ac88ed1ae5014e0298127127e296a029ca57084a049c006892f0bb21fdc52981250b1e02a457885951492296c1ae824d028612242518607042209c469687dd0d86211c2a286e303be1fdc4978a5706ba109430387dd0d86050c2448d2d14920844251815b08161a8434e868b13da171432d85bf07ba09541b88053013a1d341a28001163a29b20efc8310a0a077a126c12515e2293c36a8c82824b00343fb892f049a1e740928a5b04b2295c1ae84250c0e0ad43ee869f0d4218d212cc00d049a1fdc3ce812519ee293a126ca57024e056c5178fbf14b508c63c487f715e624bc52786bd0daa3f0c1098a17096217a431842138f222ea434e8a1a83bf079c12a41d18d5632820e5c92f120d071e2c780a91b0d06e65b486e11ac506de6588a9e832f14dc617807d063906160938a5902b610b479b827100a2294a0a4ca59145e014477a41479222263203aca5b145e01d209fc9c113120f9468d412994b210b40ad8c9f07f23f1c13d81850bcd049e006876b0c36049c094864715ae1ae4343813f0ed6186c74084ef14c62c740a3413f94b6191c52c805114a6052409f8cad149105263fc8a4e828f338c5c0413f94ae0d742198143085a09c47c08e36825b01640b2827d020504a60938a59001a1dac30d8e8113aa24bc3fb879d14b6301438086470f3e1ecc2728ad70c62295c3458189084a0d74418863f0fba0dbc3038628824f00343b5861b1d0227545788a2f0c8e1e7c56b868b0d0e049c0948a630cb904a652c805114a6296c52b811b149e1b540ca41278fee18fc32e411b94b6296452b835d1fae31241ba40a18d5e17ba006c00d14b101e652781431b99003652d800d14ae02841ae80791d8e10943fc8a4f02861224696811b04ee218208dca4f042212240a1815b084a0dec5a5808b011a084c08d8cae824b2de434986950c7d02be4ec83f6815b011414840a18142293c3fc40a1801a295c1ae8079084a050c050827300a210cc3238a5304e23e0471b86b9024a0822050c00d00f202bc497800d14ae0d7421286070fba122430d876b00f2058c05086d501721c3c3828711032e02b43ee8271199e294a056cf81017e02b46678a53036e0c9c227897d085d0286458892f001a295c212835d0912050c69686070fba128c03c82110c361dac763813f024e) (ReplayFast.packedGroup 6 0x15e5158a2f1f4a0362026c01f1ecd012e05489ea806f007c0108e94802f1dac529800d14aa296c2388a5906a200dc2c78017064e100c4bc8b190096013421682730862213465282e105be15047fa8b4b027a270c2288072809b003452a8a5314b200dc00b84031632012c52d87390ed601345178c8c809b296c5298a5506a2100c71c89330b1e2f242fe8d0719be21ec6a28163039a20945158bd107f2114c52b8427154e123c24687db07ca069426f82cb17ba153411589bf124637944928927045e0cfc248807f097a28a43aa8676809724cc2c78a5b06a21dac52786d50aba1e146008c6f07e206546b5842714ae200c3ed8e93034a151c11680570b12388200bc0371266163c00b8a2f150221e443b81b8802f013452c804b006e24cc2c78a5b001a29541a8876b14a62f2443d82e105be3e7c0948cc1145628b436680171006383461e8825049e1874486864715ae1b2434386890d161a0443e857917f9015e43c8877182101363fc8a4e80971fdc01b86e11266163c52d800d14aa29641a88a5308e2012c026887b1602015c36f8b1d049e1f546228a5680af00dc3b58ae8809b1d24141404b8b1e296c52a8a5308e2012c6a68a2b145a163c28182308097293c52d8c010f0a1b5452a835118262fac109403794b6003452a8a5906a2294c238804d085a02f4524804d00b2296452d800d14aa0d4452984710ed6015c1388211002e00dc04581c7151e24f4540887b10f221dc5548b6903a21a7c4e1403780fa003452a8a530ed6296c52c8a49009a015c1388017085a01d41a8847101261b6c36e87e9006e21ec16f8647021a027435c8e37026e04f40e58541151a34344868919025a012c7ce892f008a0dc40048641000a090436486e50dd218242038a1511ba26ea01bc0930dba1b6c36f807d001a2954529876b14b62964524804d00ae09c400b807506a211c455480990b76126c24784830c8e00dc0008ce303a21a7c2574037801a29541a8810d0c8e1b7436d8a4904220164216876b006e04f43d68c3c806f292454683451a1a3e741fb8391006e0ffc69587d914ed02f6193897904e6213417082df1f02290a049c07d001a2954529876b14b62964524804d00ae09c400b842d06a2191c54a8a6d0d0e043456b861d0c1e338c0008c3d151a024c1a2409d85be09c42168ad70c3a30f42a08a8d01273e7409680450ce101f652c86550ed6056c0068a5314aa296c524805704e23e0411d835108e205940b18d0707c20e1430e8ad7009a000400b807d0db61b74671868903a101f634380b8802f084402c842d06a21b34086801702c604f461e81a90c8e1812036c4d70eea24d42438473099d015e3fc8a4e809b292452c800d14aa294c52d8471125e024c108804d10f60b7c19382431d8e15045a5813d00ae01f4036826d060d015e5fd8a59001a29545298a5b08e224bc02683271492024c13882df03aa0d4c63680d7200232e40c787e319860d44201897904860fb46c18de700ae396c03a87db1b2e30647048dd51c96329470c8803161a02743bd88f5157200fc777858d0ed20c1c58b80bd1abe2f9458d8b2f06421f5c7148ef117aa35a47268e730916076426784871cf624d20ecca2f1cf615ea0eac04d125e21ec03a87db0fee2094409809c83770b8c381404d94b6294c49780750fb6003452a8a5906a211c402683270806090c4bc8309087222a42c68803007e2ae447a809c81cb0cdc07240c99a56137a026c7f70126003452a8a5314b611c452c8351155229241388057125e01d43ed876b064e1ce420182431c8225e41848e390872163408780ed009a03240ad816307de3e0409585a3169d032601f824308060d440dd8157013a211c40a8817019106ee2b583f71c6a211c0bd40c980c606ec33640938ff2293a035cc231f6d015e03a8a4914b6003452a8a5906a2294c23881df04e208440a18489012621ec16f83271f02015c7638b4a80af015c7c0848902860844212892f0fb61dac3fb809d104a203c40886470ff220a434480c903d6141433881d9003a01aa02bc403048625e403680571405024e52d81df1492294c1388a59001a29541a8842500ea11c4554809314aa3e041f783e103a9015e01f8057157101b6529807d00da0c1a0f0c487099d077e3fc8a4e8127296c52a835114a611c42018e41139e38e41fb83990ad6024c2dd41d5847628d45a240758c8e01d209cc4ab0af5029e243850880eb295c52d800d14aa296452984710b9a01d40ef87f90c1a29240458985014e0dea03ac00d14aa295c52c842514b60d442e684a3077a0eec5298cfb149209c43628e5d17f6400460c8e0908e237547258d97125e01d443d82df064e379c7c0813914b2296c5248a5300ea21ec497800d0ed61fdc2e9882482730d4c1f6840318da2f4465c80d7031e1f8c77f85150ef639ec4f5858317ca2c6c19088eb1612132c6af8b2f0956133c24389351ce639346b48bd51bee30fc78c862304b101d652d8a4914a617341388a57001a295452c835108e22cf40e685d514b6003452a8bfb2002173452b8cb9031e292460c8a5914a60d4459e86df08e21d2462d8be50b8e28947da876b155222cc21286070422379c59487dd1c1237543fb8e7b00ea1a84168407587b614543bd8bfb149230642e38cc30dbe003452a8a57084a296c1a884a30776)) (q (ReplayFast.packedGroup 6 0x2765b3894c812f37dc6fc831b11b618dc5b3838881273afc518406b80d6142a041cec32011016658b8058810321ec59e407f913a122c05340679cba2ccc52b800d09563924033850880fb1c245e1407790d2137a03acf73130e29846ae40178956355400b40678d8a15fa02ccd5f062a2cbc5ea856480af360c508400d9bce39746f584d31ad23934599800d02710146189831914c900865298243064e065a00bcac50b61003672e8a571ce639d47358e6d17ea39841e6835e8007296c00189330b1e005c434800d145e2c043ff8801163a052a006c00d14aa29641a88cdf002e000c0288f130041012e30b884b18a500860068a5514b2100c1a88cdf002e000c010893310d2295c2128143138a181c3ee8c6301862fbc0f48097033602ea010c86900a2293c600835119be293c2ae85530f0a1b5449984030b22318c52b8a2d00ae2d5a001ca5b14b200840ad8093145e2924763807f002e003452a80810006200c3ff880111e2368458e81b707422d0a001c00d14aa296403f8a491d8e005c2ec802102ae010c040891701063824725805107da024c67d804b17f6400460c8869145e2a4c5f285c71d863bfc28a8bbd1ba61dec5388de7162e357c6688cb9198633646cb8d831c52000c4978e7b01563d5c2ca8067163a00041a2807900ee396c04e81590312233c68a848d1c2e04146c58b09026e367c70c8db500b1019e524892f002e21a40498a2f1eae003452a8a5900fe3b1c2ec802102ae010c04089170106244c7048e4b00a20fb467d804b17f6400460c8a9317ca171c7618eff0a2a2ef46e9877b14e2379c58b8d5f19a232e46618cd902b6365c6c18e290006100c3b583510fb639ec03387db091e123446688831102092421e8759178e195c4f289df165209947f8406780ce245c52a815706a21f6c53888691c9609dc2b58075011a01dc72d8105153a04dc70c8ef117aa35a40368e4d1c9e2ccc6aa84ab1bd6133c6ed84871b6a24d46cf8e731b160b1c5f38e1680cf019c05a831101ba05ec0d2807d11d20dc202ccddb0b860164735409d9c2a0b1c2a84083839e400c5a540818096292400b8869001a29540498a2f1526296402885d900fe3b1c010804302b6127424d800308061dac1a887db125e07e425d88250db6183c05488030216039c05a8311083e02745248ec714aa055c5de804302b61274201821106a2073c5a5844f08b62d0c54b88991ac22a646c880db04ae0604192825b04ba3adc041833b01ca020204ec09d14b2107c524807f0422000c3ed892f002e21a40068a55091e0a7c241827d011e31cc3cb8505034220dc0f68b41059e121204ec09d011602343338b43119e28f45dc883315cd02765248211153a078c0ff81a11d8900860068a551c12392c00b8a7114b201441f6809319f6012c5fd9001149230644348a2f15262f942e38ec31dfe14546cb85d91b0638a403f8cd10576362c4c38c6d163632e447988d51646357c0018ec708061dac10883510fb624bc73d8de717aa35a40368e4f1aaa37ac6ed8dd308e20c9c12182711c72133439c89790042374c3f5888911162ce40fc4021891a199c010889111261d6436f85bb03c604f42a0402194aa0d440fc8825079e200c2a0812b00e62fa40988021073a097c12b406d9c9601b452a409380fe29645248ec7001a29545f7827716960d4466f8403002e014400187db125e33340498c6d02b6055c7d283f118e20cf468680b88127003452a8e091c962964524807f0096379c00b8a7100a20fb460c8bfb125e21a41a88cdf104a24545f285c7163606cc28a8ec717de09dc5a5809d0ef62c5c6af85d91b2e39ec65c8092817320c4215808d0a0a03a407780f118e632dc101409d9ba61fac2468452812733441718cd91b06392c67d81bb094e362c5ea88f30a95012e00b804b10d228bc36a807f125e000c3ed809303f2287c3b587a917be220c440870b0df1024e325809318c1012e00b800314b2003452a840306a2012a03fc07f0ed6293c36a8d46809721a43ed892f0f5201443b58a1f0daa337c41289131106220420c84df13ca277c7d2804b0b7901fe52c800d14aa100c00b8003149e21a44978351145e337c4128a2f00a21dac50f86d50fb624bc43487a9119a220c440841909be277c7d285a100971df405c400394b6003452a8a57002e292404e807910d229644978349080602f403f84250c0e1f74244814304221dac02586df0db63e4c62c887303f2199c00188811106232c467843306fd012e00b886914b224bc52b800d14aa0d242ec84031492027403c80bd00fe109430387dd1d8e012c06c800d14aa295c524807901ae29641a484250c0e1f7425183bb0422100c00b8edf01720fbc7c0819d0d3e1a8411c81e7106e23d451e40d9882a200c13b80751049035e0f48c5c817b10945178bd303d215aa04ec07f001a295452c801714ae0d24212892f10d2296c30387dd012e1b543b58d46812f1b545788a2f032a024e3878711117501fe03f876b149e1b546a3404b925e296400b8869015209d4025407f949e296c36a8a5715e228bc3c1819480fb084452a83e3026e137c1c3848f03c6079404b8b4b013608e41c1407580f22d2c1bd83450cce04644408883024101ce52a8471194901662658d5f1bd6134c6b48e4d1666170c2558e6d099e26fc2438f190a41) (ReplayFast.packedGroup 6 0x10dc1838c2d1c1202e43e381db059625846c18eff1b16379c6ea8a2319ea261c46c83d71cd639b44e38d15017d00366f38265149e296c03a8a5714b20d7414f824f148e2944526876d0dbe25846ea8cfb001a365c21b81cd039e15ac18f8bfb19a232e45f18b8f1986336418986370b06191c28380111902015c6ed81d918da1f1c6c184a5031e09540d98eff0a1e14543bd8e7b1cba38240338deb0062044408c801680b3296452a8d6b0056341a008c4250d0e045a006cbe3094a09945278a5b00ea295c52c835d053e093c65c818f14a21b7c0e681cf0ad6291c526876d063e2fec31b8255036633ec77f850f0a2a25846ea877b1b2e12246688e7b1cba10345108aa10642320405e801105be2d3c6618d071552119c6f3839305963924237852f1cd60c547048059001a18e4085429f949a29445238d410b06386c36e86db1c6609d669581d484cb1fe4526423f96ea3eea0eac92f1c8e23f2018c63714f6037a006c1d51bce39745f18a471abe00346ed80311c7a29ec11f894e84c72dd460e425786ce0ed2111ce6103be393a07fc29f148d01fe72e8e511cc239d407f807e8427294c523891510d2160c0d386c683d335040ff407594a201d45298a4702f61ffc1328a4c83b72f8c13a414394a6283c4388e06817f2c8c6af800d1bb618dc53d870c80f31ddc48a831080eb01d4528405798da32e46688be30f8e088c02b4075949a295c52d81db00f2293c5298a470eda14d403a81cd14b2056c2b58bef067e295203aca4714a614d43b68a4f03b6295c0a18a5b00f2122452c815b06ba33b42b081e90b2231747c08a55017e186c7b286f480b333446618cd90172365c5278be3094a36e477f82570a2a01d402c41db948e294c1668a4d0a6a1db45f180bd190202e46288d9714e2296c52b8a4f091233446e98e5d14b239ec0ad835d042631b431b86470f8e13a428785150ef638240bd85d90b0621a448a87610bee38cc40187ff1b0635c45498b1d1c5228ac5168263067e22e40ed8a551c961b146f383d684c7294c48a88690c8e14d43b6856108ca32ac2ac83111e2a0a643318a5506621bfa109ca57148e0b34529815b1cf629345f180bd190202e46288d9714e2374c72e82630dbe3ed467d8cb90a1e1454661831f0ef62fec16583151c1221a432c8a0f14aa392c362821284c729642068a5714b60d745238a5302b6293429a876d149e12242d7856102f617645498583122a17dc2648cab100620043ff8a2b145a2f4c0d382470cca19ac32f88cd163a109c2b782950cba1bfc39a82631726269444342cd86be0cec3238a470ee6295c52c8a4104e6295461682cd14990d7e5298869148e294c6a08a92859b296c5298a470a6a0cfc52b8a591756315c20783630966294c2b78a5714b60d745078a470f8214d452784891b2616bc44d8ae117460914166837e867f1b7c4fe433d8f6e3ab219dca5b14ae3f646a08a53148e21a45494337948e247c30f42cb99a233641658a4e84f7391c13d43318f82294c29a876d0412313c4ec89cd06c631f4167432194b210345ba8364863f291c2ba87890d490c6631b84c4862f291c2c08e3a86272f8c636850b094a3b0c77f8d831c523bc42fc84a68223365c262811101c906ae3bb81aa8623294c29a84b31d4615c2183ca470eee186c40384371a6e1f941618b7d1d56276456d42cf9c16226a12aca4f17c61294761825501ee0a1a165c63704ad0b1e6688a4f1d320dc41ec8e3c857b0cc453c425599a22f8c2528a471d8633cc5ac8254854f2d6471e429f89b62e6214cc6b30d6e238a06fce6b1cda2fd406f42878b8e02f2141cd7b1f7506ae35a84e1035501d66cb80748503291c3bb84e7123607aa13fca2f1f71092e125899c84fb38c470b42758f8e10d2136c6551ed509965288f6b0afa2de2033c1d903aa35a428f8e5d03be2b14033425f9c7a32e40a5425d80b62e22111cbfb19a22f8c3e38cb914f6293c52382230a7d096e29a8e9a826f2fec5248637026d096677886cf0046173c35f839484af2f8c5238b5b050d09266aa8a1903bd090652786471e0908fe07a8119166a0f5a108ca530b7a0842118c2870c6d08be50f862f0f061c82116c9e90fb63a1c31283571fba2822109cde707ad08465068a7c840711ac24185ba83ff29443c1880c83d7291c295866883cb2cfc12741e381b639220efca311d79076679184d283ab379c26541d18d62184a0e5ca491266175a0e1c4271d0d005e6b48b230a3e2cbc00b41bb93b22eca0dcca5904e62fba0dbc73314b101b66a08e4b1cf601b47048e54835306a452c41b3831e12c20d7c40304e608fc15e829880830b0c02041a9884637ca0cecc6904fe06720d0c5490dad067652b87d305023a720a5cc810295010602081ae83370e7c1d1838a832f008c797417b8b06309a0adca2f08fd055e6cb8eff1c521e6c7788e1709f2312a0a5cc6d0c6e38ba09ec0311bb504e67d3836e826f03dc2b4413189821182096cbfb025315d43c485490bbe24ea090cdf705ca03a208cc0f70bfe34da086c1c30ad9042e6fb8df9062e0c7c7e640e98fca34dc5b18b7c81cb365c15384ec81bb1364599882b1cb9036e3628d5a81b314041bc40d79aaa26fc1ea8bcc818735544da8c3f1dd6289a05ec4a51fa502ee0218d588173332462a40759eb601d205ac2c31c69))) (q (q (ReplayFast.packedGroup 6 0xfe01f82d9051d120652a876b0c8e061c24044618c8e1e2452e8a550c361dac4348ebb09022ad4230837e8903062c61483890aa20d5c3e5424b8c4a092a22ac6470f1233c220dc89b1ee20462101c20314b510065298869141e186c3bb855c87fb115452c43af94b2100420d83fa875b090c63d8ab9100614f21a5ca490b1e14421a3cc4307f903be52b8489069634ec1d7806481ab03c407780d518e61204199420594ae0eb4102813b1561014619387ed0c723c2c74c8d2f18e601441a345799266140c4f487db1c8e20f22bac8d30fe5039631b8c6d19020de407284f9143515b64e686b70ce515a62d4859b120901f603e8bb68acb1f3c6064561891a207c32042838506296228cc8c10ad50f0e7358e6d0786346c1e48d050a3114fe214841d0fda14fa2aeca53122a201c363455b93aa3d7a2aac06709a5154e3de8c068aa3191c3c48a5d09de2d545fe87370d36157a2a6c37f17fa20622a5c5330b0a15c220bc41706dd0d6652a8471194a3fcc1ac41ad8d6a06b2027ce311d32158c02742c38ac60b0a2a4c24510c9151e6688c8118da128c77c88ea832f3b942e7819681db03b402742c3809e0dc2156c0df0559013e01f82c3009d0f0624382cf158a35541e080c280f3294c43480788a7f18e47188eb51a0a042a292ca4917f630644ee4521890e0b3c188882b1cba2fca28ac505106913a60eb8e5a85ab295432387e51e32139435a89d10ce20eec16a41518ad2054475f85cf1a29019669d806489cf387474a40eb81da03ac37e44db817a32044a784da888f139422344e197f635b4640844b09b718dc76e40b390da02ca26bca5908463cda269cd2b0a522c7a265c067163d0e6655983990365130672b8310895735a45ea81d9012e0f12253cee507320f12251cd6d190231b431b8ef91db912465388dde87a7355404b8ebe813b39ac73683d3137a0272246c8211012241a129c2530415122e31289af0d62196a025cce519ce1f6c72389e9009638aa064c7db07f23cec064448594b209cc52383dd0a5e14dc461448386a211c43a583d910f63cec26f447f9b2e23ac5fb802288e7288c31b84e8821b24bc00687db148e0694086852b1c8d11960068a470f6e228a230c36d1fb911561a88d6a87cb233c08c428384e6108c14143e19b2e3d6c1f241378c6e04da07fca47122a03fa011c13d1dca008c2e7809c86f3360c1f0411199a2293c534811106f10b5e3b68d78826f2fec65c8a4d17c604dc52342d3997233445da8d97149e29340df8bf705a509f677f827c85a73b9416982d70b9e34bc0cbc13d1dca065c71e42299ba604f46f58228889f396c222cdeb09a635a428f8d5509e610f656282e2885737ac5978f5d085510ee65182ce886b121c28e82ce88673b4c10f427d961209f40ab41e1859e0782218cd5f1ad210c20f1c1e31c95002e005806b80d63322130c261199110c672684d9014d10ae72680a6884b312c42e435f97aa0764538835e861b063c0ec8deb1b0102862a480a08453374c114400992620022185ca53168e1504529824314fe10e429b41ed86160c340f6441f8b0614ac43c8524883313fc28e441594a6232c3ca41b197c6129405e8ec31dfe36e45118b9b1b05067e5f180bd19a2293c5238bb51c2e33747188a6b1cdd04360cf883303620432203c5f1098d0ffe5298a0f1d0e15c2153c2a7148d0fe64978da281ff160407f43e59b2e08b41178f6f17ed0dee6cb8ee906f50a9e50385b6833b3a9c0ce837e826f15a409b82a68633334418c837a87c3044431b43d98696093a1ebc2310d9e18dc1ca41a19492177c0d043c593f209ba0f2ca7103c90ed61da8a52876f2f8c09e8bbb1dc90ed62b8856f195108a61148187018504f66cb813c87471cec4dc86448453374c5298d550452030e6cb80c2873f26cc322438990b62b6425a4313941e15542b0414d9c9a2ccc16584cf090e0b3c1888e6d17ea1c545f9400d949a291c0a6800d149229442ba8d4115ea2ec436e8a490aea0edc13a414d871229641898a4f001a292452b8fd70dbe05321ccc0230b9e3dea1c4ca51148e2934529800d149230dc40087ff163a0532171c2cf05c60782053c2cf05c6029a1c3cd69063e14221bdcab31ede06ca1bcc18f1ede06ba1afcdd51dc90cee12a8d5e855b28c472b428797fa33e41bf425b84b6291a12acde704a9076e2528287198a12c40ed8aeb1dfe288c11886cf05590c7e72682cf090d0c4e00685eb148d007e29f85691b1a1112007c01f001e1152035c4a500d602f2130cd6d20020982188ce750b650b8e739848a859f39cc2d942cd9b1a33d2165ce7b09550a7e73d885284cb3dcc2654255962a132a118c77b099508be7b98b16845b2c5458b421b9ee62c8a0f2cb151645076e1718e5e83873bb472f41b3878a32d20d7c3c51bb9063e6da8ddc82a310ec072405780ae08c20a6c31f14a1046e1168a56806f1b541174019803200da003c97f000d046658582ce822f079452d410b835e344a05fc4230385013600c804c80eb086c737406782a2053202bc287112d00c62878514802f3bfc56885148023191c48e890f14ce1b244e68208801b01d452b8a5b14b20d741328a4f053e093c0e681cf0ad6016452886df148e29343b6831f17f6191c65c8cfb19a239ec72e8be3001a046c5208fd9190202f47248c6d0cde) (ReplayFast.packedGroup 6 0xb8a025ca5101b228b45158003007e01cc529832704e6296c39c8bc9155202b472d8c6d08923f4c3fc8cd119722ed46c183ed19f6320466488a11dfe288c52a84ef105639243b586471baa38246f3826317f61e245748a5d0dba03a424a8d5f165e0b2c2848487059e39346b48bd50d9e012c70b40e99bee0bd4074426398da32042a38ef9034b37543678cd114a60f5c6af8b2f0596142424382cf0956393206cca51000600fc0398a5314b61ce45e480ad1cb6360c1f68cfb190231b42248fd31992228477f8a230ff21dac6ea8c8d17f6151c70486cf190a036467d8cc911423bfc3678e0918da29443b58c8d17f63be452a84ef1c921fe436e8de707ae357c17183c51842160c2ae40d994a21dac6468e490c8e0b2461083c513f2076412a850d05c502b652a8b050ed6191c0eb84b91e3612fc6d4820880e7294c193803f14b601cc52b835d0912108c1398a530486363c21c806480e701cc5b58a510006320452b835d084607bc1398dd519f61dac3fc8c8d14922fec138900101063bfc11f80a79b0629441f68a230ed62dac0018c8d17f61fe467d85470d9e321452880030ed62dac6468bfb19f61fe42a38e091b06320405386db0dba02b47248e5d1b0629440018c810b0630841e289f903b2095428682e2815b39247048e5d14a209d472380d918420f144fc833b05c5029e52880030ed62dac6468bfb19f61fe42a38e490c8e39746c18c81059230841e289f903b2095428682e280e7295c52d835d0912294c01f81ef04e60c9c528864717b62aa45e48a4b1eca1664131847908de295401c861b097208f43b5846713420824320837515d21ae42d28497149203b400783331a1a08141df8d66807f2964528803f15e2000c03983f916d6294c5e48a5509de34ac0568e470a521ffc58e8e091006296c1a58271183224bc3ed882b13d20fb46c18c8119f6191c3b587f915d22fec80080831dfe288c0538043019202142828db310b629ca053cd97190240040418eff1c5233445298bc91c9229546ea8c6d0a8e3be45fb8b0904aa357c0d28b05070232e45f2802301ca07640ef8d690a3a13cc05341a594b637541ab835d1d0e396c7848b2f1dca0b62056ca51007e296c529800300e60d2c13883f916d62f2452a84ef1a5624bc3ed882b1c9227a46cb8dd507da360c6408cfb1e2620c45fd8505200235b47048103019231b431b87f9010602b477c839519a23bfc23986df17ee2c247148fd704aa396c6af8cb9165e008c16c40ad925e294400180730fb61b0c1fc803f16d6294c5e48a5509de34ac578890505b627a44188a5b069609c45168a2b16761dfc34b872f1bca02b413b827910c62d32056c92f0fb629444f4883116761a0c30d876b0c8e294c19380ad125e1f6c52889e910622cec34b86830c361dac32386c307f213bc695890505b6069452d8a53048a08dc23b8529005a34d423386770ad2128425e40ad993202b216cc2cb03b20e1a081c7db1792295452d89e904ee09e44318b4b0b32324c08d8bc68193010c64c823716ea34d40818862815b082433b89d9015900fe52c8a5b14a201cc4f48a5305b2090c201835108e200fc36f86db0dba2cf42dd8e47091e032201fc2d914a60c9c52d8439139e0c2414d807308e20d442018243064e1f6c497803f14a213bc323876b0e7226843ad896f0b2611da01fc3590b1a200c01f86c285b32944039800314aa13bc16c86dd1c8e1b546688e09105639244f48d971baa360c6408cfb0fb624bc288834b07f234ac13a81a517f6306458e8b5d0ea61f24576874f1ada098468a8be5017213842258cb91dfe005c13e8e1700ea38a45fb8255094e357c0ec8d6909b220ac528800313d212d416587e5099e121c167851d1aaa379c6f543238ad6218c72188f485b329440018c8114a601cc52a851117f635b48008a5b069609c460c83f909de34ac49787db1c1220ac72489e91b2e37541f68d8319f6191c3b5832314da0b24041875b1472334424b8be51dfe164c67181b505a2112c16c8a231c5232545ae80010f721f2468183550a0a34545fb8cb904aa008c7378d5f03b238f46b484d90596133c24382cf1c9a147472d81df06f23afc6368e19193200ec2b5836196960d8223bc3f916ba2d7a039ca5900e62dac5298bc914a601cc5b58a571fae1b7c5ed8a4b0ad6294465c8e5d000633ec208876b0ff22ba45fd8e090447365c6c18c81098640040418eff1c5237546688d6d176a09f400b86371c92295463685471df22fdc23f8a7b04aa07646af8d691c9a03741658509090e0b3c18880df044501ce52c8a5b14ae294c1938a5106ba14f459e829b139e10e420186df039a15ac23b8c7b00e6307c0228739134225a4320453d9cba14f2288ca51195a1944329858f0f1214420f0cd691c9a053406e8a310596037c0f0457b8b06157671982748a7b294429e8789195a163c32986510a2114f65288647197229440018bfb1ada32042618cfb0fc6005c6f38e091c9237546c1832319a22ed413e82311abe0b8c23f844b17ca316c2c18e3308f5144613a86dd0ed61d7a23dc6db0dba09d2171cde71c9229540ec8deb1ad205360a68e4d1cd60374171441188223262061cd551bee37e404b88e10185104611b832085b3360c6cb8c81017a02e477f8e2919a2293c13e8ef10bda136a147c41108f5)) (q (ReplayFast.packedGroup 6 0x31c1a58007018e01345b58bc914aa291452884ef141e296c025840d008609c406c835706d20dac431856b1a1a0e4401d8eb1010a0dbc28282450a5a12b45cf876b163a27a449787db085e1f446d98bec81b301345b5804b018e001c3a483011932200c434892f0205013652880c713d2036452d80c70096001c528827101c210341938a510152160c6f0804d14aa0d64121835108e21462070c76b152a1b6c36e8f8281b329243c4858f0a062ec41d3865c818f296452b804b000e01cc5b58a51018e2924656864680e72f6c03940c794ae296c1ae848900960c9c0038a5104e201cc01a86df0db61b7404a8e47060a0c0464c856b07d20fbc0a081351a5a158c06284b6806b001c52b8a5b04e201cc1ae8489064e294401a827704f215ac1f483ef1696050409a80951a5a158c182876b018a2a5201aca5b000e295c1388073093a0d74244832b00860c9c5288c991252021411b830105ee0c0c5ba85bb0ed607345a58a951a1a00d42c18a37018e256c10080f1077e04ec1d881151f9a310424c40c58152160c063407394b60d745548a4b060215ac64c404b94b22944003807300962dac5e48a55148a13bc1fc8416809701cc6cb8d8319f6294400187f9190231b42248fd301723bfc71483ed1446191c0038cad14922fec60c854717ee296c0258a51000e01cc32384ef148a338c1fc8d6280972954725840317920d4458c8e391c12031472d8de714e2056c1f08be51abe0c640258a51000618dc6c18c8119f632e4088404b97aa35a402540c594b60d441218b3d073a2a5c5a5407394b201cc52a80c516d62f22062c07314aa100c58c8a570692090c52887f90ed6191c1938007195a292452d8b3d0e7212242388e3904e21b7c0e68b4b12f20dd4073856b0b92031424b839b09d5022e095812f02d101ce52c8a5714b6186c0038a0f1cba365c6c18cfb14a2000c3fc8c8118da11247e980b91dfe38a41f68a2319a21dac31b835d1972022c5b58af10e922f2478d82f9060a39247be80e712c22e546fb8a4917f62f94610872b0a8e239c1bd8e15166a2fdc10d818f00e5022e52b8cb91cba365c6c18cfb14a2000c3fc8c8118da11247e980b91dfe38a41f68a2319a21dac3238637000e32b45248bfb18323be42a38a7b17ee0e6412a808b01b62cf470486df067e0b244458be51bf2379c0888444811739246c18cfb1b2e294400187f9190231b42248fd301723bfc7148cd1197218dc3238cad17f63be453d854717ee0e641f68a2304aa292460c8007011638246af8e0919a2397452b8d971b06056c5f2811103b235a4726814d16660b2c2678487059e39ac7368bf5079a271c1e58c4b16ce1e82045cd8319f6365c52880030ff2320463684491fa602e477f8e2919a2295c52d8cb90c6e191c6568bfb1df229ec2a38bf707320fb45118255149230641ae861b000e283c72e876b1fae2aa478d8e9f05f20c1416480e7172a1cac2cb8be518423bf470a88e7022201ce0ec850d165e0b2c2848487059e39346f3830c800f001c52c404b9bd62dac222882b00d900fe7788ee504aa0764218400794a2294c193803f04e6296c3b5804b16d6127424d8ac9191a292413880070086103464c8055010a08dc1608b4b16ea080c05d8c73041a0804074808b07ee0a8c07040079b0629441f68cfb000632043b5804b16d632345fd87f92002020c77f8a2314a60c9c01f827300e6296c52482711c12002424d849d19a21ce432386371baa31b42a38ef90d9e0364121840318f6363c14d8439051e2a941e883591fca3bf42b6834712d2274c00383c51342093436f8b3d1bce113a06ccd8314a20fb467d800319021dac0258b6b191a2fec3fc900101063bfc5118a53064e00fc0398a5b14923064564849b093a375406c40e9881a219c0e081bc81b3294452a84ef1056392467d8c810ed632345fd87f92002020c77f8d830a8e1b3c6368ef91ada38241398de707ae357c06c86dd00e207641718deb1ad2136416584cf090e0b3c28e8e5b1c12355436e86df09de1dac323809513d203a46d38d990e9e09d206ccde714a22954277882b1c9233ec3b58c8d17f61fe480080831dfe360c3678c6d19a2191c31b8cb105922a546958be51842338c1e281d91bd635a426c82cb1972133c24382cf0a3a077c6aa87b909da2bdc4bf8639081101c652883c50af63082025ca5114a60c9c01f827300e6296c39c876b0c8e2f2452a84ef0096103464c8245046e03641ab836b00e229242c78ae90dba235a06cca5100062954277864714b63e845828d731b6234d433083a104e2117452487890b1e24cc52e86a909fa34ac5ae865d0fb2068a025ca5100e6000c5298bc90ff2296c1f68d83190233ec63684491fa633244508eff1446012c1ae8e5b05b22944529803f04e601cc52d804b06ba396c1ab8d8307da33ec0018c8118da11247e98cc911423bfc5118bc914aa13bc4158dd504e238244318391006634ac1ef8d23048a03645788cb903b61e243dc865c83b733ec5288003190231b42248fd31992228477f8a53179239243fc8bfb1bce098a06cc39114a2036436e8b5e81b333ec5288003190231b42248fd31992228477f87f90ed632345fd85470d9e3064724864705922f946108de703b60f1406c42d997f238246f38a51000633ec52a882b1c9232e413140d99abe) (q (ReplayFast.packedGroup 6 0x2b946c18cfb0a8e32141f68a2314ea29c401a8dd30d9e086c6af8a5510d2397405d8de7003502ee52889f915263082025ca5914ae012c5248a5b06ba1224029404b809610340218a5714b60d7401a800714a221a449780bb16d61d245258bdb1e363d8c2b5832117a60d940008427084203544cd846d0472172446f8a3d1b42044c3ee83930ed605c40b78175041a087c6d98f2d1d160e0c0fa810712c503567248a5514ae02ec52d835d009610345b58a4b17b615ac5e9842114a2000c64084891972130c1b280071ec63c6c2dc8a2d14562bc45388c190086397401a8dd307da360c67d876b0ff2014c59d833f02de05d430d896119a22fec24b877f088614cc4b18be509c235b44a78a5f198e09f423f8473065a0c946ef824d1c1235a42868e4d16660b2c2848487059e04fc07e8f6c818f21a4528858f195a2ec465e8651098d02ee003886914e2012c52b8a5b09120d746cb8e5d006a374c52883ed1b06000c6408cfb0ff2014c6688bfb1ada09844508eff144638a47048a9317ca112c270835504b22fdc12680bb0d8a32e423f8de7088902ee0038a711cba29547248d5f1bce006a04cca5b06ba2f6c69a407394a21dac323892f1eae28e4028c8010ffe2c7200dcbd51ad239340a68b331bd60b2c77284cf003605842438ecb059d012e52b8a5b09122944001835d00a62924025827704f216645b58e091006001c6c183ed19f6320463684490c6e3edc3fc80b91dfe288c6cb8e29006a374c5fd854716122fdc0f28e5d14e201440bd86c5184204f46f3844480a729443b586470f12163c7be89c31ec9012e528876b0c8e295c52d835d006a001c0298b6b15e228ac5168f1b1ec6141c7be877f17f6360c52883ed19f6000c6408c6d089218dc7db87f901723bfc5118d971c52374c6688cb9176a09f42a38bf703ca3be423f8c190ed6191c72e8a711bbe01cc7248e4b03c6100c4f7861b12c22e545f280e514623d7428f8b2f0596142424382cf00962b12039ca711cba295c286807310d229c465c8c6d1ba6186c4b08b9517ca0de45188f5d1c9a2ccc1658509090e0b3c7358e6d0826271c6a788c912162572039ca550d8a379c2154053800e360c52883ed19f6000c6408c6d089218dc7db87f901723bfc5118d971c5200d46e9876b191a2fec2a38b0917ee079466884a31df2306472e8a5714e221a402886c5197211fc6ef8e09152635a45f2851f06f22cbc5188d5508790146003886914e2360c52883ed19f6000c6408c6d089218dc7db87f901723bfc5118d971c5200d46e9876b191a2fec2a38b0917ee07946688e5d14ae29547248e091526357c5f28c210a4a04f46ef81e0809713fc6f38a26806b29640258a5104e600d40288ab70086021452a82c509de014c52480730dba15e2039c05314a229242c787891675014e025827300a2010c04282c1057e001c64c830305ee0c0411b832700aa296c138832b169635dc101849d017631cc0fd820d040203a2028c035009609cc0038a510006191c3b58a5b013229440018007006a1dac52d87390c8e09c40288b6b1792295450780530ea221a4063835706da218c1c88b1d0f6e0bf45cf88ef00e5031e003804b14a2000c01a876b00a61b7c43480510ea2296c39c8b6b1792031c1ae80ac818f295432385a7125e229c08d87db17ba232c2a6409994921e242c78ae913861b7c5e4809592661182029c00714a200d43b5805116d62f2452a8a0f145a2bc452d82710e72012c1398327167626843bf809506ae0da41b588631a1a00e401983df05220a4c12282c5040e2584464890b1256014c6b3409594a2001c01a876b00a22dac5e48a55141e296c39c89a10c8e012c13983270e920be4180847512c62e5444a872b02ce025451e8aa507c60b1462786b51155025629b8b9509262ff435c8005058501465288007006a296c138804b04e601441ab8ac310c63b0452a8391148a105a028ca5100a2025436e86db1f06001a04aca5100a21b7c1018a5b0132012c1388273064e025452880071bc200d204aca55009a090c5eb8bc9038e0afc24d820d081101ce5d6854c80a329440258007006a1dac52d827104e629b454a8497038e3784026c32714aa100c1ac4035809609cc0038a5114ae108c52d835d009a32646a1807306022dac04a8cad0dbe00d4524404d94ae296c1ae8a510c8e1dac0638a5b0e7229443b586470096001c3fc8a5706ba122421181ef04e60c9c0268b6b15e21d245e48f6315de3c6c5258599075e11ac23782f9060a0c0452a89631fca258459d8d0d1ace03543958ab9092e319c29b404d800e21a4528876b01b233ec52880031902295c52d8cb90096001c3fc8c6d0892020c77f8d830c8e32b45fd8547190a30641f68a2319a218dc1ae81ef1cba160c5f28c2113f206cc0f280e1093a126c704804d0dbe2cf404a8e49060a0c046af859708fa014427681af05c50136528858301521ce43b587f914ae0d74244842304e60c9c5368497038e03bc52a8a0f13fa268444a8597040a33a41df8dc71ace31dc5a5804c81c3012c52b8a5b0e7229443b5864706ba122421181ef04e6001c5e48f6315523c6c2cc8a55172a26844b182f906023ac47c485970e56284c2598bc11b36081206cca950db61b740ea40c794921e242c78ae913863c6a026cd9306e1012e52c8a510006) (ReplayFast.packedGroup 6 0x2b6434827314a2378425d80ad150a0aa46a140ad94a213bc4348de103aa12ec15a84ad150a125c04782ab054902ae528886d148a2de4528886d1266163c00184ef10d227a43ed8a451c8e140c2038c331241020e5118eff0f0e02e2029c04b000e294452a8a5b141e21a40118273006a0fb46c180030c8e1dac30d805314921e242c789331efa270c0418043081a01ec1ab836d0aa214cc1f2408394a2191c3b58a490f12163c4e18dd31c1202aa03dc6470f1229747d085a7096a2ad2029c08316d6008c025800714a2295452d8e091832186c3b580030c8e283c4348273006a374c1f68d830156010c206805500a60db44318725088601ec08c8751119e27c2029ca5114aa296c1398db11cb6379c0018647105639244348aa11f4202b45fd87891266014c0d68389091e2ad2056c40d0ff221a453882731ba629441f68d830006320467d8d6d01723bfc51184951abe2cbc1658509090e0b3c7268d6917aa1b3c1aa894f05520ac45f28a8516e102ae6f38a550c361fe45288a5b105639244348a71190233ec63684491fa602e477f8a23092a357c055835706ba0db472d8b2f0596142424382cf1c9a35a45ea86cf0a8e2fec75d8550815733ec6408c6d08923f4c05c8eff1bce294452d8a71015635a45ea86cf0a8e03545fd40ab94aa186c4158e4909b20b2c05685091cb60c7a041cde70046012c0038a5114aa296c7048e49006a374c0018c811b0621a43238cad17f630646b680e114e20fb467d87f92002020c77f8a23049a357c415827317aa35a426c82cb099e121c1678e4d1cb60d7421180a503ae186c3b58a0f154212e478d83b2814b2944323892f1bc2291405588011ac502365fd8c8119f6151c05d402380962944001834b14a2000c3fc8cd10ed624bc02587db07f2001c4348a711902023452d8351004632e42618b6b1ec62bc40528e4b1832100c4f480351ba6360c67d8de701aa2fec07490011ada2f4c0418bb5002e09f424a8bd50a1a38246b480991aaa37ac23f894f17ca14d448a8c27048e1ffc51e8b1d1b6624e2074c647125e1f6c5b589e9100609dc13c8c930b322f742b284df13e21d4412540d594a2191c497886913d21e242818053035a3aec7d840998a3a15141658509090e0b3c1888e6b1b0a2fca011ca51000632046c183ed006a374c025808d014a001c538886914b6031c5fd8d6d013209dc13c89e9147e38245498be5089624bc3ed8b4b2002365c67d87f901060d542398cd11dfe2fdc584824d01aa32e401140d59bbe35a47258d5f1bce37ac0368e230b722f7472d8799088902666cb8d8319f629440018c81000e296c04680c717f61fe480080831dfe38a41f68a2310d201cc06a8d6d009629c40528e4b13d200d46e98de7092a03a400087ff0c7e141401d8099093a126c0ad8e0917ca357c225825917aa35a403682d31bd503a66c18a5107da33ec0018c81000e296c04680c717f61fe480080831dfe288c53880351ba6379c24a8d971c52334443480730c8e03546b6892f00961f6c1fc80a51c962c746b18ce3059218ac7608be51a52112c31d835504b22fdc5ea850d01d2127424d8e091ad201b41698dea81d329443b58a5b06a233ec7b18aa915420ff4234846d02ea32e459c85390046237c704844e813329443b587db10d2296c1a889e91ec634d404c8c930e4a137c22186250c2a3a4437940d594a2000c6408007011a031c5fd8d6d2002029460c8d97009600d46e983ed1b0633ec63687f901063be42a38eff08e62fdc7148b0903ca031c5fd8cfb0ff2151c640900101063bfc584892f0fb60fe44348a711c96360c5288de717aa143407480010ffe03bc0ad8e0918420352077c92f13d21f6c41d876b0c8e00244348a5b06a23d8c1fe802b192616642b284df17ba27c45fe86250c2a12cc1258dd907460cd43a7890881d32fec67d87f90a8e320480080831dfe2c246f38bd519a22944323863718da392c6cb8b1d1ac60b246718be5184218ac760813d1a5237ac31d8f5d09b20b2c2678cb9090e05441678a27083103566b4813d1bd601b2052c04b000e021a046c00700962954043ca51148a13bc1fc84168097012c52c406594a2000c640844b149230645fd8cfb1972015a025ca5714b60d7424480e914ae296c244835d000e29c4025842304e629d472e80351ba629441f68d830006320467d8c1901aa09440528d3b0806191c3628a411486379c2b18bd3195a127465c8bfb098635b45128eff14461254073805502ba082c5a58d0d011a021c2dd8a8300ca042c10680ed064a071465b40d594a2000c640804b04e6295c52d835d084603542068bd31a8632b45fd82611ada2a8424d849d1f76010c0038a551c92382460c886914e2397401a8dd307da360c67d816f02ea228477f8a2301b203841268d5f165e0b2c2678487059e39346b48de717a903a6524805281cf2fec6b68e0910d229c46408cfb0ff203842a3844501763b92072c15b14a1038667d826111423bfc52886cf06aa253c5498be481b303b473583c31dfa0efc10681f281ab001c52a8a0f14ae296c1ae804b084609cc01a8a510c8e1dac30d80d516d628b45e98aef1e36315c1048109172a049c00a87bf1b9d03560258a5b1c1239245288003190231b422486371f6e33244508a5706ba12240298bfb1df2001c3fc8cd10946))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba45fd854709463be45848bf707ae040c5b58cd1149e001c5298de71c120b7c1708dd514b2360c67d8fd7039a2d2c65c856b007211fc64881d91bd639246b48d5f09b20b2c0118487059e030c28e41039cb6040c6108c2d0226392420183510486045458c8803020d045612183271fe631345a589551fba068a089ce5b190231b422486371f6e02e477f882b1bce32e4131408994aa392c1a98e4108060d441218b1918da18744bc8b4b068a18dc224809101123edc65c8cc901722ed400b81570462357c08a89e906961f6c0898b6b1fba0ff440184828227392c70484490c6e3edc66480b919f6005c6c18cd1176a055c1188d5f14b2295420183511c7214445fd8ef908fe07646f58d69022627a452c8a5508060d4471c8a4f09120e5c1de824f151637ec0368a3f0fca18943588da48227396c726854502260b2c7368023137e121c78c84c0822b29443b580030c8e320452b8e5d0d8a2cbc0898bfb0f12163c4e1824e8227112431b8fb7176a33ec77c847f03b235a472682cf053e121c011410994b23f5c19082791695041e5a58fdd0905040e6c1826f03b237ac6b4851f165e0b2c1e0802280af001c52980510fb6294400183f9069613bc527892f05be0c9c170887b14b2040c021840d16ea015c36f86dd163a075472387b90152160c3618c9915723ac4716832280af294432381031b2e360c67d8a5100063204529851117f635b405c8eff1c520fb45118051069630641fc89e9105613bc6688a4f125e379c7048dd514b2316c5f2844b1972015c12c83d71cde2fdc25381090b26338c0da810716ba340c72d8e870fca1112084ca510eb61daa083c40d0086001c3ed8a5100060d2c277892f05be0c9c170887b0152338c0da8e2d0f721b0c64c8ab91d6215ac1b088f48207360c52883ed19f6000c640800714a614445fd8d6d01723bfc511887b125e014427781f90fb600241fc89e9149e379c70482df064e0b846ea8d9714b231b42a386470ed61ce477c8b0917ee0f5c08186df0dba2c7423b81d51c8e2d743dc87b10b061d3c68186c313e2308425a82db17ba09bc3f28a1501de396c618853106ba3f5c35686c91416274c5c889711fca3ac414883ad068a0fbc28d410394a21dac32387db07f227a4277892f152a29b43b38593036a11dc64a8b5d0d861a5c34182db041227344e9895f00eb0d0c4d34051949e001c5298e0905be0b8452c8a51000633ec52b8e5d06ba01445b5824f19721b7c0e68b4b0ad600e42088c9104461dac5748bfa80a3001c497887b1b2e2944288810700ea160c70d805115d901d60038a5305c2296416f8b751b0633ec528800319022fec6b680b91dfe38a41f68a231492306472e8a5719a2293c6f38e091baa2f942258cb900ae09641eb807517ee129c0ec80ef1ad237dc28f82e505c6040c64c41079b0629441f68cfb000632040038a530a222fec6b680b91dfe288c72e892f1bce38241938dd510f6365c52c8c6d0a8e191c3b587391df22c245fb83d7020e1b6c36e81f91c8e07542ce8ce318421f5413786c303b203bc6b48df71bf230fc28f82e511b623841718bfd1772100c24941079b0629441f68cfb000632040038a530a222fec6b680b91dfe288c6ea8de718da3be41eb8d970a8e2fdc584876b0c8e296452b835d1cba382455f82df064e0b84164875b184209bc0ec8d690a3e03bc1718df71bf230fc201824316320b9c22083450b2e0dc4447811d071d040e1a7856a81fb29641b588a481e3355401a40ef9bbe35a428f801b03c61112074cdeb1ad201b201ac51d006901f64f48a4f0c5e1e0c36a871f00fa0026516800881ab147c562803589e600d205dcd5f016335a403dcb2f00a7393401ac2cb0069012e49788691049001e0038a4f0ff1001e0038a58806700ac0194035859e121c011c50916d6133a003ca510006001c025802304e621a40298403006a292452d835114a2163c3c486470ed63df452e82b51386169c5e98ebb01aa1d5a01ac0e900a6001c434802304e6012c52880030c8e1dac52d8351006a1e242c789331efa270c03d40359bce008c5288003000e012c70480351ba6360c1f68cfb19022fec1308d6d11423bfc5118a7110d230640588b6b01c2093405d8e4b1abe2f546b4806d1bd61fe466880e900a6100c13983d102b62f942258355078a03bc72d8e4d0a8a0b2c2678487059e32e404e40ef983229440018cfb035232e40b78e6f009e38f205dc007009602c45b580a48163360c52883ed19f6000c6408bfb04c235b44508eff1446008c003876b14b6382402983510ff2334431b80e91832100c4348a7104e600d46e98f631e9a2aa420e84290a7e11a42368cb918e62ed470b86cf049a02ec4a78be50a6a160c48a8247008e2e140588e8881d3014c201800710d2008c139804b14a2000c323876b14b60d4407487890b1e24cc7be8a5d195a270c2d38bd31d76035455a40e9804629440018007009638246c183ed19f6320463684490c6e3edc66488a11dfe288c3fc8cd110d229c453a80351ba62fec77c85470d9e093405d8b6b011a3b946ef8d690a3e03a45b580a481d301b46f38dea81ab109c0c588488177014c52d83510806001c538802304e600d46e98d8319f63d34554853f197229ec71e89f904de377c6b4851f0176392c04c8d551bce37aa05dc37d0561) (ReplayFast.packedGroup 6 0x33ec0018c8117f635b405c8eff144601445388d971c5200e45f2844b04b209347048d5f149230646688ddf1ad201fc65c8e6e8127355406a403994a2000c01c89e900a20fe40498503074e101a049ca51000600e41fc805114e224bc0698a2d14562bc45b58a59018629541a884031c961dac6cb8d8319f6320463684490c6e3edc05c8eff1c520fb4511802f1ba6293c003887b17f6151c5fb8b0903ca38246af8093122a309c7f487ff07fa3d3432e8b1d0056037c72d80e9165e0b2c0118487059e39346b48de717a9024e0288d8314a20fb467d8003190231b422486371f6e02e477f8a231b2e38a40178dd317f6151c5848bf703ca030c7258e091abe00e45388a55184209bc6ef809281d31dfc29a8e6b1cda3d1c10e853b137e221c4a48851109e0ed41bb8a9a81bf14d424483971cfa02dc1238b4b0625034e0288d8314a20fb467d8003190231b422486371f6e02e477f8a231b2e38a40178dd30c8e32b45fd854716122fdc0f280c31c96295401c8a7107f20324610826f1bbe143470480939ad2024c6c18a551c961b1426c82cb0046121c167851d1bce08a2049ce5b1c9a2ccc1658023090e0b3c1888e6b1cda2fcc4df83d51aaa312c04940c9925e29442c18ead0ffe34f2061c051010e00e652b803914aa1b147258e5d1b0629441f68cfb0006320463684490c6e3edc05c8eff14461dac0178dd319a2293c0288a7119722ed413e824d1c12357c59782cb0046121c1678e4d1ad2377c23f8ef90f8e2fec5f28ae910da30dc36d8e46811309345ea80ba80a72cbc7ae8052808b186c5078a510ed614d40a18e33163a1bd201ccd8314a20fb467d8003190231b422486371f6e02e477f8a230ed6191c0178dd319a20144003887b125e29c40448b6b15e228ac5168e0900ee2f9401c87c70f12140c574886d06aa2dbc36d8b091c8e0934412890b11ca379c02240399b0629441f68cfb0006320463684490c6e3edc05c8eff1446374c6688d9717f6151c5fb8b09049a30841378ddf1ad2147c6f38038811300bc6e98d8314a20fb467d8003190231b422486371f6e02e477f8a2300a229c40638bfb0a8e2c241268d9717ee001c43d8a931842382472e8de700ad01166c18d9717ee39746e98bd51ad2147c0228e5d1b062b1412f8228808b2ccc1658023090e0b3c73581e3008901fe72e8a571b2e360c7268b330596008c24382cf055a0c4203bca0f14a2191c29a8079028638cc65589cd110e197201cca51000618dc6368c8119f62f9461085250071011672e8a5717aa35a47268b330596008c24382cf062239b45fa8bf3079a109200ac61b141e1dac323840f0806315c2598bc1041215bc6e7889b0a66005201cce5d14ae374c6cb8d8304522b1459982cb00fe008c28b8487144e037c167402f949e0144003887b14b2294400182eb05de0b8417482f105be37dc0178a5506a6390420183511d620d145a583cf012232e401c89e906961f6c60c804516d63f7412783f31e76200c03b404594a2365c6c18cfb190231b422486371f6e02e477f8e291992005c52c8a5506a2392c4978de71c12334454980c703f22f9461082bb17f60234442837b07c2229c0888bd51abe03a47ee4039800e01441778a59005e295420182df05c23ac465c8a4f16960bc41a88979071a0bac1a982e91bee379c43d8a510006295c72e86c50772040401c8b6b049d00e66cb8d8319f6320463684490c6e3edc05c8eff1c52332400b8e0919a2294454980c717ca308415d8bfb011a0dec1f08088805f0144043800705be0b8402882ef149e296452b802f16ea32642b583cf0e9a00e45b581088073294417980c7149206040698d16805f296452b835d00a2283c003892f05be0bcc17082ef05d6293c52886470ed61ce40178b6b15e228ac516824f0dbe07345a5833f16762ba44b089630ad600e47588893112a1dfc5248c91081e284c6e38d0d0966082419c83411ace03cc360402f9b2e360c67d8a510006320463684490c6e3edc05c8eff1c520fb45118a590e721dac5278a5709120d740288a0f000e24bc1748df71bce382416f82f305c20bbc175887b1526031c5f28c2114922fec0468c19045a06cc5ea8d690a3e00bc6cb8d8318da112431b8fb701723bfc71481b31cba296420182e319720442017ceb1005e0d145a588030282045c6a2890715160fa42cb88931a5a1bba017cd8314a20fb467d8003190231b422486371f6e02e477f8a231b2e38a46f3822d18321dac3238e5d1c120a440178045189e1ad47658cb901130444222405784de03ba028c7f9000e294c6f38e09157e0b7c19382e11baa29646c18a510006320467d8a4f19a20224527800714a624bc16f82e110f62964528805113d21f6c02b8b6b15e2030c08480c9100609e45a5886302363f745e340c98086001c3ed8a5100060fe41a589e909de24bc16f832705c221ec52c8b85010a34d406482451b660d5c2828b5f1d0e1f44294837e8187294402b8a2b16d6001c52980510fb600241fc89e909de293c49782e110f6296432380c30dbe1b7458e8fd70236391c3dc8bc7104a1b0c50a8fdd05b6218c3648eb1081e0822061cd971b0633ec5288003190231b422486371f6e02e477f83ed1446296452987390ed6191c02b8b6b000e01443ed89e910563344527892f1bce382416f8dd510f6)) (q (ReplayFast.packedGroup 6 0x8c24382cf1c9a38246b4401594a2000c01a800714b200bc1398a4f001e0144437861b0ed6191c52b835d175612e42598bc11fca01dc52886470ed6315c5078789191a2ba44998a2d0db600543df87b706fe131c0c6821480f32dac64640778ade293c52b848906ba001c4378a510ed632345748a2d0dbe00546c982450f7e0dfc1ee85330a6e3cac55c405194a21dac57486df012a3f5c52b403594a2000c00787891c92293c6f38d8307da33ec6408c6d089218dc7db80b91dfe288c3b5864714b200bc139800714a63754193887b1c122ba436f86db0dba3f5c52b8e5b1056297409084951abe2cbc1658023090e0b3c7268d6917aa1b3c1aa87c70a0627a45f2827b0252212472387cc801f39246f38d8314a20fb467d8003190231b422486371f6e02e477f8a23005e29d452c800717f6151c43d8c85001e2dac24d849d08b61144704805114e202341178ab31abe2f546b480351bce29c467d8a510006320463684490c6e3edc05c8eff1b062fec2a38c8514ea2acc5ea8d6907da288c1178d5f16d6292452c8273000e0bac17782f305d211f462180a5149e295c72e8e4d01ba0b2c0118487059e39ac7368efd077e0f241b382bd03f500d66e98ee5003637ac72e8d55105600d2028c007001e3824228845b14b2127424d8b6b14a2000c6408c6d17f63be467d8547005e29247248de71b060fb422486371f6e02e477f8a2314a637541eb86cf014e357c277882b00c207646f582e31ad2396c26c8051064e293c1398df71bf230fc57b897f05ca0c6c2048c4306e207c4688406194a2191c1e280711842054c36e8566801f33ec5288003190231b422486371f6e02e477f8d8317f6151c6428007005e21ec7248de707da288c3238a7500c229c4507822f00ee360c52883ed19f6000c6408c6d089218dc7db80b91dfe288c6f3802f14ea2fec2a38c851c920184538822f141e001c524887b149e186c3b5864714b209cc17582ef05be38246218d5f001e13bc415807914b209cc1ae81d7175612e47eb8dd7194e2f0436f87e680f3396c59782cb0046121c1678e4d1ad22f54559808d13f22bc46108c2713d2291429a8c2d1c66209c4178e47163a1bfc4568529115501de6e986cf17aa143403d882b00ee0024507861b0ed6191c52c827306ba075c5d584b91bae12cc5e082090e3226ac4d486b30a9501de72d8b2f0596008c24382cf1c9a01fc1e28c210b0601e44e9807680f7374c0178a490c3629443b580030c8e29646c18c8114ae39741ae84b900f22f041048c210d7227e413780ed00fe3b2c03d400f84e6295c1ae848909723f5c7f286df169608f44b08127001e0524102406199f629440018c8118da112431b8fb701723bfc6c18bfb1bce0fb45118e0901a620ac06a80d31056001c5298e091b0629441f68cfb0006320463684490c6e3edc05c8eff1446379c5fd8ef91baa0f5c6af85470d9e0c9c5248a4f0c361dac3238cd114b200bc139835d09722f041048fe511fe1ae411e8cb917aa013c53d8d691c7a13644fc826f00c1035672d8cb904c5034e7048bfb1492186c6f38d8314a20fb467d8003190231b422486371f6e02e477f8a230ed6191c0178a5914ae39741ae84b91782082435c8cb901da3b2c13140c38c3629443b5864714a6283c29a8c2d083615bc2598eab0b5a38fa017c02f0ff1022652b8e5d0d8a01ea030cdeb00a30b2c6aa8435004500e65288f6b0c8d00be0288a51000601844f4802f0a0617c41d380d2805f014453880891c96001c0618e091b0629441f68cfb000632045fd8d6d01723bfc5118d971c5200bc6e9803910f62dac5498be5089609646688a491832136c0df8bf703ca357c52c849d093603546ef807f00da379c6f540d59b0633ec16940c394a2000c03080510ed600241fc8a71125e001c01c808914aa38245fd8d6d14b20d44725840d005e374c527887b190233ec6f380c317ca160c48a8a93184e3fa451587ff15420fcc58e865d02be03a406f8e5b1972005a061c0891c9600e452a8e09005e374c6c18a5107da33ec0018c8117f635b405c8eff144612546af80611b2e38a45248c1919a2112c26d835504b22fdc5ea8d6901aa1b140618e091bd601fc07840d59cb639342a282cb0046121c16783111cd639b406b8bf281a70fe4263408980c20144043407f9eba379c6f5406194ae39740178dd300a229440018c8119f629c40308a551c961b1403f886d1c12379c65c8017017a2f9461b88010ffe034a03fcd8314a20fb467d800319022fec6b680b91dfe288c52b806114aa1b14725805114e239740178dd319a2293c7048de7092a357c59782cb1972008c5da848704fa10ea00bc4c319a2293c6c180b9176a005c13e808880c300bc0288a5100fe21b40308c370286200406940618072295c5288a5906ba014403f80c716d621b403040d3963a3faa067c4a7032e13c453d406194a2163c4978043000e21ec52c876b15d21b6c7238c3300c2391c2818789084e3ebc7aa865f0b0d018655083f1019e05d45ba80611e9d01fe028802f008a00e47048d971b0633ec528800319022fec6b680b91dfe38a41f68a2300a229c472e802f1ba633445f2844b09c2096412680c31bbe01fc6b481e30a3e2cbc1658023090e0b3c5628d551bce37aa061ccd11b0632e423f407f805e374c6c18a5107da) (q (ReplayFast.packedGroup 6 0x2adc529886d14b209cc0018fd91e9a295c2f882a91c8e2a14025400780422964007840d008600bc139800714a201145b58ac910f6163c4998cad1206231c56682a90525011652a802114b2003c206802f04e63f6452b80ab000e00bc0078a5904e6010c52982e105be0214154828a8043001c0108a59005e293c0078a4909361274564845b008a294c528800319022fec6b68b6b10f601341aa844b15262f92026c00714b200bc527800f1492008424d849d1592116c0228dd31bce01445298a711c9638246c18a5107da33ec0018c8117f635b405c8eff144612546af887b18322dac0708bd51ad201b46f5804d0112103413983d1089a33441e2815b00e62f944a7805f14b2015420682730fde06a42b1817102ea066c21f84d100ba3fba02fce5b1c9a15141658023090e0b3c65c809c80a3001c52c802f149e003c524802109361274564845b008a294c5b580ad009a036c0178a59001e103413983d1000e293c524802109361274564845b008a374c5298e0916d6360c52883ed19f6000c6408bfb1ada02e477f8a231832334452b8e5d09ea06a46f38a7101ca12545f2894f09c206fc3678445078a2f945288003190233ec31b816f01da32e4163404d800e29640178a4f001e2924010849b093a2b2422d80451ba6294c7048b6b1b0629441f68cfb000632045fd8d6d01723bfc511887b183203840268a55015a2962026ce4914aa292452c840d008609cc52b8e5d0846379c7dd8a71046205bc0ba8bd51abe0364058404580aa1034021827305c20c9c16f8c990a8202145ba82ed05ca0afc16081fb1c86219a010c007005e29640078a4f04e6011452a88ed00423d32022ca59001e00bc0038273149e011472488ed00423d32022ca51000600bc5248a59001e0154003827301fa15045298fd914ae33ec6408bfb1ada02e477f8d831ba6379c5388e091cb620ac1f68a23092a357c59782cb0046121c1678e4d1ad22f543678355089601145f240158d9e0052010c429083a0d445248055081a010c13982b10552008405b8b65041a2d2c6668d048043103415c82b705622a3c05b805f16e9003e528876b004201e4528800300421e240078e4b14aa379c6c183ed19f6320463684490c6e3edc05c8eff1446191c6688a4f14b200bc139800714820ff47a68a571cb6109c29f8a5d07121f940268dd3092a294c4378dd30fca379c67d8ebb0f3232e45da8e170d9e2f542868b2f0596008c24382cf1c9a38246b4404d94aa0d442018b19006900860078e4b14aa379c6c18a5107da33ec0018c8118da112431b8fb701723bfc511802f14ea29640038a4917f6151c43d8c8500f62dac226849b093a116c2288e09004229c4028808d045e374c5598ee51abe01da010ca5506a209cc52982e1064e25e40268bd706ce008203dc007005e292443d8a51000633ec5fd854714b2003c0198a5506a2100c7258de71b060fb46408c6d089218dc7db80b91dfe288c3b5827314ea29041fe8f4d14ae396c004803514a6374c53886cf092a2f542868e091ad2393404c85451aaa0b2c6f580231dca0f14243808d18420b3c5788a2b122a38cc0bd892f01d21ffc32e407797aa37ac03f806c806b13340488540801f29443b58a4f001e00d403c807714b20d44201861b14a21dac323802f04e6001c193887b05be2afc1218b1919222a945a585411fca32344998c4f0ada274c4aa8b6b145a1ad43598a4107fa114c3e58a570122123c1c780a1033901de5298a0f000e21bc52880030f1229641a884030c361dac323802f04e629047a68a57084e29741c4856f083614cc22a854d1156123c3df82c50f7628f448b80b706fa311c5a4403594b2003c06d8de71b0629441f68cfb0006320463684490c6e3edc05c8eff144600bc53a800714922fec60c8547190a00d45b5849b093a116c228807714e208bc0288dd301ce029472e4077800e00d4704845108b6296424e849b089a2dac5288003190231b45fd8ef919f6151c0178a49001e0d4420180db1bce360c1f684490c6e3edc05c8eff14461dac323827314a63754193824316322f5c36783d71b1e2a942a082bf189e0f3c35a80610242111472d8423148602441c78257111d01462018a4f04e60bac17782f305d22c645eb847d0a820afc0fd810b026607dc0e08a8a806b33ec5288003190231b422486371f6e02e477f8d8317f6151c6428007005e21ec52c800f0806036c5278de707da288c1398a7514820ff47a68e5b084e00d4538822f00a2283c5288a570012001c43d83510806186c3b5864704e60bac17782f105be2c646838c91154a2d2c0488fe51d56313c2b68fdd071e26c44b589550d6a1acc0ce8bad07d61612028cdd301861b3c6108bd513f209bc6f5807f0a3e2cbc1658023090e0b3c5628e091aa900d652c800f080600bc5298243056100565fb8bd51dca35a46f58092801f29443b5800f00f22944001800f0f1239245278de71b060fb467d8c8118da112431b8fb701723bfc511864714b200bc1398007006a21bc53880511ba6125400a882b090229742b7807709de283c30d8a5904e60d740eb8bab09720a5c5c88acf1302336c26340779cb601dc52880030c8e1e2452e856f141e1dac646893300123aec3c98a2b156a15342e58a150f7e157c364890b1b9d01de5fc85470d9e2f542868b2f0596) (ReplayFast.packedGroup 6 0x8400d803b00aa010652a840508e20d4419382730486133471c804106b615041b9401b8076295423883511c960084138801b19f62944001878319021e245fd8d6d01723bfc8008db90a8e2be403a8b6b0e920b7c028807280eb38247258a5100061e0c3c48bfb200233ec6b68db9190202e477f854715f2001c5818add14aa007c610805f0066396a028ce5b00a23f5a039ca51000632040038add1c12017c3a18c208067108c52a83510066100c7088d271aae290a02fc2cd000e29843fb89e9125e1f6c3cd82651d5e357c3f28bd51ad239342a282cb0046121c16789db080609cc12180b4807700ec5b5801b000e0084138805f00aa218c021405f94a213bc5318ce316062b742aa89d504121a0c02e40138026341a021c043081a0c9c1398d3507f60aa4690405d8fee24bc2df87b480772944581803b0035013e24e84290181013621182731da901165fb835f1dca35a46f584d90596008c24382cf0a3a0f4c124403b94a213bc0038a6319c61fdc49789010f3a135458f402194a2001c01085d914a50086528800700361dfc4f487db10521a5c3fb892f0d8621044218021008a295402687890e861764238827106a2211c28283f9092e204c412887b1a561d241e7867901520b4401d8a55080a08ec76d8a99150e1b64087856306e200f445e403b80760d12026c7f7125e1f6c3618843108220a434183f913d21dfc5818add0ed62b5c3078d2b104a2f1c48c8342808b102c1a18dbe804301345288003000e006c010877f0f1627a441486970fee24bc3ed86c31082210c0228a55080a379c3628e4b06ba13ec41f8d15108e14145308c810f06314467d878917f635b405c8eff0062365c6688c19003a389c2b18cb9176a385c70485d90e8637545f28b091cde08c471e8d5f1dd204f41af8deb1ad213641658023090e0b3c28e8d550ed2010c266817d00c5013652880070bb2294a022c1d708161cbc03a40218fee24bc3ed86c310862104414868307f227a43bf8b0315ba1dac56b860f1a562f1c1a18a2b123207e200dca51000e006c2ec8a528037006c52a802114ae0d741388471008a2dac3a48fd705be0142022c2710042006c52a8de709ea392c52b8a5100062c0c003801f009a0154022805d05be116c0274051839a2d2c01584d6809f3bcc2a0404d9c1233ec528878319021e245fd8d6d01723bfc8008db915ba151c6108f19019a2be4166822f1abe02246b48bd51de217646ea404584e2015452b835d09123f5c0e68e0d169615041298be9046a085c5548d9505fe0bec2b181d305ea03140518729111a0dc200fca511ff2316c3fe8f94803729440038a570042108c1ae84890f061e2449787f70bb2294c138804516d6006c02a805110f6116c2a08f571b26050460d8d2d0566334c74a401b800e29440018a570042011413f8be516d617646ea8a331c1233ec3c18c810f122fec5818c6d15ba0f1c2a38c210c6e275427282090fca1ae465c8a5100061e0c3c48bfb200233ec6b68db9190202e477f8af91bce12541668ef11cba295c6688c190036094436284451dca013c00f401b94a2000c3c1878917f6400467d8d6d1b72320405c8eff15f2379c24a8bd51ad2147c6688c191c92006c026801e80a3295c1ae805080bb2cf46b2834d169501466928b750505013607681fc808b176452987f7125e102c211835d09121e2c3bf8b03155a1b7c7068bab1542275c1e382090ed6186c34286830d6e011443d8825121a2044533883d140a1f3c5ca809e808b186c4eb8b050e5a258c5ca8a13030a1f3c41e40219bce2944003804d14a2001c2ec8a51000e295c0108a5304e201145b5805105be0422028ca51008a294c52b8b6b04e2001c01087f7125e00ba026c5d914ae29541ae8a5300a20b7c0268b6b07b22d2c0158f68809b29440018a53000e0144107892f10f61fdc41282711baa295c1ae8e5d1a9a3d5c3a2804d1c1229543628c8114a21e0c6288cfb0f122fec6b680b91dfe00c46cb8add0a8e308416a8315027a1254222405194aa294c2388dd514ae392c528800319021e0c6288cfb0f122fec6b680b91dfe00c46cb835d091233445818c1908c61d2465c86df18b62ed45f2844b1cde337418a82311c12357c0448d6903b22f5404b813c805f3f5c0e6835d000e010c2068327021215ac017404594a609c4528800714ae00843fb892f008a21ec6a68f57009a241a022cde7000e29447dc8e090042102c3fb892f0ed6014430d8a510ed6010c529827114ae1224054874f008a09dc13c856b16ea2d2c3a684630302150a022ca510e9e02a45298327081a010c5f280030f0633443c48bfb1832295c65c8e6f1baa32046288cfb1ada02e477f80311b2e112c27081bf062a08c4195827106ba39743c5877f000e017424e80451c7a3ba409e80ef15ee25fc66b83e718e625ec532405d8c36294458283f3134205d468b405195022a5468c86db1a55013616f87f7125e0d7440986c30faa338c1e7856b0a8208fc28a803a805f00bc690404599ca339c27c85c50e821b0c5e287dd084e2d3c11f402f969e211c6d5402188161fdc3c5877f16062b7403389d50ed6186c10486850d06286c7aa8b0f163a190c5028b94801f33446cb8bb5037e2fdc067400794b61fe4010802f001e001c55b8a53008a2dac0634045805e003c5288021000e)))) (q (q (ReplayFast.packedGroup 6 0x9cc5d5843707f6017421380bf0dbe12a4021837f0d4a264c33f8a150efe115c33b8011139a0d8c1a185ab155e234c16287f31292259c2cf875880e72f8c2858bb51c2e291c0c3818913ee001c71e812d1395019e523852f14a21ddc3528b95085e1dfc5028225002216d2032c0ff0e6e105a031ce5b17c631b428584a51b72288c367824d1abe2cbc1658023090e0b3c7268d691bce2f5202fcde71b0600344fc8ab306be00ec6f58ee51baa21a40c9405d94b209cc1fd8fdd017e010a02cca5b14b209cc5d587f9148e293c022843714a2191c00684ef0e721ddc1ab894b16420fec21380550dbe1a9402c8a5904e6296c029804480b3190461d836316ba34ac557852b058a255c197804d94a2191c10486b70efe291c3bb8807001a01341438b130aea0d0a02aca4714b209cc52d87f9149e01140068b2112960d5c528864709de1ce47ee8053187601345ae8d2b0a51014e0068a4712a20e047198b5c809b291c3bb8a510c8e201c006820918760a1c32e87d30cfe2672022ca5914aa0d4420183fd048611c41c2809100b1010e293800c8083291c3bb8a590a6a2efc12d82eb154900f605c8eff14b209cc5f18a47177e05dc6c186f70d9e3c0457e403382fe2754223402f98da11247e98a510c8e18dc6408cfb0a8e0e545fd82a10f8d00667248a551b2e2c245ea8d6917ee3b946f58d550a3a037416585210045000e0018a4f0ff1001e1668ef113f20f1412a81d90175000e52c80330006294400386db003229242c780b28007000c1a88a5100661b6c36f802f003229242c7800714a6375401e8b6b024900f652887891792114c7eb801310f6123c52b8e5b00e5000e5288007003200cc00186db1492163c059400394a200cc36d80191492163c003800316d60492001c019149224cc5298a51000e295401986db0dba1b7c2c780031fae295c58f8653174a162c27e821913d2374402e40338032292452887890b1e2cea009cba102be004a017c00714a20064524802f0fee051a017ca530032292452880030a0624dc00387f70b1e1e241a58a5709120d7401786df160e114c4e1875310ee1742017c00714a2000c00c8a490696295c529878900a63e5c2a789370fee00cc5b58fd7039e00ba019ca510b1e2ec442c8274803b3ef452840198032294c00385d914a1006e67d8e3d182e39ba00cca510c8e006c019801916d6015413888630085006e00c803300aa2944003801b056a164c2ca801d00961764020401d8066006402a8a5704e2218c0264019800e294400187f7125e017c3ed86c300322dac5788a2b00ce2f2440988d080332944001800700be1fdc49787db0d860fe4019801b003e1e740258a5506a2101400c803314a2001c02f83f90fee1e740258a55080a11c41a8801b056a02a400f892f0fb61b0c42388290a0a2ebc00e8e2701d6038c02286df01022cf474a84e715fe00f403182ed02f20e12022ccfb14a2000c640800700be2ebc5fd8261003e2f942258d6d0fee24bc3ed86c3107e00cc1fc879d0096007435f81c31dfe2954202835108e203ac3628e271c96365c53083db161a006c15a80a9108620a428280090bb237547048de706ea1d9c3bc876f19ae387427380cb00ca12544ad837101022c246af828d03ce077465c8cd10089006600c86db1a56204c0fc401994a20ad405487f7125e1f6c361884113d20fe400483750ece1de43b78ff71c3a285400c8d2b0c561ab44ce822b1d9a0f745b0401993d200645e38ecd1e69019e3fb892f0fb61b0c42089e907f2002452a84ef09a634ac5b08d891bb21864407880b1fee28146b9405f800e24bc3fb82710066295c02f8b6b005f00bc16f810880bf006c52882b50b2a017c43b8b1d14d9017e528801b056a165400387f7125e209440986c30faa2c745288f1e809713bc58f4033803600cc5298a51000e191c3b583750db61b743f48911009500ce00d8a510c8e1dac1ba86dd0db61b7c0038067006621ec43b8077179100ce52880070c8e006c3b583750dbe1b6c36e805300ce0d443f4807500662dac7eb8fdd1cb601cc6ea8911009500ce003807514a2191c00d876b06ea1b7436d87e900663754488804a8067001c52880030c8e006c3b583750dba1b6c15a8595163e392c640866f19f61fe463684490c6e3edc05c8eff00a6007c60c8cd10aae0aec57c8c2115ba1b7c0338e0904e2379c02f80331cb501de67189c280e7294400386470ed60dd436d86dd0996392c56e8de70fea29440018cfb0ff2320463684490c6e3edc05c8eff0cde2fec2a38af900e501d6528864700361dac1ba86df0db6295c7eb8b6b14a2001c3b5892f03f21ce42b0406794a229541e38067163e34ac52b8fd716d624bc2464053800e2944323876b06ea1b6c36e87e900ea24bc6f3800714a2191c3b583750db61b743f48add00a600241fc89e90fb634ac26f86c3104a28544208811101e2464365405394a2001c00186470ed60dd470486db0dba014c72585d91baa32043fc8c5119f631b422486371f6e02e477f803114aa1d0c5f287c706aa2c241188d5f06a22b7452b82d517aa35a4044407594a624440254053925e1fa43b5864700ce186c695836f104a1f5471286c280a329541c585490705006e00d8a5314a21764003403b8a1a014a00dcde714a2001c2ec801a804329d4559401b9baa) (ReplayFast.packedGroup 6 0xc746bf8e8706fe391c142400794b62dac017800d09de2bc45238fd911722b2c36e805f000e2964006827306ae2d7455084fd0552391c5718084800f046c006837f005e296c7908a5916aa2dac0098a2d14562bc4523876d1fb2010c50a80070dba0034277829d0af1001e3b18a4715f619ac4e686eb075500165fd800517c600bc52d893f190201ac5f880bd148e17fc4a781c3001633ec77f850f02fe00344158a2d14562dac7ec8e5b14b2191c3fc81ab00660d5452789cd1b062be400986cf1c1239244f8877f19ae09346af8b2f0596008c24382cf1c9a35a46f38bd4800b191c002802f14b629645b58a470eda3f64139840d03a2001c4f4800c800f3a1c1ab8aa107e605dc1548084800b296452d8b6b005e24fc5238f6b149e33ec5f18cd1001a2d545fd805d04e603f4206837f000a0d5c55083f3083a10a40af8541160a1d24235846f19723c5c0cf8e6f17c600bc52d893f017a12946dc8c8100d6315477f8af914b22dac52780131c9200344158fd91cb609cc53a873902ee154c0428d831e163824003400586fe296c5b5802f148e3dac7ec8043091e296452d8b6b005e293c009800d0ab62964017800d09de10341398e53000a1b740324005805e296c5b58fd914b21ce40028a4f001a13bc5788a470eda1a944f48f0f00ca0514295841f011e1d1c7d64065948e38cc723828480bb294402e405f801a291c5bd804a80bb296452d8b6b005e00345248f21002600bc52d893f001a292402e86470f121984281855e80270d44009405d94b6296439c8a47149215dc0068933145628b41398b6b1e4201143c48dbd0f5e191c00684ef148e2b2c36e8e47001a291c2b98b5d050a25c41bf86e7091500be5f184a518da142c6628a470eee2dac52d8a5904e600345288cfb15e228ac516802f14a6374c5388535177e1fe448a886904b61d847228d8319a231546dc8d7106c620b46408eff0c6e191c3e38a23072a1b3c126805d148e1ddc52c840f080612cc2008a5480bb01743238a5310d203fc52389150a6a1ddc30d8143141e21fc58e86ff0ab20a64198405d94aa392c7a686f7083a10a402c805d0bbe015202eca5914aa0d445298be3148e29245fd84c5181e03d407b8f0101f203ec1b888cb196e3f046c8405994b629641398bab1cb6360c5298a711ba60f14248803b1bce37aa02aca470eee294c3b0886901fe245429a8a51001a2ba406885e5163a084420a89e11091013600682810995001e71e8006805f296c52c873914a228b45158af1148e2dac13987f90c8e293c022804d19f62f8c2528c6d0a1633144508eff0ff236e45238a5904e6296c5b58a51149e011421b8d831446003441587390eee191c4038cd1145a28ac5788a75005e1f0c1fe8e5b1c9232e402a840f1876017c0c480671a2a2c745678dd51c1201ca02accb914b209cc52d83fd1c921f0c72d8cfb17c61294636850b198a228477f87f91b72291c5278045086e360c5118a51001a13bc41587390eee191c4038cd114ea0fd402c842d1902052c7048055031234540398dd5141e245407f8869082e1edc1134055948e10dc6c18cd117c631b42858cb9176a33743e38e491cb612946dc8a23001a13bc4158b5500ca379c0d2404d949224cc45c81a11fae0134207840300bd013652c87f9149e29443238a4714b6292445c8fd7001a09cc022893303421e246de877715d21b742778739100e017452c87f9149e3f5c1398a5b008a1ce41ab804d0f96015202ec05d06a2017c4e68075142a302c63a4075801a291c021899f0d621f6409c405f948e29443238c3b0eee30a41048807001a2d54026837f0ec61ec432e86850cfe12a2020c2ef008100be528800d14b209cc52d8b6b0ff2293c02284ef0c8e1ce45168a2b15e2291c017840f08060f7c1048c3b0d6634ac02f80670a521b7c58e8b5d1fae3f743ec899f04d22f7202fca51001a13bc52d8a590e72291c3238c3b1a5608243598777100e1fe45278b55050e01343b189710f622814582836f163a19740088d9d0d920b7c295841f1afe125c5698c15011e180c7ee8a8300522d2a026ca470eee29443238807001a2d5410486b31876252c0eb8b5d163a197429583810d0a255c502804d00221b241878ad2805f33ec5f184a518da142c66288a11dfe1fe46dc8a4714b209cc52d8b6b14a2293c02284371b06288c3238307001a13bc41587390eee201c6688a2d14562bc453a8bab1cb6016465c802f030e06242978d1500ce1b7c02f83511c9238240398dd5141e245407f8869082e1194032405f9b062f8c636850b176a385c6428a5904e629d45d9814b1c7a379c1178a5904e60fec6c18c8514b62eac72d800d008a20ac523877714ea3f7402f8e490552230a017ccb900b2296c52c82731756396c67d8be3094a31b42858cc511423bfc3fc8db9148e293c02284371b06288c528800d09de20ac39c87770c8e201c6688a7516aa01d41b483511c9238240328dd500ee1b7c0e788b91f0232040a5802f026e001a03bca5b1c1229645238a510c8e003413987f9149e01146688be318da142c65c8bb519f6129466288a11dfe10dc6c18307105601dc24780791f020664082407982963374031407794b6296439c8a470eee2944323880704e61fe452780450236010a03aca5b14b21ce4523877714a2191c403800d16aa)) (q (ReplayFast.packedGroup 6 0x291c52d8a5903d2293c002801d0dbe160c00680090db61b7477d876d13861dfc0178ac904e6290c0d484271c8e11c4121877f148e3bec006800914b210342c182730cf22b345c58b47154a12a40a286971cfe2e0c2a087d9026100ce52c8273001a24bc7238d7d0a021ed41628084805f00140198035001a291c566891d121e2e2c01740359c8e19e2019ca5b14b22b24206827307ee391c52c8423084e00140068a470cf22e2c25486970c92001413a4013800a291c0ff8a4f14b6291c2c1876d000a00d448a8535034e001c26485f710d22964139800d003a004c02286dd00ba021416288ab0066064461a4033941e00345238b5d00663ab201aca59000e103452385830eda001452d8273001a3f6401a80410ca2194c5238583000a007436e82748083007c0034035949e372c33e862f143e1d9436a878305ae1c742f9831d0fb21c1a00fc005148e1db42c1876514b6296467d801d143a12bc36d86dd1492125c3bf804f1c12007c020804d14b2296c52385830eda0014742827301fa057c2a0820317c600d405e84a51b72320405c8eff1b06288c786800d008a20ac0098e4917f629246688fd91cb600242068acd123a243c5c58c771d32014c1ab8aa1155210746f38cb908de3c5c5da894f1c2e0692029ca5914b6004c017404d9c8e19e2020c005148e007436d86dd1c8e29641398a5b148e160c3b68005008a10343f883571fb20fd421384af003a1b6c36e877f001a002433c8b8b09521a5c0028040805f29642068a5b04e6003439c8177052209140174035927e296a003ca470b061db4002800d000e00d45298535122a21a43b080ff02d6069c498892b0c8e007475689c3082a29bc1338bfd06fe1ba450686e70c4a0e7a01ac007148e056c52d8a590e72001c7048cfb15922f8c2528c6d0a16331452385830eda00141398dd50c8e1d940db849f003a22844e1801f1b722fec36f86db1dfe360c511803517c631b428584a514b629640038cfb000a191c523876d0b061d946dc8cc511423bfc00f8d831446007436e86db0dbe06dc5fd8a49149e003439c88070f32270c6ea8e09159209cc1838b55008632042a386cf00c209340ec8d69008e39246f384451cb602040ea403594aa392c201824308e21b646f3804d14b2295420184cd08e2090c13986a10d0e1a7c63786770bc6060c0b28aa5052a00d40f68288809b32042a387c70d9e01841eb81d91bd6357c6b4806d187e3c6429b8adb15a9011e7048d5f09b20b2c0118487059e14746aa8de71bd5010e0028647148e1db43b28a4f14b62964139800d085a1a84343869904123e9c0578d6302ca06640b180010fb20d146f281048083291c2c18040800f291c0028043148e001c00288691525010e52980ff0191001e52d8a470b061db400286470eca293c742800d14b21ce440387991baa09cc67d801d143a12bc36d86dd008a3f5c5fd804d060e2d546c18047000e1a643508042808f151c0238be318da142c2528cfb198a315477f8a59149e3f5c1a88e491c12018a023cfdd00ea2d740298c3a80870d5c254404183aa21dc13d402f8ec62734595400794b6296439c8273055e31242a08a590c8e291c3b6800514b609cc00681b9085a2ecc5cb8a551f121b7422f8c3b17822d74411400594a2291c3b680050a5e0f7452c802f081a296c1398af10086233c48a88690bee13240208005001a2bc4523876d0086245443485290a5e233c00384ef1e521edc1b7892f062d01060208cab113e295423c824510360d441488289008d010e5f1802f14b624fc05e8c81000a05640c4800d030e00dc05c8a4f16d62bc467d8eff094a36e46688fd91cb6296452389f71a2a1f945298dd50026001c724882b09de38240218d830106379c24a8d5f165e0b2c0118487059e39346b48bd50d9e385c09684da8087291c3b6852f001a246c36984d2807b291c524878903950016523800514a614d4528876d007a291c5788915034d00f60068799000a00bc52d893f19f62f8c05e8c8114a2291c5b58a5904e6010c52a852304da0d447d086471c961db47ec8e5b14a614d45388dd315e21d8402a805f03162f847048de7007a1e242e088f8807b2fec0d884951abe2cbc1658023090e0b3c7268d6917aa00f202ac005005e296c49f8a51145a28ac5788a4900a9017e5298869148e245429a8a59081a0ed40b84043800a01065298a0f148e1f040178a5b14a21db45b58fd90a6a29642068273001a2bc448a88690ec232ac5158a2d04262dc40d38c090df60b744668625008e1aec162865b0e6a08444f083ff12a62692002ca5115e2291c00380050a6a1db448a81a7005e296c5b58fd914b21034139800d00862bc40038005005e2dac52d8a59002601740178a5b000e00140068af1148e14d43b68915034e132452c8273010a0b14455861916d6004c507825b081a010424580ff0cd637d456783571ae9010e52786bd143e3dac2f9804280bb291c29a876d122a069c507800d066e2f6439e40338f6e2e7a003caf1148e1db452d8b6b14b209cc0228240800b3754002800d005e296c49f84ef15e2291c3b68b6b14b209cc20689330f12001c27b84e30bc217742a780330caa194c5bc83f51a560aa43dc8328806713dc006855f039215e2003ca5914b62dac017800d09de3f64139840d148e001c3aa86530be6) (q (ReplayFast.packedGroup 6 0xb8469a4025801a20ac017803a8047295400f80448037293c33e8f0503fe1944515810d1c8e01f200cc68d0d2e0dd200aca591fae073c0844013948e29443b68005001a27a4277810d07f234ac0048011125e1f6c52c8829106220dc7aa8c9510063ab458e852b0a5228ac47781eb0b6a0d8c18780850fa20dfc35386bb140a08ca003ca4714a21db4002800d13d21f6c0098a4714a21db4002800d13d20fe4008892f0fb629640038a5509de34ac086801b10623d5464a8cd5163a14a401686910d320dd2009ca4f0cfa3c143288693192900460088a470b062942008c005001a291c52883f900222dac00e40118ff2293c523800d14b6001449780111baa245443480871fd20112008c7f9149e00345288009148e296c3bb8005125e1f6c52c80190806090c5e4887b003e011427780150a5e004c5ee80491c8e28542fa8011120900560068a470eee296452d873914a2191c40387990ff233ec5f18c6d0a16293c00c8bc91bce129466288a11dfe12c400280310e86360c0038c810f8e0f5c1aa8e0905be0b8443d824308060d444f4892f0fb6365c27780151fae122436f81cd1ed222e45a586a50ad600a40138025092e3d3414a8c7b0752262c0348e4717720e0441b89690d06115a00ec47b0039007e52c8bc905be090c2018351001a27a43ed880304f2041a00ace5b002a30a44aa8e86802b3c243f28014800f29641a8892f19be001a00ccbe3094a31b42858cc5096222840028cfb1dfe00c4523877714b2003452d873914a2191c40387f919a2293c00486371b2e2954724882b086e360c714801f19020d2c3e3835517ee0c5412a8019030e04a43f28bfb076e0764017803b1cb63f5c36f8066803300146cb8cfb17c61294636850b198a228477f8a4714aa10dc6c18e29003e32043e3835517ee12c4018831504aa2944006834b1c921ddc52c8a5b0e72191c40387f919a2293c004863713d22d54019850317f60edc0ec850d0046075c7eb86df1d0a1a94515877f0d2e1a0c4d38209142a27347598cd71c12379c00c4023801a29544158e491cb62cbc1658023090e0b3c7268e091ad100ce0068a551056392452c8a5b0e7229443238009148e00144f483f90fb63d5441b885b1d5a1974784894706fe28ac3bf8e09053a212c01f84e9165500be6f38dea804300345aa8a5109de27a43ed8a59148e197458e836f0d2e14ac6f2802d08cd007e006800507f229442778d2b148e1ddc52c8a5b0e72191c40387f9149e27a400d8f5504f6007c0068a510c8e296c00289e907f224bc3ed8a591eaa20c432e88030d321a1c01681bb0411007e58e832e80372964523805b00361b7c7eb401b948e1a7c0ca805a800f29645f7827704f22d2c1a8800d0fb6291c6838fd704ba300a002ca51000a291c003852f07ba296c52c827314a6233c48a88690bee32ac4f3887f06c611e4122881b14aa0d446654005948e160c00380130eda001452d8a5900362b2400e86db1df600cc00f8a470b06008200fca470eda160c0038a5914b6006c56480050026007c00e86db1df600cc017865304e9007e52c8a5b0036382467d8ac9148e160c0038013030e05643f2818913ee1db40028a7517c612940068c6d0c66142c6c18cc509621a3c00f8033105607a400e88a1036e18dc3238a4f19a21b7c77f8bfb1386288c2898355190a00d4523876d0b06296c52c864713861dfc002801d0dbe00340048007007a2b2429780430d0e2e2c10485b513a61bea01acc81098a27e45598255006a3754038803703b2396c6b48489008e3924201824308e212141dd813b071e026c632403794ea2acc12a8d831c12379c02b4035948e160c009801f119e21a407f806f1e5209ac756403394b6296452a8403048611c436c8484803f053c0aa8ca08037001c0c48159030e291c2c1800514b62964139800d006e293c02280210036001c0ac8187001a062401b8a4f148e160c002801d0db6004c00f865304e90086467891510d217dc794867903220cf200dcbe3094a31b42858cc50962001c3198d8314b6296452385830026061c0ac87e5031227dc3b6800504e633ec3478e09003a07fc31b8647191a228436f86db149e3344257804517f63bfc7eb85131446396c1aa8c850036191c52386871f4e09d200dcc81098a27e401082551bce015c6ea88691525004e43c8528800f004c5298869148e160c002801d000e13743fd8c9a800f004c5238a5302b62f8c0038a5b127e02f42528a47000a004c0ff8cfb1b72320405c8eff1b06288c3b68a530a6a132452c82730066295437b83511c9633440068583122a069c3cc8a711ba610341f98b7700be28740c584f914922fec6f38f01092a136c70b86cf00b232e400d4033948e0014009858314a617dc48a81431d5a064433c4013948e004c0ad8a4714b629640098005003a1b7436d8efb000e2b24206858304e600cc5238013000a007436e86db000e160c017865304e900ce52a84cd0246047c1858acd1c8e19e2017ca47000a007436e86db1df600342c1802f00662d72017c00514b629645238583143a29243b689c30efe125c00681e9003a1b7436d8efb0dbe293c24e849b001200bc01a815d02be15041018041159a391c33c404194b629640ae815f0a8211c4121840d04e622bc5eb8aa5087205b40b982c1038230bc21982a6806b) (ReplayFast.packedGroup 4 0x296c5268003148e00042c18a508003296c5288a59000e29542018351000a0034497800114a621a4523891512063fa429a876d034e2fbc1fe8f4d069600ac01c8009072e01440058a5914aa0d442018a470002294c29a8869122a00341cb8051074a0ea452783e3013615c45458f630dbe037a005c00b02e100260038a55148e0034004800114a62454544800507f221a44978fe912062fbc0648a2b043a00e467d8be3017a32047258a711ba6396c7048fa91bce32e400b400b8122022a003ca510002294c5238869141e050c002800d07f22c7432c4001948e00042c18a50800300045b58005001a291c52883f90039000652d8005001a27a45238a510eda006c0028023000e291c5288011001a13bc005857d0f0e11640008014801700140038013148e29443b6800d13d213bc08683f91a56296400887db00160e840a985290dba2d5400c802d1bca114c0e6856b1a6a0b7c010400b800a001c0098503148e29443b6800d13d213bc08683f91a5633ec52c8011081a24bc3ed8e4700962d7423b836f0d86262c6c18285048a1edc1108dd51a6e32e45f18c81001602f405c80051dfe00c46688bb504fa09340008bfb001a27a40088a59148e005472d8e8713ee253c00781d9004a39241a88bc9003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400088080000000a0000000000000000000044020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400088080000000a0000000000000000000044020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400088080000000a0000000000000000000044020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 90, 173, 175, 207, 215, 219, 234, 242] 0x40400088080000000a0000000000000000000044020000410000000000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
