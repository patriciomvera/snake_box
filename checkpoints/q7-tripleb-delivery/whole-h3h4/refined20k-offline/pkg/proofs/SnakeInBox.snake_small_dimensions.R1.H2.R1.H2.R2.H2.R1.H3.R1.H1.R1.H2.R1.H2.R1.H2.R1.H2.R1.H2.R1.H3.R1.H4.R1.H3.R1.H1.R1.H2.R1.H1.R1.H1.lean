import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe1642b853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x16224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac32863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722d44c839)) (.fork (leaf 0xee17c2b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7506a)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x1be17c2d84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b616c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1181ed)) (.fork (leaf 0x1a62cc49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3446688d)) (.fork (leaf 0xda19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1e639c718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xb215c23817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x10d197) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x10d1cb)) (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f899) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ba354668c5)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1181c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee35c5b897)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x10f195) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021c436851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb2d5e2ba)) (leaf 0x16a2944a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee17c2c857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c71867)) (.fork (leaf 0x13623445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742a81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc56831) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b819) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11518d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842f821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f47a8bd)) (.fork (leaf 0x15629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b635469893)) (.fork (leaf 0xde1b435863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2b84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b617c2d853) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345686d)) (.fork (leaf 0x1a625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10616d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da344668cb)) (.fork (leaf 0x101163) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ba36c668cb)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xb215c2a819) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d232463889)) (.fork (leaf 0xce19431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x118a2f)) (.fork (leaf 0xfa1742d855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4d62234)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xb215c29817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c53867)) (.fork (leaf 0x1922a444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x20238460881)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x1ba1742d81d) (leaf 0x124818))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c698cb)) (.fork (leaf 0xe618c29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56891) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x14224446889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0xe619431823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x116a2b)) (.fork (leaf 0xf21dc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f18d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10ea1b)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1d2394628a5)) (.fork (leaf 0x104a07) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728e3)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0xee1642b817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x105145) (leaf 0x5b036)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2d857) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3945686d)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45288d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xb215c2a849) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a232463889)) (.fork (leaf 0xe619c32863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f636c5d89b)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742d81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x115195) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c428831) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1b432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x14624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ae17c2c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c71867)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x87)) (.fork (leaf 0x1171a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21642a819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1541a815)) (.fork (leaf 0x1622b45282d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe619c31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2dc4f897)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4688b1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc4782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3344684d)) (.fork (leaf 0xea1b434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c62cc51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c456831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xb614c2581b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1a625c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219431845) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639471863)) (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b232462889)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1b432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023f470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xb215c29847) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c234466891)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c460881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19631461883)) (.fork (leaf 0xfa1742d81d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x1a224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d234464889)) (.fork (leaf 0xe619431843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec578ab)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xee15c23817) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x79072)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1101b1) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b616c2581b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a23344684d)) (.fork (leaf 0xea19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1101a1) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x102a03) (leaf 0x138840))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239c728e3)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ae1642b847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x103145) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742681d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x110197) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61742d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3946686d)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1131cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da394668c5)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21642b855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a473869)) (.fork (leaf 0x15e27c4780f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19231c62889)) (.fork (leaf 0xd619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x17e2ec4f89b)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742d84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x114195) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1181d9)) (.fork (leaf 0x1021c434851) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb355f2bc)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1642b817) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x1161a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19a324628c3)) (.fork (leaf 0xba1542681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642a849) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2ec5b8b3)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb155b2b4)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0xae14c23817) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635469853)) (.fork (leaf 0xde1b43582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1161bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16625c49883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea1941a825)) (.fork (leaf 0x1da2f45682d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c6284d)) (.fork (leaf 0x10c163) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c54869)) (.fork (leaf 0x11718f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de39c578a7)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023045e8b9)) (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xda19426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023f47c881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a473867)) (.fork (leaf 0x13224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe1642b847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x11e23445883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0xc21742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac4582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac33863) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11318d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xd618c2582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a3144684d)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x110a1f)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109145) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2ec5683d)) (.fork (leaf 0xbe16c2981b) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10216d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45282d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba344668cb)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce39471863)) (.fork (leaf 0x106a0b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a473869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xe21b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xce19431843) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10e1dd)) (.fork (leaf 0xfa1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1da394568a5)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xba16c2a84d) (leaf 0x123896))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x117195) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1d439863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb4561234)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xee1642b847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219c32829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f636c698cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642a849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a22c448889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45688d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0xe619c31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc5d8b3)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1101c7)) (.fork (leaf 0x10218428821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0x102151) (leaf 0x1be35c4f897)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10e195) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437831) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1a432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7b8df)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722d454839)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x72064)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b616c2984b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1131ed)) (.fork (leaf 0x16626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0xd219431825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14224447889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d232462889)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x202304588a1)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c27847)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e4423341b383662c4a1b3c775177e1dda1b0c3b108d90d6e44e8aa513d10d36434884086872c543df8ac10ff50cf6495820486770e3458d43398f7e2c8a08fc11f0e022c7a19bc4b30a5d0cd61a1833d04050bf61a682fc8667083c3db86f30ddd0cc65558a8c865f2c540958250865b2c4c38b8774865710e421a820685e71ccc1794329835a2c4a18dcb2315262f84547431793be27841024315957e2c8a184c95906110c3e4d389a1165d0c264ae820885fb0d1c10142f38e2e278437742f196261dfc5dd877885db226c175ca2b13d50ba626089dd163d0b9e58e893d03be2502172c3bf0776080a171c07f01b10b861c98399040d0b7e7cd8faa84db09b46fe42dd84da37ea16dc26d1bf10b661368df685af09b46fa41498292344216ac1491a1d0b4e0a48d0c85a3052468542c98292342211ec23d1a050b1e11e8d00858b08f467f42c3847a33f215fc23d19f509161228ce4857b091467142b7848a3382158c24519bd0a961228cdc854709ec64742a184f6323214fc27b19150a7613d8c888537051c636427584ea317214cc27518b509de13b8c4e84ff09dc6264267987e09fc1338c30852f09fc6164295961a1a32149cb090cd90a46583830e851f0c244518b1e851b0d04299428b8796080a144cb130ad20a1e388877c850b2c6c2af8283864e0e12140c6d70db22cba13ec8991456231a13cce0f1c2209c61948b1a84db37c40008df284d306a4589425f96320db402c8374812b1a2c04a8b14848b33641078cda847b33dc67c81378e3a2c4c09b871f162908ee6738b5919d1052668282171a0d002e0058cb71989002e140814904f632441358c8304f231cc13a8c63048a08f412f826904da08ec0058fa91f4e2fca005c00b180108ee11d8c0e84db09b460c426984d2309a12fc25f186d08f611e8c46848b09c462a414984f609ac0a3827504ee328c6528c95191e31fc6408c7718de3174627827d04ce09146178c311856307c0a48c1c84fb30fc13e8c3a8503329c65a427f84fe306c1058c1c84ff091460f427d8d7e2c3a13dcc850422321a135c14704f231c20a3c27b04fa09ac13382451882310c61d8c2f186230ac60f8147183909f613b8c5084f709d462f427984f209dc1388c5284f309d463042779892000c625427598ae083462c4271847a09ac622423d84be08f461a425f84d2097c612426984da09a460b426d84da09c47d38fa517e109c60058bfe84db08ec606426b847a099c619423d84be08f4611425f84d2097c60a426984d209ac7d28fa317dd09ae0058bfc84d308ec6054267847a0914610423d84be08f4609425f84be099c7d18fa117d9099e0058bfa84bf08ec6044245847a3044122825f1f3e3e745f4425f80162fda122c23b180908f611e82451f423e7c5f5424580162fe211ecc0704772c2c601400b960e2fd2004c009174a002a11cc0091746002a110c0091742002a10fc009173e002a10ec009172e002a003c00916ee002a002c005167e001a10bc005167a001a108c0051676001a001c0051672001a000c001166e000a107c001166a000a106c0011666000a105c0011662000a104cb0d16122caa103cb0b160e2ca2102cb09161a2c9a101cb0716162c92100c00b160a00220ffc00b160600220fec00b160200220fdc00b15fe00220fcc00b15f200220fbcaef001507d6574800a83e72b4400541f1959e002a0f6cacd0015079e462800683cb230c00341e39182001a0f0c8bf000d077e45e8006839f22e400341c9916e001a0dac8b5000d0696459800683371cbc00341998e5a001a0cbc72b000d064e394800683231c94003417f8e42001a0bec6a7000d05ee352800682f31a8400341778d3e001a0bac69b000d05be34c800682db1a5c003416b8d2a001a0b3c65d0005058632d800282bf1964001415d8ca6000a0acc649000d05463238006829f1904003414b8c7e001a0a4c6090005051e3038002828b001c30280048287001c30180048283001c3008004827f001c2fe8004827b001c2fd80048277000c2fc80008273000c2fb8000824b000c2fa80008247000c2f980008243000c2f88000820b000c2f78000820715d400441018ae6002207fc56f001103f62b6800881f70ce400240f9866e001207bc335000903d6199800481cb0cc400240d3865e0012067c32d0009032e195800481930bb400040c785d60002061c2e9000102f6173800081770b8c00040b985be002205ac2d7001102c60a58004815b052400240a9828e0012053c145000902960a180048147050400240a1827e001204fc13d0009027609d8004813704e40024099820a000204bc1010001023e07f8000811b03f4000407b81f6000203cc0a9000901d6053800480e70294002407181460012036c0a1000901ae04f800480d30274002406781360012032c0990009018e04b800480c301d4000405f80da001202ec06b0009016e034800480b3019c002405780ca0012029c063000901260308004808f017c002402f80ba0012016c05b000900ae0178000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x185e10686628c2b1b3c58746138d8a2c3a308c6cd161d183e3638b0e8c1b211c58b460b8d922c3a304c841162d0ade41e8b16853f00242f64045963e29442ac84ea808701140218b190c3e2c4213bc2b7053e33446538cb7197632ac13b80b7992602dc64a429f996e0a7a303cb17107e2f0c421418383062c42302c35106b2080a301cb2315821efc2ba4601890a269423445ff9a921e246a543ff87620cac1ff435b86b62c7a2fec4bf040517ee00485ec8bf32c4c3c0828682ff2c4c178817f0f0a08222fbc96312d62cba2fac531164116762ce8c3c853f0a7c65f43b5876a3dba2f9c3b51ed9163e2c78c688b17162c63c45f182b6058c14545ef963200fc02f836e8bd72c7444e89b3127917a64798b188bc308ac5ad822e8bbf22744a245dd9cc60e6c73245db9b3220446cd45d99d6a257c75b45d796320db4072836e8b9f2c4c434862d0efd17363cb81db0412172e00282068b93375c1508dd48b8f369c6d48d991b3636345ba8d848b8b259459745c38ff62c522e0c46516a611ba1b8c371163116ce434883c8b5b1ac441e45ab909e20fa2b4c569163516a658c837516860dc22d3cb1d06562c741d8847707f906c60d88b128b4b0ec423545298a622e1429445a3963e0c142dd85008b43256c4ab8b2e8b3f2a444888b1c8a6b2c54129824e8717159c0aa8534866b186c47842a1962e21bc587429b96261c6c261427b823a131a135cb11023a0ab40c1424587162c6a08fc20b0c2d047608e811f162108f648c8915040908ee21b84331659052673183ab1cc9051e4d289a916320cd427e400b8476167c0a4823d04ea33d412282a10536002c0a3826b04f6335466b8ca70b42324c66380bf18c916866368c810b4232546648c770d762c3a2d0cc8f18fa32346508cb1196e330214dc29b193a329c65742a1994e0a846588cc30016335a2cfc1651a3d08ee6998d310b3e348411d8d228b3f09d467882c705aa0af60b28d1c84eb0af42cf829f198609d41508cb28b3f334c14f8cb7197d0a7e13a8ca7195d09de1338c9884eb099c14d8c9e84cf0a7c2cf85a104ea09dc2ce82668b43163c635459f8b1631ea2cecb1b0b3a2c3c61d8633187116765898c3b00aa30e22cdcde3000e37922ccce1d000a387a2cbcb1b1c560d5c71645959dca0f7c77345938b2a164c58f8f4114a63cfa2cacb190b2a164c58f8f3f14aa3d022cacb111e7e154c7a045939e7e13147a043b5876a3dac2ac8f68876b2c7c1da8b228b233e2c11c8f8c85473e4c0048f9485430a6c65082a30b1609ac63f429b854216442c7829a8b23162c63e458f98ca022c63341659a2605946898b170e7e34520b2cb111a2a05945904247848e2c522c6cb150e362194401458b98ea025463b4343962a1c6c4328342835b2c741d982f707f906a658981a9013a06b22c4c211040d161e190835105dd161659189170aa1160e44d89448b031c443bd457f936226bc5974261963a09845ee89428afb2c7c4f68bd513dd098649d8b1c82ff2c4c261817f0ef1097658a824f048e0244103826104ba2cb226fcb1509be15ee04882068af33ad475b841712da2c722bbc1db030115d65918a8b17ba2a4a145c3c7051509461288b14851b2c842af828c8ae7156458f457190d21b122b7c42501a610aa2b6c73f162d15665548b228a9b07a40f5820281f72c641ba825f163e141c28080fb0a99154655289d11529153605382068a8714e42a28b2c8a4f2d34116452596220554291cb11022a06dc0c4452184aa0454117451d8b660964115407783d601da287c25503d2042c117450d8a1a143c103451b8a76151c59645139202242c1044511963a22744d28917154a13ca0b6cb0f0d9205b436244fd85c20dba279c93d163913ae4f48b1e89c3095412744df848e093404f84db84ae081a26ac8570916134e04480d889a33c945178f26899f25a44b78208899b1e4459744c784522d2411644c58a862c82261c775162512ee5908531171214aa174c2e90a5512e61748422896b0274103433d925a0cf2257cb170e761f1c41f44ad91920812255cf710baa3dca1dacf691ed60ed45568b1c8953205c4098b2e890f157c24344a78efa2ea43bd44a5962e219c3df8842894321a41bf44978b760fd20d7cb5d035d0e261c48b1a87b327041ec44939a9e3592247cd9904b6366a244c7330659121e193839088e722444a14463962e1cd44234455928a2c72229ca6708750e0e58a88710d061f141c1444f8b6208b2225c73b08831bd437743d990ea0f6221dcb210a522e6429642898ace0a22211c529164110867a9821f1ea9105e75a843b1d6d10567928f27147228ec104440f951e2f3c54a440d88d22e342324095812a2c3a204ce871d39101e778821d1de50fa67ba83e887e3201458a43ed9636159c1c443af875e3dfa1f4c3af1ef90f261e48b1c87cf28a45138b2e87bf129458d43338e661c5c19943d995ba2bc21ebcabd15722cba1eacb1903c2079447743d3963206940da88ee86170c2c4508b1e87070e0c58a43d19636159c1c543cf8f5e1bba1e1c3c316410f261fc8b7d07f50f1639a885f0f061df21e1cb130ace0ca21dec7830f0e2cba1dbcf250a223c9a1dacf690b7a3daa1d7cf7904423dea1d6c71b14350e963e487c704090e3618b8a8a87072b0438d87fa86ff21045e7884686fb) (ReplayFast.packedGroup 6 0x1c7658882ad021e060a389c03702e200c2386c6a90c2d1c2e24889b316391c261ae835f04051c1e021848d134a03640448b1c8e0b27644ed8204891b1c144d4848d16391c164d68b18851f0a3c44f8b188e073b0476184171d523a2c74a4701963a269427946f9962e1cd442786268def2c5c3a186b9056d0a3629f8b2109660a32379c0e11696036a16dcf011dba0b6a378ceb91d951bbe7488eaa8d2f3a4475246959cd239fa349c2791ca519de71f8e528b3738fc72c45978b36165a337cd9f1b69199e6cf8dba8cc70b246c445e59ae636222e4cd731b1d0afe15f8d6482cb05946a045999a4e350216bc1651a750b166938d3a853b0a742e48e6a853b09e42cc8e5484f309e414e82c505ae381a13cc2791c810a762f2829d0d2e37322f2c5e30d2a36da2f1c59d0d2636822cec2c90cce362a164c2c90cc635d2164c2bf0b3a359a15fc2a505923542152c165057e34f20b2c2a502ca34a22d5cb1702aa05cc2d58b108b9b1e3c0e985cc8b272c5c3a188690d5a20f21e7c74113aa083c38b86f7079d112e10789db0f8e112a2c8c8790ced155e572866e88432b944db42cf8bca0b3a188c5e30aad0a5e2f1831084cf099c65d82970b26333a152c267054a164465e43b588420ed234dc4210d351a6634c869a8ddb3c8479846eb9e463cba374cf211e5d1b9e7838f168dcb3c1c78a46e39daa162a370ceb31d8d1b667588ec68daf3acc76246cf9d623b12366ce871d3d1b2e7448e9c8d93397c73a46c79cc239d2362ce611ced1ad616c8e4a84db370413646ab9b8609b2353cd971b551a966ca8daa8d47365c6d646a19ada35fa005c00b1ab91a7e0058d5a84cf1a7c1338c9a8d3f325c65642a39f060a8a16acf8105450b1e7c18f86857b3e047c3427584ea351214cc2751a85002e13a800b1a8d09de14c8d2a84eb1a7c15e82d5058e09dc13a8cf28d3f0a64697469d853234b2151cf8505450ebe7bb83ae876b3d9c1da469b9eca0ed22f9cf610be5108679e84208d333cec210458f9e72163a2cacf370b1d162e771858a85bb3b8416e44079dbe101c2ca8eea880f101c77b45c99ca2166613c8e3c85b3383416c42d39c160b4a168ce0905a1165e70282c484f30b5c2cb85991c0609e470945998b3238822cbc5971c5d09b66e9826c8587374416142b19b9e0ac22cdcdcb05390b5e34b82d70b3637242e48dd88b37166c6f346979b661a566ce86939b0e199e6b886639ac616766a682c99a720afe0b28d24854b333414b41658b26059416482bf19d6332c152416582ca345a2c9ccb90b23325c654427f985609fa16fcc2904fd0a8e16f82a30b223e42151c2a31f310b7e16f85930b223e3a2c9c2a31f2d10862108f510b263d1a210c4211eb5163e2c78f4f0b263d122c7c4211eb1162e2c585951ddd162e2038efa85bb0b742ca8eec85bb101c77c42db85b6165477442db880e3bd216cc2d905b609e470d42db8b3238a216cc5971c6d0b4e16982d904f2386216cc5991c4d0b4e2cb8e3485a30b4416982791c2d0b4e2cc8e2485a3165c71942c5858a0b4413c8e1485a3166471142c58b2e38c2136c26d058a17246f042c58b3637ba161c2dd058617246ef42c38b3637b2158c2db056217246ee42b18b3637aa14ec2d9053a17246ed429d8b3637a214cc29905a609dc67782c48533059468d4297852e0b4416182b119d90a5e0b28d1884ff0a742c5858f053209fc14b859c898313044eb8b1e8bdb3d242b48f4a8bcf3b6c2408ed8899b256c4ab84cd0611167e2df85bb0b3d041e1078169025e041a2e2ceb51d6e15e42e2420d841a199c3314583963a25842c1458196261e042c04587962e21a42d645518002161a294cb1715c616b2293c255022a149c2904441841e110203bc20d00ed13862a88b2287b32c5409584e0801300241ec448989122c4a166c2a1059909f6002827c85e7083c179449f8f1e074c6648cc70daa03a42e6447d8a522c8211cc5630012127c2f6418788fa08e42a285e6830b2c440c28b55030d0cce4f08332878b0f14589437f86fe2c5a055c21101551a3e3bf8b128d1b200c58a468b90022c52343c00711011a063be8b128ceb1d9c58843f587ea2c72339c0011111087e10f8a6e8ce327ac58f422184422b52336c2390bcd19ae4218b168ccb20fc58b466192862c7232fc93f16390bbe00082ee852b025414a465d92822c7232dc21d139d196647c8b188caf23dc58c45018a022c7a32ac20f020d0fce1f98b1c87ef0fdc58e43f987f22c721fec3fd163912c610e84b087f70fec58e4653842e1cc21b6c36d163100c6105803086d70dac58c45078a0e2c7a281c503163d14162828b1e829b085c0a641ab83562c4a0c5c18b162119460c28b1080df000c037418183022c42327c187162106260c48b108a6314c4590452b8a562c82297c52f164114b62968b208c9b083c377424b84962c52126c24d162909261248b14849f093c58a4387870e2c6a1bac37516310dce1b98b1886df0dbc58c45338a662c82325c9ed163d19264f78b1e8c8f1d94588464591de2c62321c75f162119064f88b1e8c7f23c458c463d84722bb231dc8f516310e3e1c78b1a870b0e1458d4639951e2c8a31bca93164518d60048af08c532a2c5914627908a2c5a312c9e7163d188e54a8b228c432a44591461f951a2c8a30ec6cb161d))) (q (ReplayFast.packedGroup 6 0x200c16946b590061ad214cc827053123ce413827682cb09fc413816484eb209c13a469384fe209c40186928cc7209c13f86628b3b209c13f859c853b09fc4138803053a39fa16bc27f104e0b5a478c27f104e178c6da42bf904e09fc15f42a5904e09fc1524267904e09fc13342c9904e09fc1648d8e8d43002c35046998bda1a621dac5ed07691a6e2f6869a8b1f17b42c745958bda1652373c8290dcd1b9641486e485bb179c16e458b8bce3b5c2c548ef90523c0a185c8291e090a3e147830b163904ce099865480af060c02b81888b6716cc58b48eb963a0814473889109e520862478da6903f208440f820881bf126c23240dd81be2d0406e48e98cbe2f4432e48e7923a247c10248e595822176552885c91c703d410341ab83562d940d9472596220104156872491c32c741d8832b07912366590856702e2108a469c47f006e0362222cd9904e6366a21ec43d088a2cb2466cb19073200f41b9434b868a0d2c10148c7963a02242dd83f2918b2c8c3df8ac30c51230e3df8b148b4b11ec2d248c1962a2b0438d868c917f2c7423d83c890932c747468417109122f608e86ff045d20f658b87bf162e12944338bc1107922ee4e8875d0c9122e613f8827054a124c15f85ff1a6d22de1b788b5872a0e5c59648b385c20c7c1c748b18112022c27948af964215240aa852e915b020c12b822e907316ec41c48a3962e182431386ad074922867278b1b1ce239cc44fc5dd1cae38e4721436188f60d82442c3af0be60fa4442488d878e2e443ec860091170d24444c47f06fb0df4234488789360ec421248838406043c117469f963e2a9444a84ea8017209c34f88871a6a20ac441800a910f0a64005482b837e3482414cb211dfa130477f482799ce047467445ed8bda2c82401c827163a200c4158b188bcf179c4148b18910b3e24151488384ee09d23f0c7e116391abe357862f0ee522062ff8d2290872c4401a8541009b046c0c14033809a00cc018472d836e1cb23e5c8430f96081a43fc6af0c5e047a43ec88b114e19ca0e7c1cf144521ee0288b1a90f311ec2384877806a00c20a5c61d0296184a025c033009600c2439ca53098b131458f432386460bba1b3c3671625073e0e78a1a8da71b4c3688b2e90df0d4c431c49b0b811c3e58987810e1e1a3a056c0ad040d1fee7418e9b1d5a1fea42ec9d10c71204e409865887430e84103485b8f02082242cc88d0ce520e60448838839b35240e68d4a90af366440c8d9a90a717fc69b82c490933a5416fcea91d79099e653826684ff0b7c021827e908f39b4422ce431cad1e6e6a4879b1a95014e06e805301b1210e58e808508720f220dfcd49037e352a420ceb508923ada32dcb11040e1c8c01d87cc899b133432d8b2e83332c4c3888a2303321a0241fcf0d1e35053e589829b0e36053a41dcd6f1aed20e608d8226903b366440e8d9a899f3ad42678eb6906f05d40b5865c906b05f40bb865c9067046c282483188aa05e4279482f86aa0d3c101482d9a921e3c6a5482b9bfe0c2c70048299db21c2c76d48279bfe0a3c7004817913a27ca0a7c14f0d011fee37087030dc63b4437282dd0ff5204e5d38656901f1bfc588480d9992331c07480ef040d20267568ec0900b3b0476848039bfe0c1c700480180a2054a3ffc47b08cd054632181510c8d1ff60a682068ff71ba478287eb0ff33c443fbcf1d1e551fae34c8595075e17cc15e83e905a91fa6406820888d711ac5c384668fcf35dc6c647478e8e2c823f1c61b0409186627581930c81066e30c811e8323066c0c8868c82b318fc0ac86588fc30c2410488970cc112ee590854109750e2e2a0838a8fbf1a1430b45378ab614dc29945bf962a1c6c3448ac90b8515ce2df85728fbb2c7c2a48b110dfe295432445eb963a2adc2f547db909e118a3ecc0af0166080a183c28f060e2c723ebcb190a9201041b647d384962d7412647d1840a1e8408f473f8e7e06c23e7c84f0e6a21223e6cb110ca22d5c0c547cb963a0c0c21a83fc8f8b1f243bb877307491ee6260877e8f6f1d1415b47b5856e2f0433547ad9622152408d87ad02c6060a3d6cb110a92046c17c877b03051ea603b854d040601ec11347a3962a0954095824e8f431d0c3a082048eff1d1c589877d8e8a14aa3bdc15b04051de604a86128eef1cf439d82048eeb2c4c17887870f060f5a3b9c61b023d04c609886548e5702bc3954077879602bc03b477186de2dec1b9476f962a095c048824a8edb1cec220476b8c920784275476993a627541024767912619ca3b2c1551622213c2b6860c8ec714fc3a343f187e22ef434547618baa18a20e3c1c1038e0caa3afc2030a9a041a3aeca2b145a082233cc67904191d6626084b3163e2a9c30f4755854219aa194cb11037600fc0c24251969a0fea127cb15049e2d3c12841af962606bc19445598ab2187a389c34901661c4a3a3c52b16ca14ca2fec4bd0bf9134e15684d28e7f0b041658b2c8e732c743938723010a0f22399c861109a0dfa398c2f705dd054e01a80b302a600c2397c32505dd1cb608b81888e570ab403e80d88e530bec1774727836e06ec195415782ae0ada15dc2bb0cd51c96588854f023606045af81828e4706dc0dd82068e4302241fa45bd96320c142a7836c80ef024c03e80768ab315642de8b1e8e3f2c5409582630495) (q (ReplayFast.packedGroup 6 0x157c2854a8584aa08b2529cb170f7e294a220c9db08812a0e58d82e107a1096612c8253165929fe2af8b2094fb398c2898e6494f70f343144a798ae618da53ac24f04aa137a373cdc7056a371213ac6e704ea29bc69f427584ea355a537cd491a9634dc5b48d3494db39ec1e68e7892673c944998f2694d72c7c37f889d14d31894533cbe309d529862b98aa507f11b6e36a86db04111bc6378842294bf15cc31b413383d2132c0994a5d81120ab41138a5b96d6089252ccb1100860ab40c54707963218ec383865894a72c5c4328745056d0b8e10187d905c5066e465819a949b2c7c3388bd30c9106f635486ad040906e60de81b9165901ae10384db010e019e035807300ce02aa522cb1908ee0c1412f4a358762126c51a4a439a4616645888d531aaa06fc69a82c49483286478c4a3f8cba23a4240c481163128d619f8a34947b224411e86729477272c51ccebd1d7e1764750869680ab015458746318c620e1251ac47708dd28c658988710535163e794858e93bb08b45a6822e8397245c4ee41c38386072c1954a259b3209bc6cd4a1f963a0fec5a683fc93bb2a9440146a790ce0ada351c6a70d4636646cd8d911b0a2dd46c14999963e2a9c275494b934a245c4cf48b78022005c145832109361092401cb230c3e2f34311473f9cc639942ee890916311b9658c8543116d1a76589843708661c9c39f430b8d3a0c2a2c5c58b06150b462c586e485630ac416842998532355a373c2751ab10c2e18586e6880f0c2c78942d9880e3ae476742d385a6200c16c8e4c91df0b4c724479585a6391a203c40711dd0b7676982dc8f23105c58e84cf0f2a1e442e246f18ad22c82359c6b3161d13c609f89dc89db229c378406d89da13c403646058c0a080c2fe899891cb12fc4728b1e917722ec58f4721963a16ec39047378ae6252a357c7370d5d1cb63968b109437126c19f846c90bb21745914a1391ca2c8a3eec53f0fb9282e3ed8b168eff1dfc59048f78f6219a438647338e662c5a394cb23154a274454644b7896e0c94394476396420d243b142ed85da2c7a191c35106450d1e1a384c911ed249e49589269267145c4994551897a0ecc17d85508263132c09848e991d22c720d5c1ab16251ed63da8b168ee31dc458c428d851a2c82149c08b05250a461478290861b0a3c583830c8b33165c2cc4a07957e188a4fccaab0c4127c6561862093df1324265820293db1ecc30f49eb954a2c8a4f4c89d1631279e5918911157e2172191c4c90645279676882dc93bb277458f49e392222c8a4eec75d0dfa19c24ebc1cf0411273e34e86e48c670a9415f8493037e34d202ac0550c662c4a033c06300ce08aa4e6cebd139723bc76684068fa71eec15b40798fa62c52039c07100f208aa035c06b00e608aa42dc78510b51eee3de87bb04092726010801f1019271e4338b0e900b3ab440282dc8de31da4447867287530ea458d42db8de20b6a4e2cb170e6a219431344ad919612b24e0cb1103162d140c4435786ae2c6a4dec0f9040d01b6286822700da08b24dbcb151b06176c4d6cd8d1b4508c62dd808904611fe618587f8935300ec0dd818c89b7095426d49a7963e1bec275492592422494102499d806e0db24cdcb1715c608141d286b7056d171e6d485c71b063632122cb1b048a2dfc1c4499986420ecc3944997957e13824c9c4c90e5d215e42b881d0411263e087818c931b0ad41a6c34d162d207e6cc881f1b35262658c837116f20dba4c1cb190a7e13f202cc05900ba035a499c515040e28e449945ef8bae17bc10349819da23c7416e897d86163c424bccb1102b624ea4bbc851149a18f24b6c0890a21252e552894a92bf2de41fc495b8d721adc102494d963a0c0c4a649578112022c380413182d204c24a1cb170d72250a4a9c11d0c49253e3c482f0860f10ac5bf8428851f0c1c1478b18896b062402b84b4929b2c741fe8b4b07ed24e63d987bf1271252e58e848b01120fe24a1c123020a250c58b494192822c7a4a4c271064e251e5128bbb143d251658f8aa513a2250249cc939162924ee5888549127524064808b169287213c3bb8664928319c45db8640927f25bc3ae893d8006110c103493b8082060a27ecb19068213f249cc10b04aa131a49bc735162111ce58e89a508e524ce0018208925322ac339492793b21d9a48cc10f122b0ab411349139632122c3eb476791921d9a0eccb170f66213c30341d583aa076411d490f856a089a486c7350699241e24689a507e909461288b1692071ac4587490190ca1bda47fc9d1157e2a5a128c8650df1078e32c815903c608220edcac10c51074e6a48d4b03a6076c10341ad87660bdc12881ac91fb060c0518650814b089c052822a91f32c6417f83748253042c094865491ef0ecc19287308f9f21a43e748f594aa294429683411631015602a8b1a8b472c7c29f85a2871b2c8c560838c918f32dc13347ff85ca1ffa414cb1f11260112413cb1906d62e141b947eb963a1fac1f947fb963a022446385bb0fd72e2c1fa434d8d620d322f6c2170411179e2f685e7105239cc7428e6d0ff509de4138d3716262c4469181bf04ee34fc6a946e38bda1faa34ec5e70dc50b6e41485e705b5101e2f384068b2f209c34e427f9006165a13cc827100609fc13c8e5885a3200c16845e3904e09fc2f18dba85a7) (ReplayFast.packedGroup 6 0x275e75686e10e06273c34dc9e50dd225f478e8f2b0b2a1a6a3fbc5b716590bbe19082ee833306644eb46e38dd225f43fb86e296e3145428b820696df2274552883096db3c945178f268be73a5c7548a390be63af25b4c6a90cf12d9601b80308c572d4434b419b8c56066a5b1c8690b662f1c3044b5f956e13aa349c693053a1a545acc5dd1c712d5e241866c96a319dc34a4b4f963211fc1b64871913627ca24ac49510e118ce3198b1e93db2c8c55589ec84cb36641328d9a969b1e8c26f48a79572188a42cc8a710b12d2e3e1864d8e2a1932281c503163d05fe2fc8b13041218b40bf49c39a6a270c58948479c9e2c6c58c8e3b0bba211a4e1c2d71385163e4be858e968b21041038b439d6a110c75b49c38926220405b4635938618d2570c0550365163e78e8f0d1e563c6c2c7869a927b3ad475b8841127a133a093c12715c12cfe44e84f28dfb2c7c09f81410dfa22ea2a9cb1f1136154a3cbc5d509c11e3e3c7879704112cf60878132967736641398d9a8cab043c32a4a6d8422082245cc12d029918ce08d863288cb0a2c23240df879a245c06f47c19d6a10fc75b46cb946628dc59745f3882e3a2a1f4c5f307d118ce2b98aa50a0112ae53684ab0d9502de3e080b70c65179e53684ab0bcd1b9e3e080b711711b8e25586e28d2b29b434a42798f8202dc37382788bc702dc3e085e28d9b29b4366440994da10220b2c0b702c91a4e05b87c10d25198e05b87c10cc5167605b87c10b390b5e05b82d691e302dc3e088f0857f02dc3e082be854b02dc1524267816e099a249c7c109250b263e080b705911a863e086a080171f040058d6d1b010ebe25583ae87d312ac1f44b3994da3a0a59bc7c11ad52cd63e08d68944329b4742480b8e2228b451047e990161fa2088c1110ca92cce0938654910b2c6423f87d6853b1f0453680b71c9e0a7234dc4ab0d362212598c48f1b052cae2b98b0d0fd52ca63d78a0a964f001c5964b259b4a35bc2f24a95952a2c36552808916392c2e3e080b705ae124c41582be8ccf199c1584b09826e130a583cb23154e27b2582c54f03052a5e0898a9687730ee448b83fa937b18845f28a7a80bb01d402e89bc89f7128c14f44f789ee13ec1fa4af5913a2b5a570c1090ca90dae58c854f06d527e6591891713f1230e08d8a968b8f174c4618b22895712ac7b88acb1ee512ae2558b14838f364c2e341c3838e070c11d4811964615cc2ac8be70c4109964088265162909ce139826f040d1f066af81ef1ac1141e58a8d851b2220820f7cb170f8207bc58a41a596462c840d28353163506960d28af515c20f342e045038a0e2d6c2814b0389b61782580c5d1053d2b863118bcf162d2b4643488a293130ad4304403f807e0e644c4499d807e13f24c1c5fd0a5506960d28b228fab25f478e477b8916267232bc7d515f906960d2862315c62c5a2a9cb1f14561902175c48b05d512460b1877a87c319bc13f43779632081c01e8982834b06943d98b1685d700f41bb41e589b6081c043822e834b079448b8b1d079a2b840f781a5091602245688b1f05d60f24515811d162219041568af70a4e01042a98abb0302016c06b41e5922e2c7449581b515c207bc0d28b1903ca2c5c3d983a51642232c1f0861b12f6195a1f0c08916220ab4293883906562c7c175803b1456047432082270a960f840c0805b01ad0f2658f8a2b1281079648b8b1d01122c6448b8b1d079a06d457081a503ca2c5c3d98b01079216ec2488ae50cb2195c5d38b109603248c1e681b515f22c7c13e827116362bfe24d8947885a2d3c21741e59256232c1d28b16836b06d40f2894685d70bac58f42639b32098c6cd4afd9ade123c6bb89ac95f7046c57b4af98392079c4a34af7855a22b257ac49b16352bce2458ad095e3152c2964aef840a24943394aed8226041a575cb1b0ace0d4c1c24ae991ce2c72463c0b7118d07866bc8d8d152506960d281e1128d2b9e3ca8e5a90672c7c2a0883295cb046c52e47b18406024c21247af8f5e1ec41024ae1962a2c8c3df8b1695bb2c74234846513660f3422a4ad7963a269422a46af91961aba56ac5490a592b4e04580890cbd28865108bd7144521c623a84688b7f2c5443885be95a32c7418287fa8bdb110c4b485ec959f2c4401d804703012b3658b87b30c0d2b161588da31b710ff6562862880d301a4103407187ea01c41fe42b18dce0ac213fc6e704fd0b0e37382c28d571b9c355426d8dce09b2349c6e70d250a76373829c958f2c7455584f288530ec42128429093a08ea562cbc90c452aee58e820706560bfc1fd4ab38ae6188a2f6c5ed040d246e18c82ee87730ee448d8b1c95632c5c3a08586955f15042974069885e01a42124aad96462aac488863895530d4c3fcc56708751b2e7218e5d11421b1474286cb1d321b3c75689cf1d821ba44f287f90dc5228672e88a086632c8c48b833095472c8c57189230c512a762ec8ea09077369c2e385db10752a5e2dd8226952b15cc553822689831304590479f9a921e7c6a54a93891e368a3edc54b0a7e18922a5c54b10e62c62128c7a5162e21941288bb50fb52a46438871b100d05267318e6502920e82347c68f0d0201542b48384951f19d4323cba70c8d2a3608e89d106b52a2e4268855165d123624689a50fad2a2600282088f9f2b8c3d987ce950f)))) (q (q (ReplayFast.packedGroup 6 0x29e053822494cf02ec1c247db94ce1f6a608c20705c2013c1c84aaf82aa2aba5fcc7a510ce18325b1c17117f124262b38c0501760e12409c81316311eee429882b0e5d165679985948c8b24245974601963e1bec516864a8aab1eec35343a9963211a430084830c8a15541d483888d2b2d8c34a4b5f80a209a2033c08300cd195e7848b1f0a9614e45d284ab16ea2bf432b8b5e8833107420c8384981f1dcc606c05504892e3e4298d7b0a0e2bf45c74b95944e28a45ca44018802100c1c24c0b80aa184a56ac15515a9302615a80d88f5f213c3d78664935b35dc4d68b7490a71664397885315952ff60118bfc81cb032c072839097ef09545fb4c078ada108a602c56711b22fe42114c038ea21d2c2754bff87b22ffa600cbfb09bd2ffe26f8bfd81ea10ba519ca331e492fee027839904892fe60b4820297ef04642634bf580a21c4a238c49b08e12fce3d9884f17d92fc648b83cd10c52fbe3108be70c3d2fb63328bb30c4d2fae59189d10c052fa66d182c297c704541034bc784f22e721a5c34b0405242e3ca8bc68bcf396c36284091c86395c2f38be30956398c73282171216133a5f1ce5b0d8a102472184ab1cae21040a485e687e30fc458a468b8d121a2a5f0c75d0ce127a65918ae313f115a62b48b2090eb3c247508ead0dc221d232dc01b0032007432d48fb9ce21b3231fc3e10bb628f22e1c9e90c7d0d3e44e88fa82df2c44156893a829f2c4c58a871b029e170c0b7868c83230d3c177416f82de0642510c81d088a2882593ceb7088e2c9a5efc149042229f25eec47f1435073e36681ce97b7133c75e4bad9636393c2ee8bac94471efc31c4633954a18ca026c2ad0099073e5ce89d68323288c0e781910411260e4458349015e02cc4c14b5786ba12f429548518e0a200a2dbcad910a2189a24fc5b716ad0b1e5878cb7093d0a8e16382a28e03224438045898cce16241584bd9892214aa5ebcebd05b9291e5238a270c812d06589886916812f564778e5a97a700ec0c24bd19d7e0b725dbcbb714f9065e0cb82088ed30f9c5978a470c951d9e58988650e8618bc14d465582b619520f1c7690ece08120e4c1c90411064e2a585490a821904275819303c52f36589871b029e1a043c58208967b056c59e488591fa081a3f4cb190692221216ac7a50fd21fd215ec2bd05a921d64e7870310e92f2e2f982dd0dc51e3666486db198d1e2e3c5878d165d2f2613382c4978f396c5d3ce7116691bce020847f01b103863778a3a81b7038406d86f3011617aa4ebcb3713ad2e7e6b78d770b922e9a5c8ceaf1d8111d623a84b083af35240eb8d4a96df166c59c8b639c9e19da51ecd6f0b3a0f8459888f094432e7c6a4478f9a921e3c6a546ab919204ec51e44ed824604e427642d38d560b4a136c26d05a51ad635586b4875f09b435a42c7875e0b1a15ec3af05791b3651086cc966f288474d4b3594423a6214cc299166d09d613a8b36858736fc1614acb9aaa2cd22eacacb0baa2c5256ecbc71629051e58e8211028e20c2206c40d15b92cfe23d8b9094eb29d458a46a78d4e2c5a554cb3f163916b62d68b16937b2d8c58b49b796de2c7201fc03f16311dee3bd8b18927326f459147cf8d621f3a467caa9164113c60a084f0886310e42e983b10936024419384308397072c59141ad835a2c72424c1ef1271211e1ab88ce89af130426b425184a22c5a25bc3b3096d198e42389b68be717cc42441e183c226da13fc66304fd2f1e6c2850703c22e3e6de8db905862e3a5dfccc9198e2efc40646cb8d963c9a478c8f104fd2d565aa8f24946728cc793469b939e3b0434d4bc59b46199a423c84703c1178e08e82268563178c158487593ca1b8e78c8b1f1e121344371463590ea18d2337c4930b91198e331848f0cdd2d0631784c285bf0b7c16e4b278f822c9c2e2464f83122d04327427784ee2cd2521ca4316692ce67378b3897870cfc43148478b12368a11ac8470469127e249849f1a9519ee6648cc70cf62032353c1bd0d4d23de34188f68dbf332466386dd0dbe0f5a5e0caab16452ede10b81488b13176c6c2449f9a46127c5884517976e09fa28acf251e4e105428b85150b112efe00286da8f9b1f340c5811d09d52a4e5498b148b5b219c2d64bbd880e3c725dbcb870cdd2ec671d8b191636393c2ee8b50975f348c5888b131a6e06fc5c94bad9cae2e724e3c9c717571acc15b4ba7936e123c6d14ba59d6a3adc21fc43f088e2cb2582cb1100822c125d1c26f0299127e24980b7093e352229acb15058214d25d0cdbd058517b622485ec8e5f354c59a434b86961cba3d8c28b0f6123e61c988f8973f17346a54b9d9cda2ce25cdc4db172f081c041822491130cfc444467b842e1b6a106c67b04192e56140875c97270b142494b9181120ffa5c7c795056212aa5b8cb6b04912d565b88f26845308a45aa822a971b124c6bc4b8b821e062a2b7c0790ade136a5c3c4930bc92e161d88b83865610ba5bfce631cca1cfc4828b2e96fb3ad475b88410bd92dee7228e568bdb25bc2f64b099612092a5bccea916ef39b411acb391d2903fe1198235084903f607e80ff03112cfe5528b3e8333053c0cc48579676001442b49b79af226da592c039030526de6c189b71b1a2c922bdcea9139910be217842b063a15ea5bacdb905612dce2498d791b19) (q (ReplayFast.packedGroup 6 0x9062a5853283c32adc0664103916a150c1ba406986a601a206acb1f14a21bfc1ad406980d22c3a068cb230f662b8c19840cd963e2944535406980d2078427384e3097e0a5c24d84f9162a123c6c280c309823d74591856700ee20843ec8daf0bfa2d8c71c805102a600cc01880e51a42136c479827500161a941d780d5033e35bc2638d7b03de36443b085751b4e2afc5d08ea10f2a0344463885315fa2dd41b186b10f6a0a8443483c30472299c13481a905522d2415980cd0482081c055843d020609121b1c567093638e425f80c30fb213a478584dd1e4a12cc78c8ec907d611b47458f330d36100475a40d5922e247c48e83cd0eee11b45f980d181aa03420f0c06909820a3c5918b1f154a250414b849b09f22c54061856700ee2d8c51781e1122e16145f7879713fa07bc3e387c90bce2084047807b17f60da41b1852c86d31dbc58a838f048a032c10384db061a29d20f0c4f9162a123c6c2829700d21e740cf8d6f16462c7c3cb80c307ba208465b82670b2e09d46bd8d911b4e1a843528daf17420b4c5528bef03de023c29a807b0bba1304147894109c2280478c8ec9132e3a845138a2f145228b4268807716c6126c7ae856710c623d44448a3509d61acc7458369162a123c6c282670b2e09d46bd8d911b4e1a843528ba105a62af40f78f0910aa1d5c65386df0d4e3484373885303c217945ba83e111de391436388a108122cd43678ead139e3b044f28f330dc50da63fe87491e6614b4690854506d2214c71d87950cae0b2c27d47fd962a2c8c58f8797154a2fbc0f7876f06fe0a843d1824705c2106c1c745e796322694528833503c50f7627c829700d21e745918b1f154a1304147894109c22c647998e4f14a213ac6c28b15091e067c6b786a10d4a36bc71c83af14023c6476489971d42289c2688f091eba218c1ee8e8b196e099c2cb82751af636446d38ba10f2a179c5ba8afd10a634843ab863d0dbe15ba3cecbf116450c360ca814c852f13e458a806901860a5c467807716c50a5e5918bcf163e279c750828f128a289c5178a29145a13445528f091e662b8c7648adf15b213e458a848f1b0a01a406184c11eba159c03b8bf110c636bc5b1885d07ba14b447a85d514021b7c74584eb1e32047437f8d6f0d421a9414b8ad517ea20841b48d210a9a023c71d8cb711e61a9c1d7826704ea2e3a14bcd85162a123c58f86ff1ade1a84352811d1e320f747458daf1e122c8c7998ae31d922b7c56c80c31eba38e418683af052e136426b808f03d232dc133859704ea35ec6c88da717421e5435384ab16ea2bf43dd8ca702c91a9e58a8eb5127a133c2e2840504aa1c7c0a68281109a21843ce86868adf099c2cb8ca702ca393c3dd8c130bcd13e659187bf00d2030c260860315c62c8c5f8886314260f2c58f84f596c6233a25cc49b10c60a2c028828488832fac394879703de01e20cfcb230f66041e5558bee81ff182c0b68b9480cf136c033820680d32c3c0cf87630d4e2c7c1478b23128a28bc4e889f1132e2a940cf806903de307c24d856700ee2fd425c87970882013c07f811d09d6152c297816903420a2c5ff40ff820e03fa220c6a716462c7c0cf8bf500ee2744552849b0ace110429944b997e22c8a220c28f0ace152c1b184eb0722047405d875e833f11043538b2300d21ecc05e81ef13e2307c24d856700ee12e4027805104060bd426d856f033d12e605e856701ca0e1405d87d916c6080c297803309f213d425c456f89f213d426344b989b6131a0cfc52f0342067c127444196322c8c03481ef13e21a9c60f828f163e25144cb89d114a228bc1ad811d08822fc459144418f2e041c24d856700ee03fc1c280bb180903fe24d804f00a20a2c1018bff0ade2ff405d8b5d01fe065404887fc80d3159c60386a713e2275c5f682b50882159c2998b2317de2aac03b8573093613bc27c8909164601a425c8aec94cf039453381a9040600cc5cd4aed957e15d2484c4f909de01dc24d87610973159c25c8909180a013c0c7819f05ea136c0a68b96817b07a4576406992123014467804f031e067c05d80bd05ea136c0a680688c2318445d9860e81a3034411249d797e22c8a457c2030a9a2bb2410c07717ea080a220c9f10d4e307c6c28f5d16460a3c2b38b1f128a2a944cb872913a218dc7508917123a27fc22088e7163e25144ff8441037a280478c8ec9157a289c51484d113a22a947848daf17da1ccc5f9859310aa300c6b78ca71a6e1b7c6a5848f0d42231c14c86a50b2e35ec69f8d910f76208457e8ba116ea0b4c4778c210bba1b1c65b8b0b0bca0f8472288a10d9a3ccc45789d71a422f1a610cb191c722dfc7218e4f0d8e228472b8f33039d307e591860313c2277c0de883c8d4f159c60386a6983b1aa441e485196462a9442846a7961e2c8c58a87bf13e2180c4f089df0d4d276e58f8a510dea276c1ad49f19646159c57188d9084605a4145886284872c8c3df89f081db136c0768258847f090c11f84c69837071410349b184aa26c260cc04f0711262615089889363095c1bb463d936218f260bc0e701da081a60ac6b1137e12b44a54b7993962de475e469b9c86228472e8b350d8a3ab436686e10d35243e52d890e87d70f741f582fb0fb211b24cbcb231222265a31ecad9154218f219acb1911960cd2609cafd16e9) (ReplayFast.packedGroup 6 0x1ed2249c5fd115d0e1e59084b30ac214c214bcb1b070e2e2419d41d396220ef439a81d31516191a0e9cb110e6a0ef414b41cd9a92352c0e98b110bfe2c4c0e68c1a83b72c8c3df81da88831efc314441b96462afc551404d809a2c42200cb11055a210a1eec1bb009e06ba1e1cac10cfa201a158c8c70b2e34fc39782c509262e7c6b7859d05622cc433343ab9c76231c2cb8d3f0e5e0b142498b9f16ea28f4721840087431acc1bf403186a600c20f0c1e1163d03061d28760806300c458740698f460aa46004031806201a42608603162a030403b84bd16c62e642b3852c80d300c460f8b1500d2064403b8c04866b2414322431f97ee019a188c53d0566127a186c11b12290bbe591831715d909a603b8b62839f044c26341cb87560e820d3cbb10d2d033e1c480cf0709065618f850a82a72c7c44d83c881830304587410b874a187a060c10b0982231c2cb827500162c7c5918aa5066a1774784803100d2159c23f81cb162a361424780770d4a36bc0e789971d42030448b80d10c3e35bc3e387c91af636446d38ba105a6054c18e832116c632dc0ca8b23122e1ac458f8a51134a0f74256873d0621065671d87e9119a1e5469084db0d8e214c2208afd08222dd475a8e4311421b343678bad166e3ab476082d100d21fa46908d6f163e00c44cb8ea11b5e13046538b23154a3d742b388f50aa619ec79986e70dc6179416e83e1176217ca0a9cb230216130458f80310182245c19a847f03962c540e7849b194e01a413487e9119a34840a98031163e0cd45918aa5122e187c0f78f33162a123c6c288c70b2e09d40688d6f1af636446d3800b0d4a36bc5d082d30bba09a471d87950d8e214c57e8b751c86228436689971d42126c7ae856709b611040488cb71822085c3d1849b1e122c7c2b38e4f15d62eb40ca81a703422cdc6a48d3711ea3ab42a986e10e061e3416886931795054e2b382a881832c7c01883350216130423f81cb162a265c75084d109362c8c5528f5d1e1201a42b380c117e22c8a060c61f13da188c0f785d5018209a45fd82a909b6110420d8bc281832c542478d85118e165c13a8d6f1af636446d3800b0d4a36bc5d082d31d92073c78c8bf508fe177471d84ab0fd223343ca8d2110a6222c65b8f33018215144318a3505163a2c047815284d32c7c5918aa50062187c0f78b1509360cd42b3889d14a20d6c4a28bfb15d60aa408e8a2f09b611040488c110f4604ac18641cf8996132441040c1994e231c2cb82751ade35ec6c88da700161a945d082d31c761fa41b687951a4203043638853198e2bf43738b750bca390c1f088a10b36073a0e5c1cb078504be04a8c0a82172c7c19a84dd164600c40348567093611fc5fa84d9162a01dc13488cd032220843af812f02160bbc48b87970ede0aa410342ef866a2c7c26c8b1500ee126c2e083c7180906461e3819084d32c7c4e88a5105de0d6c1e3826885df2c7c52882ee89b311fc591803107861ac441e43c396460f0c41e83cd09b11376018806917ea307c58a81e90a9a0a2c0c844d98d66286a26bc2ad0de50aa61c982a88973102436744ab8a720e5c2d444a190360822236cb1f0dea2754275443d94c62a2a176c2ed041110065d68bb11d2a1a5c7548ebd05ba0b642c743eb8256081a1e1cb23107a3074356885085df2c7c1778a8d0ebd0e8e26d83a304b10cd658f8b1914a20f0c4d2889d066a00c45918bf107bb2c8c58f889d0b0a1ca44a289d113fa1aac1d243c3963e2c64528889d1e1200c4764886316463d741e683b1154a3a2c1e184c113da200c4d38b151b0a123c1ee84cb09710f7678c899709a20f247508f331b5e35bc71c8b19161e32dc133859704ea002c6bd86a31b220ebc6d38ba10f2a1e342b743c390c60f1c1e58c048753215431e43638fb2119a1a7cb1f0df628b42be4311981e186c1cd834e85530c741c74031961e0aa41b18b2315c62f3c56f8ad906220aa41b18b2315c62f3c56f8ad90062233c25f817105150c4658c8bf5196e0c4425f828a862301a43f48d2111e609d4005826710a635f43518353163211fc4668bf51c7603242608b23079a3ccc7648f5d0ace2c7c7848aa513ce134442e8a131d422ae428383b10796175414586b51d162d8c04784cb013201ec6d788f50a5a3c645d085530a8a14e43ca81530dfa1f743c68a27145e0c4465386e686231a9c56e41539b0a2c5457e853516ea12ac5a18ba5059629d2066c8c710a500c606484c116460f347998ec91eba0d4c2b38b1f1e122a944f384d110ba284c528889d019a3a8455c8b151b0a0d6c2a98601148e25046b783b10796175408e878d145e280424786a11d162d8c78c86a51b5e14b4018808f01321a9c65b82670b2e09d46bd8d911b4e2e8416983110d66054c57e8b7511de12ac71c85dd15aa1b1c69084090d9e273c37189e51d823ab459a88a11c8a0f842f28ca70dcd0c4658f8aa5019a123c6b782670b2e09d46bd8d911b4e1a843528daf17420b4c7458a510aa62274300878d09a23c2476488891c721e542b741538b2e214c3dd8d211a7e1d243ab84a11a6d00c606483cb16c6126c1a985670fb20a2c41084d700a200c40a984d900860c441d44369856a243a1b1c2a906a6159c46c842302d20a2a198c931126a204a154cb2315c60d4c4314297951619d2134c11d0ebd))) (q (q (ReplayFast.packedGroup 6 0x2c64021883b023e04ac02a8b1b035608e40e0810280bb13541b6882701ae116c29c805d0256092404a84110e62146428f80f112bd037630f8559161a0372214c91316210dce01c8b13163221ec3894337962215240db818484bf0bfc1b941d191722bf45cf81d11b09086629f8336842b34dc14c88b91afa071c2838d7903a320f45d7418783de2c5c57180fd0fb60f3458e821b0432122c1fa40fd922e1ca2063c213042a1faa01ccb19162e2b8c0f785870e6a2c442a486b10c0e0ad43a281e903d60bf401c80c708ee2c743dc856e818f1dfc5928b1e807307a40f58b19162e2b8c0f785870e6a2c442a486b10c0e0ad42c98ab1067a1d1417e877f0f7214b4576861f0baa106c2b98187164a2c7c3948b1d15ea0ec401c82030002037406380c30cce022c109825f0b4e185c07e8189012a0744214403996222c6401c89b50bde1942592cb110a9217f408d8b2495e72bcc58e4b67906211544b3820896af21a458747d390ca1f4a38ec71d16212d265908917079a21bc58d4b47851e1fa2570c5fd0ec51f6e59189d1160d131626287da955f15cc2dd8b1d122e24a2308c105095a2aba1abc35706822abc58c41b3962618b43c282f081e303c405c8ae10c2106c658981b1168e06ca536c79b14da0732574c08b01122ba430b48218c8225042a5882116212cc6588815502dd238658e847b11c1249649287b68de729443794b278a820e1a088c2030bfa0442585c3cd0762284c58e4b0193f63c622e1cb19134a170a06cc65f01160362459c8b3040d243e487820895eb2c741d88086848f2dc41234aed83de18a2379c6f3163d2b7620b8ebc95ab0ec443c4ad1952a188a55dc1ef0f6620e2557c73d0ee52a8e1b385690a5d190e58887770c852a3659084cb084529ae15a837e94cf0d245144a5795620cf2217c49b085d127619e8b22853f127414f4839855a20e208bcb11022e06dc25547bb9646239c4f643fb84e2277c355407f80fe0fea373c8c70f7502de37380b7162128fe51f828f06d926d6588803911f9260e0a181410f1a2c3a40ec48f103a2c522cfc59f16451da6102862f0fa10a6614c8d4904ea23cc6918d2116ce352a26ecb1908fe26d2034c0691635040e1a0810287cb1da458f43e387ca0f8a1f5c3eb16250ac626e82b086970a2c1a542c993062c8215fc2bf059129566028b208caf195c5214087810e2c722c4c5410b110f761ee8b128d371a6c59047b793a61eda154c2a91635291e5f98b1694532b545904a2397f62c6a503ca47163d16de2db8b1693e32d5c59049e795ea2c72207c40f164518063008b108753295c1d440bd897e02f2308c611161d20061aa880093af2fb458b46ab82461aaa4e1ca07164526ce00e80190399269e011801f039926764ce8b208e3b010438e4903963a0bfc21a8a1e8eab240c3aa442d8ae62a9c586891881832b8c19e80c081972c7421a8a1f019610b24cec35316351416195894680af141402b818880930e3c0248384932f2c842118b610a65257e580823a90a70e6c10f40dd81ba2c723eec9d1140d195e2cb8b2110a6195c3ee8d211a7e34d42b38ad48883110459142dd94720b723ddc9c30f75250e06187d890c31534430493585c224c2085c10b164524c658d833b168e0e3a494cbef16450f8e14783e30bc613aa48fcb1d01120fd41fc80a501ea019a48acad1162d0e2e2fe838a91470a844518b0e829b09540db814c9187046c2dd8a5b1185243e37d88ba8ae32c3c31786ad0ae124260aa8b10815b1ecc553863680af015c05648ff963a0c1439040dd85ee0fd203fc353163501d658e847b00fe23fc06e83f900ea238a47fcb1d08f601fc1fa43eb835e06c402783ea810f021c47ac43907f123c60f787bf0f66148458a48d980822c62469c7d911a6080a462c5bb008922e632b8a42916b2c7c37f8aa70ed51ebe58b8ae30f66250c3d7424396462b8c491824317ca2312457c7051645226e3d98aa70c7115be552856e90c3076c58a485196462b04511484395c628d241dcb1d091600f455d43fb9636126c1424229810e08a21d9cb1d07660bdc1fd482182aa14b2401c5730c6d131652a84c48ffb2c842a5852a8fbb1cbc2ff8a428f9b1d1458b47bb9a6a2c4c5888d210bfe2e4a3dbc89312511eae59187ab15820c6a3d3c9d1163d1be658b87b30df11e7624880568ebf2c642a48019003626723a4cb1701f6161a1cec39d04b11cb602f82968e07022c05246fd97a6081a379c6ff133118060aa86008d97152c29e40fb8e8a14ba038c07101f51b1e08e86ff03111a9e0aa87b716251a6e2b38aae8ceb2a9c49188fe8ccf2c5c3d08586854f2c4c0aa856707b908b6153822c8cc70ab426d8067022a131a326c7a70c990fde58e895f07ed195e2cb8b131a6e34fc3dd464f9aee141c6c9883a838b1e240e28b128c8f0ad40f786648c8b0154142463d9622150408d872302aa12aa300c5410e5912064d984808be714342f3c20709b622e2164c8c70b2e34fc3978d790592198c158458f899613243ec45898a92152c1ad8b188aeb2c840aa854116ad15be5918ae3122e187a2aec07702661c222a9ca011e3114f658881bb00761f3229dc16b02ea23a229acb271d6913e659081550aba13a629d852c89cf01dc24944dd8b3a162226ccd8511e112f63658f248957193c588449f8d52) (ReplayFast.packedGroup 6 0x119c23786b3016602bc5878cb707be2b841338b1f117224241368ba1160a2bd44338baf109e1bfc52886f306fe22d4449877702ce057c0a582d4858f2c5c0ce805d058e1acc1e68bdd16350b1e5878cb704ce085202ec9950206017208fcb11109e047a10acd37053222e44848daf042a2c22162c9d10f55098e69f82630e5d017669b829904ee24246d7826d1742017457a419d96422c5c0ce8735058a2c3c58b8ae3033a1cd442788690742222a162ca47161d06760ce88c7148506765908d2311e609d46d7890904da2e8457a8ca716220ab44638d23058e0b140ce8d3492731a8c49c4b09974209b249cc93904d92c166be850695fb2c546c2848f0d492be6133859689af2c7417284d695eb35f46bc81c68caf2c6c6d783af15ea24245908341118e195a57ac275053223cc69a86d11a412bc658a8d85091e1e62132cb151b06176c3cc426384ca26cc3cf826295931a245648a9095df0c042d44a8f9b0a2c54005848f0d4924260058d7d0d451d062b9840e8b7b00c448444ab93a216f20dcc1b9095516763a085b289b3167426c495f951e2c424a6c54912bd217e39a874509762c42225c717089507f642f81fc8c7f11fc1a4846889b318fc26c407580ea11ec0294907963a10d44a6463b84de1a322f4cb190c7617a4147890680af03dc02b4a398dde28e2088c491022114065898b570d0103de07b850095db27fc3244add85421ed2561cb1d0762240a0fdc1fb07cd2ace147889d0fd1169624d85a4910b1acc1bf462796220bfc2a488848c1b189c5da860c8463046426d82309563123c1f04aa99d1a2c743778adc952706fc58948ff8e8a17d233bcb391c9e19da42bc9b30f3e215a26bcb1d091623fa100c07d09ad07f610081ff03fa07e43c18a8b0d0d125e55f889a81032c7404084968cdb0efc4f58b1c88f32c7c37a894111260812157c5b9055e11e433647f982aa1fe2542cb1f154a281a536c2ad0a4127a62fe84ba81a32c8c0688be713d129a618b8b22896f0d7425b4a5f811214721a7cb1f14a20d3a321cb1102460414528861b0c85291635982b69033206412d8b1492cb3ad44b28eb68d93393c58d86c50d922d643ca44e98ab613a2515cb15049e136c1cfc39f073928a634d8b1e8d170cf41c642839636126c141465d95861a2a279cb1d15522a94279419d96220554020854914ce067432842e982aa0ba42a089d1163d18ce58e82610cba0a3c3194a238f921c324dac3bb163913ce5a384f28baf2c64020854908fe0d242eb496d962e0e94333435196360c841a8495f892214b21a8c3510709254e5898d350bfe23e249cc64f174101a658d849b00d120d6173883510b50c962b089ef064a142a373c6e70bc906c60d88b12926f13042ea840e926b0d04511480f95e22c82120cb1f0482265c407887a924b06dc08a8ba286c711ec1b146c58d8a393c72d491b918e0b1244cc28f0cc114be59085490a5d10a658f8899145610a2486ca9316e923e669f872e885310a458f48f5921a2c5a454c08904562aca452c9d1083511562dd8bf681b32c7422a848101b1228655389d10b790fde58d802100460fda03cc0791611223e045896c90ff0d4c590487b94d22c7a41dc48b0f5d209e32f88e9168d207e35982ad126e29aa231cb1710d2118a405c8a5111e2bba3cccd911b4d0d9671d83651c711e4e6a48d4b0f261e6459745cb8b962c7a3dcc05506751ebe5528b2a8eff0f3449c477b8f3e29b2282c3b10a090aa624d82a887ef126c1fb46d18da22c82389c7bf0c6d1b862b98b0d07e91b462b38341145107ee0fd86d1172903fe07f8b0e8c97128c5964605842205b41708c0c8b9704744a98be50c9516f62ea8636836304ac0db81b084fb232c43f41b591522be40da827c8b4f2c6429385490ebe23e410345a39642157c1a9842281df03bc06b451f90162c4a28cc205095a249226acb1b05c215ac60c88b284bf0e4c12f447796461f1c20d44298c822ee4325432f84aa0cba208c1191509027604e818c87ff126c5c243f796360cfc49a43ab8baa297a1b9cb1102362c12131c2630b96207a17acb1d06560fda124c0e9010a035a11ccb19091601042de421383860faa0e8c2f5123507060448a970c0906b646a8a9b16cd04360868b32807f2c642a48341007d06ae5178a4c830f2c7404288f4823f1bfc3214103925624b458b87770f5d03c61478305163e03763ae89d10ce1031e1a087f880bb231c5d740399632017458f803916261c9401c8b13162e031c58e80311635031e58c805d163e14fc0f481eb05fa0c143bd8b1908ee07a40f582fd163e14fc52285bb060a17f42d1821302320ffa02ecb1903d207ac17e8b1703de27441b982030ade2c7417b842906e607a41728b1903d6080c23b8b1715c607bc4e880fd01ba38ec6d7848f162e1ac4571883d1b0a00e469b829916322c4c0f581e906e6080c17b81871ade35ec6c88da717421e5423b82e503de03f448181ad0872073421b8433018e3a344e8841b1d420d1c78c84d1082e002c35283af0f6a0a8400082fd1eba2dac4968991130e1ddc3238665194e02243f48af306d2231c6908f090ae616e440181d10baa2dd472188a11cba2cd43628ead08121b8476082d10dd201747848b1710aa13445718daf1632112c37a89ff0c92292465b86df0755017619e805d1626)) (q (ReplayFast.packedGroup 6 0x1d8e00c801b029111ce58e807708e513de2598762892f2c8c4e88496870f13dc1c349a388fa163c44549a196462b0405644298846203c21d84c10851255e54481cc8f5726ac3d54941934e2efa1b5c91b170e2ac211ccb190082122c182823917020daa27fcadd162106e627f81b8917f2c44690879b168116f65918abf1559142e59085bd119d08f611e850a8387070c45f447188f61f641a984708cdf19bc0fb490b8cee3a52417cd3f134520963d98b22843f361410f8b1490472c6419f839916691e1657c8a930f0a06fc690880b1501031e5918ae3018e1b4458f8b110fb61cec19e46758f662b8c33a4785971a2a023b6c353171d1cc65ce88ee8e0f0d14398468197aa0dc226fce4309bd087e5c6821e8b9f2e3433745179aee29ca280c82f10c5137e4bb8b3685932c8429f82c8896f2c8c473819e88e712dc5b144518bba242a056cb2313a202b2208c9d50ed90f662ea83d909bd0f7e5888203092210021cecb1f0a1a2b2a04ec11501390e6e58987850b9d0e1658a8d85091e145a1b8cba7113e27a2198c48f13590c3e5318680843f36340fbc48f158900ae6b78b2a805328e44e54025962e05cc0128b2315c605c4589834d161d009658b8b2315c6058c58881710052009c012802b0022003c105800d02e60ad44278b9f03de0e9441188250f7e24ac58a8ba3163a0c3c59183a5125627645d18b1d154a103c15a889501b207cc4128823109a2154571821f111e2944464894b124e3024469870708a207dc1388335052d087e552892b112a276458c847f11a622c44d0821f16350c3e58f830f119222444a5831107be2c6c1fd83850676156c2b1839d0bc2022c041895708e615cc20882e103960cc2187cb1516362c7c58c853f163a2c8c495884f109a215415a8b1306e2277c1cd85730e822af455c894100362c0c5a7828f116225fc4d0830f0ce60ef45318a170a0125061b88b7087370dc442782b5164610445b8421f96322c4c55e83d707ce298c5248941043e0e6c3b84ba3811211ec6044b9f82e22c5c5898b2315c605cc2c38b0e8837130420d4b9b8bb23a847544b99962e1ac44de4b979642004c007815b11350936150886504992e565888541022d2e4e2308ec884cb09946b7864e971f2c842b38996929b390c4a64b89855a046c2a089a982aa26a24e9cb1f13a619c232cc28f0cb1129657184a4970b1214234459b9c8a166a1d6cac107592aa658b87b3141528e651c8aa884bf097c58c40b18062200458840a78162029a3e6c7d9111505ce0b987cd16250ca658881550a920ca25bac3530abe14ca53eca7d1632177458d414982922c6a5b8cb670032020c1bf82b516052d9e58c820705c22cd25abc59912a6348a59ac47f16692d1e2ff8b4197922e1a114c257045129ae69a8a6a96731dec5c34b3793d2393c72b4371963214fc1b84aef96320e4c577437196320e4c18083708a1712b442c820482ff2c4c434873502fd04b6096850a8aef2c442a085768fef191c11244d388f6134a2d8c5b10fed2b2e58f84b30a0528a626089d1145129be3cb8b1e8b3316643978acb14de246a438c2090eba21c259ac03d0ee1084e1098b12843f2c4c3c38af5043d2cce1f081cd170d2cae3378ac512422ca62478a8e93471cbc4158266886b126c00e831d0a09084e21c84350425267e4dc89a3133d2c965c3882b0bc924c6190893085532c6c19f82a8961306ec0db83fe960b2c741d887ca95eb27dc4ff8680902f294440b4ab7963a2adc32f4ae98f6a2c42570cb130e862d0208fcb1114a2047a55ac9d116450e9e1ce83a709b50e8e5d086c8873b0e741d145f78bee216a549c8c70a0d186e48d8b86823f186c08f46539032194a547cd83170d1ff6590854917b114263fe8509101d129658b86b10949113e5968259089d2a0658a8d85091e29ce6c68be884cf099c3978acb14de2f22535caf91a7e2b2c4a98d231791299e4058b8d1a4617fc5498d2092731a8449c4a438b92231c3518507161109061208b208c0b181458d416595f205924f4ce73166923be7398b368d9b39cc36646c591de1b124bbc8ef1cb91e563ca86c4929b1e5472e42c39b4a0b0a490cda516e90a6614c8d7a92130a646be400b8532002a13ac2751af5231e13a8d7c8b9309d400540b7816e17222f2c0b70bc9202e05b8d788b33231c2cc4597918e165a133c2670b310676528819c864b202c1024015802a0c9245cc10515d113162628b1e916722cc58d48b595c63052452c94d1641226e4f48b2088f311e452647d38fa62c5a3b4cb29162d0afe0de876885630afc158459d8b3a2c5a274c4e916411fe63fc8b208fbb1f7459147bd914a2c8a2b7c56f16450cbe1978b14815b02b459146e1954a1b82063c0c716411eae55a89768de71bcc58f470d94ce2c82308c1210c2103f607e8b228e03226c59143fd87fa2c8a237c2a1012a185216ac6830f7a1c32163c6b314d5085658e86af047a1c04102419d8dfe1d7444e8ab713e5057e46489210f6d01760ce8b1700ba2b8c4638b0f0d62085202ecb1716420174359888a80bb2c3c58b805d1b5e2c840ce8d3705322c4c16387b310ce1d940af853f0591057e58f8aa702bd0b1e547826d17422c1445c8cb704cd057e4e8885080bb36bc58b8b21069211fc0ce8d3705322c4c32b8e3b079a01741638a8114e6) (ReplayFast.packedGroup 6 0xefc3378881016d13162688428877f07dc2524081963a0efc04044a59b06363458a8ac514422caa251c59716ad125e484850688fb0c0c3fd42eb87320baa239c355051503ae31582d880df03ac037428185020822131c4730b31061e6c28a9304c61e62081ce8b16ed00560818015030e106c412418788fa2c440c38b1f16362c840aa85410ace17d223ecb1b161e213c59187b302062b8c21a8187119e2c7a239c82b11f105a6754813d16ed0596133882b02c9040e0c38b1f0206142c58d4103830e2c840b48103163d05a658a87a51642061c58f8b0f10ce2c6c2858353119e2c740b881690eca1acc3ff447186ba0af221bc6ed08520edc78c44239e1a108a21ac56d13ad0b6675e82d8880f101c3754433880e3c7a214c97d0dd5108e4be8f1e880b3abc76143e99d5a1b621eecead1d850e9e2e486a4873f1a8435243878b921a8a005c00b0d450d8e7ae869886bb3d741f4434b8116185a18ecae316450abe2528b208463006c11840ff81fe2c5a153c12511710a7e29f84c4815b1744056411f820a047a134c39f074d091e011843483ff2dd459041f983fe07e448288150952144a120c31d1635088e1dd87068437183458b41ab848e2c5205bc1ab016d07ee2a382ae83731ae430841b18d022c6a0d5c5991015031e0638b54830f061c590416582ca1cba0cbc4090dad061e00a8b1b06a62c8c24b8675079a218a0a8c95f02a2065a098c4c10845045e35888670f69031e3b18b50815b0b2c14f4015964202b42b08b23002a2a9c08b8b19018e2b8c4d1888b09ee0d240b481710b1e02bc0c38240818f2c8c59080c7161e045c58c80ad0ac2291c098856d1345061e147834a82631ecc358847c822f005406386ff1646274455380ad03722c8c06380150dfe2a9c08b80ad0ba62c840d8813108e606ac134413196422c8c08b80ad002a031c0c38ae3036211ec1d880890dfe274455385d3070e1bcc0d5828f0fd6086c11181310aba0d8a0dccb1d1692205c500870083631bfc4e88aa71692205c0d841879636031c5918b0f148e1cec42780150dfe061c32189d1154e2c843d98031163a27a4437833d0fb506c65008700830f031c59080ad02aa2c9c0f08b1d094a2c6a063cb21022e02b406384cb09920a9a063cb110eda2c6a00ac0ad16422c7c2598117026a174c2b0818702d205c414580c70a66005427341878ac210ec1ae835f09cd005600a84ef1325031e5908171163e045c1ae84e6815b2c8c05680c7030e2c744218b1a830f2c840c380311635031e58d80ad03622c740c38b23161e291c39e856d0f662c840dc8b1f154e27444f4886f018d06e60c38b2316422c3c05683410ace291c2b6843a8363061c59080311635061e58d80ad0da22c42056c0ad1635040e58e847b076201dc05e87fb0e120bec1b140ad83622c745878b23015a2c840c389d10205061e59081b1163a06e458f4103830e0ec44378ae302062c1a0dcc5510762233c0b48470830f1ac40c341b1815a2c840188b1a8163002c57e40ad964202b40588b1d076221bc58d40b196362c8c0dc8b1907ba274444e8a85154e13c478481b11e662b6456f80ad1d92348c4798b21162205540df8e39161e045c3d98daf1d42159c43780b106a61db421483b1079a2c2c7ae8821126e02643c68e8b196e36146538267054a290c3c2821f0f2a390c26f84091d5a21d43c58b6f139e09fc3718d3713ca21a47608eb512ca24f42e28345080a07ec38f884b0d0d06e65908b11022e15d40dc43dd96422c4408b8b1f0aea06e658881550802139a0d8cb1b015a2c840d88b1d076221ba0d8cb1b015a285c4378b20830f1acc2d240ff8f4216ca056c1b916322c442988b1b1642159c5918aa70f6627445718b0f0d62168c58e89e9022e12ac3d58155030e1f6c056892d1256261c55e8667036206bc15082c10596015415d877901fe0c1c5268433086e146c36341b9964614c455387b313a22b8c5908b0f0b462c744f4811709561f6c496892b0cce2c6c588854102aa2e5458e856707560f741038b83120e128c24c85af0b6a06e22d1c7b301a114c65908b2316222c7c2988155172a2e2458e808911c114c63d980d088fb15842d581030eb211f2058c0b1051621ba252c3b10b46126c1a9858f10f1045e5918b15161e045c42784a5164214c458e83b110de2c6a298c0311635045e08b89f9163a2c841d8886f1635045e4fc8b1516422c445918b0f15821ac457189cb0f3e26845918ae3163a2c8458881550f66150408b865b0a62130453d8a7908f61f2a4d0cb1f134127e65908b230f662c544fc8a390a162c6a51ccb1f161621bc58d49f995821ecc57189f89397159c58d41ab963e04d40088015156a06aa4d6ce3b1089255e59c83e08f572b6c3d5479f8f4a219c15d42a78ba62c6c03f8327093601443d841b18762126c15381b117051e463cd879f12ad1e2e75086d90d9e3ab420b8e8b09bd0d162bc8965068919ee5ed89ca8a9f25a433d84d8868b1e2c3c842f9868a0be21fbceb51d6e1d8c09e85ec8757024421c830685f301042a782f9169d0c7618e83f6836f08e458f418788f60ec458481bb036e0eac0c389ac942f0f340cf436189360d824f4c3c10c3d27566c6880b12822e324d6c435040d20666cd88191b3126ae0118021029104f609e813f14f905160a1814514f9))))) (q (q (q (ReplayFast.packedGroup 6 0xa444e883130e020b3c2ea88890f9a14ac45286b311ca023c03d80990ac6282c49d82b905560b3412e433f962e2c8c0db87b301a109465918b1716422c6400a8b1316221cd44278251161e0b1658b8015162621a41d0888a84a32c5c59181b70f6603420dbcb1d076201c658c807116360cfc4314071962e00545898071162a09445888b1b0f4a034416281b716391bce0df8404820f0d8c0834071963201c45e18b1a8ceb2024313c6e908cf27941b187d5020f1bcc15e407180e22c8c58b87b315c6041a073cb17002a34d46918cb7179229ac5898daf01cd10164228ea1080901c60388b2081cf3614073407196362c7458c8071146908e658b801516261cd442783a108cd01c65918b1716362c7433a8239163e01c43d98ae311420eac3138b0e8ceb2c445918b17002a2c4c3e78b0e80e32c5c58c8b1d09162c6c1a08b23163a2c643d98ae30cea248c58f83050a7e106c40880708c4f2c5c3588015162621a458c834109161ecc57187cf0a522b345888745056a01043af86271225109e5bd80658d0e2d645bb40638892109c032806301c51fe61e6891714351f2e0c6847380aa253a235c46b08e60df23e1cb190fd2010431347ab826e129a3c5c1c5177d1a7e58f89d90d3d14262848a010c810cbe58e8e8d16ee0cba140c6d3050110163c5813f07b90c2e7458b1d0dde10144f2830b14761baa1b6c54b06d91e7e342851888ef2c446908b4687bb3a847458b1d10120f7423b8b7c8f37134434945ef85fa17ba3c5ce8b09be21140b4ce8b163a20241ee8169099d11365e481f680af2c7c2a0811b00ae20ca073c90d0f1620b45b94085810a113407380aa8f232e445cd8404843308645904785996e34845e488bf0f091e2e65b826713aa2c3a3c2ccb7161e2e1c4a0852e820f2c8c48b81068ef317f4086c4910219069e7458b1d1c9e38ec4228b771d522f5c0d38bd08af32c4c75a8eb70af225942e2896f12d2298c5e6476f8aa2124a265c4cb09562de2161c4df0812273c374836305860af2151c4df0812273c374836305460b0e1ae869305861f523b6cf190d9d1d964ff8944895726ac0a284ab12ad1d665bb84ab07c11cfe44e8e3a8e5f10247548809139e27345eb84708e3f15ec3714471884611c22bacf190dc511c637584711e320edc2ba46e3977a1bb41b186e305451c1e2c586ea8de71a4c1ae4009957a0022238c40708e11bae5de86ed06c60af4371c35d0d9b1a4c2ca86cd107d11c61b1869308e11b66562885703ed1b5e21186928d9f1f5434946cd89a23c2a005c6a500151b1e14c800a8d73242400546a584c624220e2c119003e006c28681c483ef173c0fb8a8f124112ae4d58763167512a6750841716361774340432f8dde15b425441ab962a04ac19781ab03de12aa0d3c4cb034d0b0e4f2880907ba132c16146a39b0a2c5424783a6894f129c58946878b36242a337c66f153a1a1a350c79312d61e3a2c0c3b71e3220fa27bc581175217e2161c59b12163aa2158c17309ed09e60fc8b7682cb173c16140b79ade059405b41f9856213647228278827b04f40a281f8838b006c00f81c489ef2c5c57184f6871b2c8c090838c84c7165c13184a28d3329ac57c882e8b2b3cb42ca43b59e560ed2349cf2b0b291a2e722897686c73ccc1b143e991f60fa2343c6cd07d1102620483e88d0323ec36746778d9a1b3a337c6cd0dad071e5c681c68ccb19dc477465f8cee3a5a32ecb9d1d2d196e15a86648bcf1a4c58d43bf8bce2c7a0b2c165077d0bbe1778b2286030c044d8402b82ca00aa30dc8e90c3508c6011823086ef0c041bb44a189422c8228fc55f0a3d0dd61ba8b2289e313c45914187830e2c5208bc117162d14be59286e685f30be458c411f8246047a0b2c16514cd0936248852e80f3093403c462b8936121a30dca3f0cbd0c8e17b83228c2f013c54145f78f061e1c2fb416582ca128a308c329040d183658e83b105e906fe7508417101100ae01581bf016d179e44e8aa51041172659185c90c5112a620b8bd683b7076c59141258ba6157c1938049170503060928105018112862af84b3132d0536095814c83f3398c732873f03f212a42508b2e8bbf2c8c55f89d1154a244420745c997ca1882191c3bb064516d658e8aa50bbd16be193804888cb126c23243ad862e0eb22d6c68b164516ae2ea84248b47069418d42c596462a9c16242df9d42105c16f457589a22c7a2b6c4171721053608a814c8ad72b7c31a4565962a1efc2df455d8062348a0cdc19b0411147e2b485670a3d14c66908b111c722c643498b51134e1e6c5ef402180322c54010876f16ba2d32056c5650159146e32e8b14888b3a8440442ef874a0bba1aacb150ba61dba0e2c023038a179a152cb1b0ad601441aa8282832b14340ca8206816f35bc69085991aee2c4405b82a5158a11146b78b2b158a20743c8422d84a608b227bc7bf0b5911de754876316ed0e4e3fc835316410dd648889c286032c6429f834106020e4c1ba43d593c211da1c6c1250f860e321d6c3ad04090f4e1e983d514390eb645583ac89e32a6c45344ef974e0dc44d5876316762b12252cd35094a2c4a143cb13099e0d1414344c9882e132458e44cb9ade21045a18b3309932064512893c85872fa459482c2894b2c4469085ff0c35076e4e881da88673c3c21943bf894a) (q (ReplayFast.packedGroup 6 0x21c58a807502620ab404488c3163e2b8c47880fc82632b8c48b82ad0112230c58f879707fe2c6a097c6cb04e5033e1238b1a810f2c3c0988b1d08f61efc5608ae301ee090c0c48b1f0b92021c1218131163a11ec57180f70a922b0c1b940879322261c4bd807501ee04c458e847b0486062458f88670d6202243df8ac115c62c6c1a985670936029c04380cf025e032a043c3730a96021c58e804f06561652043c3ed0bb6021c0b881cb0cb10dce0c48b1f163a02243df8ac113a2200c2c680870e4e09ca0c4c2ad02aa046c2a0847d0e720622139c2ad02aa149437e42438f7e0e5a098cb0f15c6245c1378b1b06a604c20c1c801163503de07b8801163503de1e68b2315c6117c174826f162a0ec458e83c708c20ab40aa828b0a9a083c087863b152a2acc2b783d10f922c3c30089a5095a26dc58d81930ace00c44078441030501d65918b0f00ea2c5407b8b1f048503de03a8b150f7e219c28d868906e62b04571859f048600541568541023626a420d86b1124603dc139822501120d2c58e88b507a90dce03a8b150f7e0ab40aa8b19161e0dcc03a8b1504850dce58f8373072d01d63258b1f00ea07bc20d81e903d61c2434d8b1a8c9701d40f787bc8c7700541568b1f0a06046c2a08493135201f45814611855a055458c8611022a24ea308cb190bae18421e8c9e711b20362172c88f0c0101d658d880106a601d431d8b1f08e61a6a03ac61716362c8c4918abf002a0ab43688b1913a2223c29082e5015e177c2078b1d0cda01d2172c01516362004591888f12320ab41a982030bbe2c7423d82e5123e0fd4027805901760f4231dc5730c4b2c8c57185818b022c8a30bc015055a2c7c281811b0a8226a418f4601963201042eb8071055a15240aa818d0e4622b401cc0391645140e2818473162e064458d4503963601dc58f83530a0612442f881d08a072c7c2a083530a5503de58f8541023603dc4194473963e01dc2fe4191963e150408d82ad06a600944008035080202cc5878b13031a1cd443b886908e5028658f8b2300ee20e457d8541055a2c0c103808b116223ac147820b0bfa064428180a10221132e6b784ca8bdf1bd446245e99636159c49a43dd96320d04466433f837e0f72026c42d057e010c02641e7867e079c4b3879285db1784112857303de18820a3c14705d9113e08d8311089d079e19f86a081eb298407a86e08013299400441df83ce077c31245e395322c8a2e1c923164516565918b1d0bb61dfc1fc458d96461efc054877f14c111f623e8b1c8b03248c3ee43c9963e27441e4454f8932192a291cb230c46187c0f785138baa2b0401044ab8bfe2c4a202cd6f0809110602180410b8501ce1fc805300e6238a216c7e3057d10165bb84ab084d0ff62a5826a87e3216c10487110ca50ed630b820685632c745db814912ba20c433085730e0509de5e281b084df2c8c5608440815302a4591421b8106015a0c5cb23085a1f720abcb15091e36146b78af904ea2bc420241178abe2a32054cac10e25027e59187bf1582245c57185c88137027c04d89dc814f2c8428b80a9014e2c4c43287bf09822b8c4ef89e113a2256c58f885f056d02a60538b13015202245718ac10f7e200c08b873516220ab408a8a5d044a09bc2c641178f7e2b8c0538b13120202a40448ac11006219410d82b508820cf438a8b4b023a08941b4863a81532b8c3df8ac107fa240431b892b125a0cf43f987a10c99029e58780a706a62c82053c7bf002a02242c0886715c61ac40548ac10bb616546c180a71e4a028c05282170262045c588811502ae0894291818b1382296404f826f006a2c6471c854f11821a341f888730e3219f43418a7b14fa12b46d785e90a26393c1588ea1082e28946b78d2311e609d43cc82770fce2fa4562894d108a1cc4404839f0d6a1e543408d37134e245c7468b2116ee180475482df1e12162c2148cb717922e1c1f08b510d2e0b642118693076a0af41ae42b190c2126c49841178f7e2b8c08b41319642159c15881308bb716ec3d388028b2b09541128115072e2c422c0c5171641153e00a8089022a28a440180a714ba249428d4517876221ba054c2b50cd5028e05180a8889b099c5898d350bfe1132148c291139911de0468027051510161338516874f2c7424582ff12061ebc4f44171963a11ec3f540a9815208920b2cd6f15f209d4535864f1a6a2c4c5888d210bfe2f240b240e3821e1f64071404b86be05c40254397962e2b8c08b438796fa2db433a42e3874e0e1c2ed8d6f04e9016e39582e301ae124402d8b8a81df00ec077416f8e6a05ba03dc04316220ab403d8a5882df1d140b74395962e2b6442a89c4867f25844b1878e809b2c442a0804c830b2c441568b190082152438e88fd0bde0612189c94d1d162c7475088450e620fa42028b7713ca3aa4185858b0dd62d444e68eb51d6e2d0c1a28d4b0a9d0b3e58f8a4d111e178a166c089056616e41154015802a2c5a164cb11055a01043d642b98d2616042ca42ab96f60942148c4271d51097672781b084a31cc45ac8664836f1a0444f8676811f34d423b8b1280f72d840c0407180e22c645908251067e17c41648b17002a2c4c58c8b2300e20f340db8251067e0f2c59085f116362c3c43483490082152423f836f072e0e543af87e907620f1c2eb87b3163e) (ReplayFast.packedGroup 6 0x138c02a8491024e02ec101408591620a3c05087e880a700fc58e8b23000e1ecc3df8b150f921f1c58786b115c6014c04280050bae140c4d284ad0a2216d44db899f088616140f9897112e6164414940859646001c3df8b150f6600fc58e805300ee00845898b1b09360ab43e487c703de2c3c43486b115c601d403189a5010a2c741568b0f00320844041825715f62bdc0488067163e04742b98ab30b6a112405580e90c2a27443168be0810b081c0428573154a2c7c0c88541061a046c18880e30bfa022c263822d009218cc2ad8563089e09a4076843f08e9021603a802116262c6c24d803b00062c8c00387c70f9212b43df8b1500ee00fc58e82ad161e21a4080807500422c4c58d849b0076000c59180070f8e1f24256803f163a26943df8b1500ee0ab45878ab30b6a26dc4e88193010a04941fd8321085a1e72092cb13009215a406e842d09da05fa080cb1f0a82046c071804901ba15a439a842d0bf2277c42c8215112208240bc8ad681c712b41fd83210922013206ec181159e1cb2042c11d02360372035cb1b0abe16ba031cb230f7e2c543d98077163a0ab40f78b190fd2152423f8041051e1d7c1b784fd00ce2bec57b80910ae62c7c08780630416080c3cb88b680c72c8c3d981ef0f7e2c5457b810f15f62c7c03b849b055a1f241d287050002188c24882030fb2175443b80d906f6018a029cb23000e1ecc15687bf162a1f243e381ef00422c4c58d8b0f10d21ac44df88b50ae2187458c83a50a9211fc020800109fa020c57b80e901c500fe59180070f660ab43df8b150f921f1c0f78b1b161e149c0298085116a1fa42eb803f00d50216591800715762c7c0298aa51e121ecc0fd87bf162a07bc156852714be11ec65b8af9004229ac5498d350d72123c6c28d6f0fce2fa416986c90f921f1c7278b1b161e2b8c03a8ea1048e021424d83b1082e20340928daf1e322b144e884d109c21e5c5ea81b7019e0ffc2d38149000603dc1c28b7b05560cfc16886e906c60af41ae86930faa0b7c32e8b511c72152417583ef059e27f44ff89f715c2078a035c3ef00d503de65382d680a7001c5918abb1e122c7c3d987bf162a07bc1568527196e2be40108a6b152634d435c848f1b0a35bc3f38be905a61b247278b1b00ea3a3407b800716462aec58f87b30f7e2c540f782ad08f61f240108b1316362c3c5718075137e15c41d287051386057c2b9805281ef3a84123849b0762105c4068125097236bc78c8ac509a206c40df82d10dd20d8c15e835d0d261f5416f842707c2329c37340cf8756095c2ea88a8810b091c6a48d4b1366075c0e681dd07fe136c04880850ba22cb2029c2290b4d001e0108b13161e2c8c098802116462c4c5878b1b020203dc2ea86b110d22b8c35382bb0f6a181c097861f157e0624591802116262c3c358886915c61a9c0808b1b01ee1754303812f0c3e2afc55e81f503da15cc3da82bb1372014c2ad8563028e01dc0c18b1f161a2a941b48171163a0474147847b07620eac0fd8a61030a08ec00383e480a72c8c0108b13161e2c6c08080f715c601d435888690d4e04bc30f8abf0baa126c0298b2315c600845898b0f10d21ac43da81010d4e01d45528b1f0a821004239874880a72c740678049064206ec23d857310d21ac457182bb154e2c3452e810f00a506ee21d8b1e819f04040108b1316360ec41d5847b16462b8c58786b10c0e21a43da86a705761f0c0678b0f00422c4c358886916462b8c35380750875033e58f8aa7019d062630e81470ae601dc0c18b1f161a2a941b48b1d022a11ec07783fe830715cc572811b08022c741b485fd154a086a0a3cb2315c62c4c358861f0fde181a029c7d900a504be5f38b2281ef21a43588b2315c618842e486290ae62c7c4f089df0dee181c10280f706961fb408d8368820300845898343164503de5718a230ccd033e2b9888f01ea2f8c1b440bb82c602cc43b4087962610f40bf407586a62c6a010c0211645012e059804a804300545718087162a02ec58e8917019e15cc0808147002a2b8c0438b1501762c7448b80cf0ae60404010811514da223c3008b0e80432b8c0438b1501762c7448b80cf0ae604043cb8021156627440978087162a01d407b80bb163a245c5718797019e15cc00e85d713ce110c2178b1a825f081c09780311635051e58f850315f618f40188b1a825f1c8c1568155025d033e05d8b1d122e01d40438b15030601dc57180f703122acc5528147002a01dc4ce82ad0236150424985fd135203f40e880ce828f06ec08e8115021e080c08081470bae0c644f3844315fe2c6a0a3cb1d154a27443388a2d0b12245c58a8015055a019c001803b028e2c6a0ddc015055a06ec5b58b0f05ca089a0ddc4c703de03f20c4c0bb163a00540438b15055a2c7c281861702362dac11280830c7a00c458d410183de24a2067c1ef063d02ee067807501ee2b8c0438b15002a060c03b8b0f055a02244618b1f13a207ec23d80ad133a055458d85670936091c0c4804f09b602ec0f7854d064214144a3838f022a04ac0a682250ab204c4080869c83132c6c2b3801507da0d44134854d110504c657188690dee295a05dc22f0a42043c1958505040602ec50f40cf80ea021c58a8015055a02244618b1f13a205545598aa5019e04c400c81bb163600c40974131802a))) (q (q (ReplayFast.packedGroup 6 0x27942c581111c9e126c7648b210bba32dc2f3865d1d5227343718f190abe27bc2e3806b1166281407f857c82232c6403d8817038228147458f19080a1c7a03cc4f109c21e5c55e89ff0502205c4f9857d16320a3c29f85a915de0e6426d8a7508de01e2086cb1f08221bd4576410185e61c5c3a584a681ff157c193850d025903e62dd830508aa2cfa077cb1f13a22a9452889b702a6243a074c47f10460f7458f828f0eca1382072cb771c9e2112071c5ff0f7e0e142cd86870cde1e444e789e508520d8c15e835d0d261f540358f18808f0d8458e849b111211a406f8b190e1620c2003cb21000e011c43f800d002602bc2324047964221fc08d82ad0a82001c01d804702b617c42804047831a011c05d85fd0a5503763598b1681a700f41cc87710b52120444c40cb81ca11ec1f980f901a60e42061c05300422ba2039c0a500e503063088b108143033469a8daf123607da04ecb170f7e219415b4087957e29942b54085963211fc1bb407b963e29441ad407586961782037c1ef0f79018e2148423020d016e1d28b2280af07a40e74053961e1ac458b404d8dde0b7201fc8450809008e58989590bee0c3c2d04021962e001e01f8b1b163211fc3af807116462b8c011802113a2076c58a804d007e2c6c58c847f0ebe01c42eb802316462b8c01081db162a136c4e882ad00821524003809500ea07bc33185730b02188c2ea8077116e092c248809d07fe018a026c9290e5215cc5868b1d01fe1832010c03f00e20ab458c807508fe2c6c3af85d7164600845898b0f10d22c7c0c8811b05f205bc29481ef0f7e2c54581847315f601f45b3810d040500fe0108b13161e1ac45918ae301da0ab458d88690046001c02684c117ce27444ef8b1f00a612ec08d885f162a1a9c5cc899b157629dc01f853b00f501360108b13161e1ac45918ae301da001c02b8b1d009a1a1445a404d96462b8c0118057163a13c40cf89a504de2c540108b13161e0024358804d01da118405980af055a2c6c434800700b6015c58e89a500462c8c571826f162a00845898b0f0d620134076845b08c202cc0578b1b000e025428885b5136e1e5c065815d116e0c1c4b687d90892043c03d405b963e11cc2a0811b01d2217c045808317560e84319816102ea12b403d899f074a23ac11e8087000212440c1405780462c8c571826f162a00845898b0f0d620134076846116a602cc05782ad1636001c04a80750112015c58f87db01fe02140f7816100b6001c04a8023163601340108b1300ea2c3c3588b2315c60ab405780b304de2c540448057163e02140b081ef0fb607ec076846116a6158c2ad855f00de19fc0af8abf0f3e147c3d081b5033501be591808904de2c5407f82ad048e033c103806f0baa03bc207825304762982037c03b110e0c1c1bc838103aa01bc11d405b932e016c2308b53164616040c589430dc1016e12380cf040e00ec0508937116e221c13881e30d5e016a050c5730dc2030c3d4408596462b8c3ed826f162a17243de85590baa297445b810f0fb1015e2fe8084809b04045918b0f000e2c74026868507aa22d2026cb2315c6008c58e819f134a049458f811b055a2c6c0108b13161e21a435880c113c2277c02b81050e8618bc46586af009a09f41788a530d4e010c58a81ef14ee15dc28180a080af2c8c4ef8be709822c7c08d82ad15c621a43588317074a0e0c3538aaf007e1ed402b40c196462b8c0118b1d033e26940928b1f0236150458d8191055a00845898b0f10d21ac4003807504de2c54281847300ee03b4060808b010618cc0ba807b01ba0004464854d092204444a58137096a1b0c55140dd84de2c5459183a502161a9c30387b5030503060108b13161e1ac45918ae3024a2c7c58d802304de2c5407680770a06126c58e819f0236150415680c1020a048c2c988cb0d5e038c15f81ef0086037458140c180462c8c571826f162a01dc0928b1f1636140c0c88b0f000e02540108b13024e000445b80c112d9049e5918ae304de2c5458e819f134a046c2a082ad162621a42a68491022217841868afb160612d42b9874100061cd447a87530eae20dc0858af507e2232443e407b962621a408281230e8618bc46586af057e0bc42e6807a824b2c8c5718023000e1f6c0ed8125163601d424d8ad4824b2c7428885df02d6057414a86910aae0a4a080cb1b093601d456a40ff855a0454478855914b903be2ea876103de22a2076c7c70b3900ce0b1803281d32c3c0118b1b09362b8c0108b1310d21ac400380950236217c2d9837f02c21f1c1b480e30b561d02065c00107f61244212889b14dd02162a088c30efa26f2029c7bf0d0603fa01fc25701060bb2011c02116262c3c0118b230261008e0108b13000e059c04a8b23161e21a44c88995130e0f3448b892b12461f1c58e83a5057e11ec044862f00860ab4478860b09a60924077845b0196081a003c02116262c8c00387c70046261c2b8833c80472c8c00387b3055a1efc58a87c90f8e07bc0108b1316362c3c43486b100ea00fc58e80530036008c4788255022a01f42638573010a2c8c00387b3055a014c478808b007e04540f787bf162a09542638573104e085c58e87c900422c4c58788690d622acc279897f12ea15c40a5861d074a1c140bd81c90ce5021658f808512ea2694246861305f2) (ReplayFast.packedGroup 6 0x393c2134101942a191426140e39d162c4c434807914161cd4294887f01d22fc456c8adf036613dc26780f900da2c7c4e88aa5089621740a982090cf208143178ae11482038a07ccdaf1a6a329c3528b130e6a21a42518d6f0c9e2e8449c87331d9206cc2ff8f251e4e13445198415097a28dc58f89830da6145472786c9000e348405081b1032e273c07c867f1376187207ccea11012279423889cd1d52109c65b8a3c80db01e40748b130e6a21a403c852909363a2c0368f1910fe3b240d984f7099e34d45908ca70016128c2ff8daf15be2b645f8886f01c601543178e4f01f21acc35481bd0d7e1af431f8317041e0ccc38b8343199232dc58c8e39051635bc1e2848f05ae0ebc05d81f71a42059436281b1108a13640cb890b061614c45a88d8516fe2a6c42840f9962601b478c873510d201e40718e4f0c5e34d435284a31b5e118c5058d6f0c9e24e45d086c901f22c4c4348a0b1ade118c15a87350a522c8443783cb078e21fc5f88f191d9206cc27b84cf094636bc1c18679091e05fc53e81011b0a2b0438d82d50d06129c0458a910e9e1d4412d85e103d21f643e6846b090a0f4a080cd350d4a193c5d087e7158a06c40cb89cf0dd20d8c15e835d0d261f544f2880917223a842138b770fbe0f84422808b094a38e45cb88d281f3040410240e996261cd448a85b3020206f2071cb130e6a21a403c85291d9206cc27b84cf0b2e128c2ff8d351b5e12241788a31037a2c546c284971486118c5058ba10ea635bc690848f094a02841f086c504ba065c4e786e906c60af41ae86930faa27945c88e4f084d01b6589873510d201e4294887f1642157c25981ff0876126c193886f00fe1914035802708ee1224518828b037a025c23182b5162a282c03685d3150d01e6589873510d206cc27b84cf1642329c2cb84a31a6a36bc0f787b3179e1efc3e383a51ade245458a8d85092e290c0de820b0c5e2b8424782b510aa1f9c5d0835705e204dc56287510ea61d2c3628d21094a0f8403c8b1f1e16038c48889171d423b2403b81c11d1609742048809139e279407483b71e321b8c727829081d310a41b182bd06ba1a4c3ea80e90f163c62074c9171d9224447508b15091e361458985ff1a6a1f542118f19139a0d540e28ea9196e052413c40e38f8e06f41d2820b162618bc5708735179e245415a885516420d5c43482f10ea21d2c3a98d210f7e2c543d9848f1b5e36146b784a507c201e47858b1f09461f9c5628d35092e2e84345891b0b2e290c3628789026e07bc27b81b301c61f1c0de83a504162c4c3178ae10e6a2f3c48a82b510aa2c841ab886905e21d443a587531a421f243a782bf0f7e2c543d9848f1b5e36146b784a507c201e47858b1f09461f9c5628d35092e2e84345859714861b143c4813703de06cc07c8143082a03a4357849b1c9e01dc76482ab16f607042fe866f1d16273c213879113ca10a41b182bd06ba1a4c3ea8f190abe171c0358355022103a6589873510d206cc0a184151b5e2c542478d6f094636143f38ac51a6a125c5d0868b0b2e290c3628915056a38ec2cd86650cde38ec00285dd164201dc07481c1063e2c0c745857316b6022c04180e50be60b9c3c88f1912fe0b44764862681f31f1c0de83a504162c4c3178ae10e6a2f3c48a82b510aa2c841ab886905e21d443a587531a421f243a782bf0f7e2c543d9848f1b5e36146b784a507c201e47858b1f09461f9c5628d35092e2e84345859714861b143c3884d03de06cc27b84cf0f1a08240928a7717ce28444fa8a0f1e323c9c0818e3b0b36199433780f91d4218d4184867f12aa26ec4df8b2f108e088403b88d102ee070421084dd106904961088daf0f7e2c543d9848f1ade2c4c39a8869094636143f38ac51a6a125c5d08b21194e18bc1788753094a0f843458d211236165c52186c5056a082c5e781ef0bfe04944ff8a051e32049c3578e4f00ee3b241558b7b038219bc74589cf080a1e444f286e301c232dc2f341278e822fdc0424125979e084415a820b0f7e361458a87b303de2c846d78f27024a15cc5388bf712920b840428b210c5e0d5c10586af0936393c1c780771d920aac5bd8a7f038219bc78c8e8b139e1014374879108cd04962ee8b2106ea188c7508a410d02040c07c40e3963238e4357849b0b36199472780771d9219bc0e085fd139e3a2c213879113ca04946d787bf162a1ecc2478d6f16261cd443484a31b0a1f9c5628d35092e2e84345859b0cca1e444f2866f139e2f3c0f781b3164200140a18145082a2d4407180e1063e2c0c3718b5b010617cc78c41258412084409283b716aa3c643b186e316a20382092cdaf1a6a2c4c25187bf092e2e84590859714862c543d9848f1ade36143f38ac50d8a038c2148363057a0d7434987d51e32157c2e38111838a0652081c8db11ba01dc0e0883081f317745908e3b0b36199440482d10dd20d8c15e835d0d261f545eb8ea901d203e4081407996261cd443482f10f0e04dc3df8b15179e07bc27b81b3164227445528871028601e4589873509ee2a9443481b313a221c44c182111b5e1efc58a87b3091e35bc2518d850fce2b1469a849717421a2c48d8ca70b2e290c36284cf0bbe1efc58a87b3122e01dc7648ea1154a27442478d851ade2f3c0f78b130bfe34d45908daf1c9e0aac5bd81b71012)) (q (ReplayFast.packedGroup 6 0x178c30f831b02c207c423c42ed856a118a173c6e90d9e025a039c07307e90b8e58d83410769034641280d0812f025c1b142bd934a2e12155c2e71639069e03881a6854f2b445914273941a1422134cb1f121e2c8a126c273162108ee1268b20847308e4591422f85b20f620cec19d00e1036e06d807083c714dc59040f583c603d45914117822e2c82076cb1701da2c8a0f0c5db164500ae0158098810f0f0404340bb86be02ea019c3590065035603880d51645076637c8b22836b291c59141ad8b6e2c8a0a7c1d91645047e2f5807080cb019458d40f985562c6a071c4271635032608f8070818f0784038405d80ba2c8a05fc2e30d45021e147892f143d018632789390745002e1e383b116362c741e68b21010e018458b833914263c2c58f87d9036a2c3c4338cb71b5e115c22e8b931d160374230802314aa2e5c58c8e39019234d45358b111a4207ec39a86b9036e0a540c685ff194e08a41d7812f1ade05942bc8e4f022611343ca81b10016136466389c9130602fc5db85e101ca031c750872e80172c7419c8a131e163a2c72781b1032e273c39a871b10ce109c3c8872f13ca3a84238841d0d12031c070868f045e1e0411d800a818b348422640b7962e213c5fc40999a6a2c4c16b80b6812f0d7415e4087963602640f7808701922c8458b8b0f10ce02cc16c80dd08ba0ec41e3828b16162c7404b8b1f1e1614ac08b86f110be150458882e702d615340a7409983de021c58b80991622031458d40c9962e2c4c04c8b1116360316590845d00c200c44da8a54813311743a38b210a822c2c58f4087813203243ec402381c6021c58880311626219419c81ad06720d2407181ed010e34844798b110062254c4638d350d722c4c39a88650bfe0ec47458461172603744e382d512362c3c65b8a0b031a04bc0e381651ade0b4c05086c501f2038c0438b1100622c4c19c886501ba282c39a89c7025e0d240f683c70fb22c3c0c682d504520ec4509871b054e031c58f802300ae178429f85730116031430d40f99d420ce4589873510ca284c2bc8b1f1e16393c25c828d139e09a407c8b2284d306c478c8674835b222c18e80530f69038e1d88b1c818f0ce4153825b1591021e04380c900420ec41e687cd163a2c5c19c81b4810f0d241e583c70ff9018e0318b2280172c8c7648e8b02063a842ef8f0b163e1764590803116261cd443481b31a6a002c6d7826d0d8a09740cb8791139e27941768211010e3a84590886f083a0f1c24d8031162621fc2ef8f0b163e159455f80550c5e191420c833b1c9e0c5c78c8563081e1f542b98aab086e0d8c1888269057a015c1ae87cd0d2638e4063408797620ea47508b2110de10741e5849b00622c4c43f85df1e162c7c043873510d206cc178878305e6048c10586ad0ee617f40718e4f0ad20e3c299836516a239945bf88d703590bce590803116261cd443482f10f0e0ea4750867f0286021c55f8317081e2a6c1de82811376183a176c41514fa10a41b182bd06ba1a4c3ea8f19051a38e434a42e996461f245b442e781c62c8a036c06d164503a60748b2280f301e459140ef81de2c8a023c04716450b961e48b2285c3144c59140a7814e2c8a03dc07b1645027604e8b2285bb021c59142d995822c8a16ac39516450b3e3fc8b22858b0b1459142c9874e2c8a163c397164500260048b22857716d459142b7875a2c8a153c56516450a565548b2285272214591429188962c8a13eca85164509e61748b2284df25b45914261911e2c8a12bc5cb164509263d78b22848720ec591423d903e2c8a078c0f1164508ee1538b22845b2d245914229858e2c8a110c3fb1645086e4518b22842b245459141ff8b122c8a0fdc3a9164507d61d08b2283e7276c59141ed97e22c8a06fc0df164507ae4db8b2283c72c3459141dd952a2c8a0edc3b91645075e5308b2283ab2b1c59141d193322c8a0e7c737164507364a28b228397249c59141c993362c8a0e2c849164506ee4738b22836f20f459141b591ca2c8a0cfc8bb1645066e3ba8b2283271f14591419186b62c8a0c6c7331645062e1a18b22831309845914185895e2c8a0c1c333164506061eb8b2282ff0dfc591417b95722c8a0bcc92b164505d64ec8b2282d7277c591416795362c8a0b0c92d1645057e5508b2282bb2af4591415b94e22c8a0a5c7c91645052648e8b22828f245c591414593a22c8a09bca9f164504c656c8b22825f2b7c591412d979e2c8a093c9e1164504463e38b22820f2c840838823163201c45ad85bb163a0444589816f068214fc5778869131a06cc4568b7d16ce0b6407f8574824b01c45918aaf1642041c41185bb1d1635bc58c8b1d16b6044469a829915e22e84589816f068214fc5778b0f10d226340d988ad0a2a2d9c214821706c6018c26782bd0d2e0d7416c86d6822300c4598410790462c641a4853f15de11fc0388b11055a1f5c164807d03d62c0a069c6ef01c21e445eb86e308463c6421b83b7020d018e75085df163e2c64590853f179e24441a48daf0e6a1efc6c281ef0aca01c42478d6f1c76195c3ca88691d163c2c2ec803115de128c0d987e706122b1426f8103032e1e441688bb1009a018c4c6847f06021784045808301a6145418f84290ae60d8c56982bd051e0d741ce876c80c73c2c58f8ec91046038428a80628207) (ReplayFast.packedGroup 6 0x269c1c28bc91a6e1cd44c6842d112600ba086c5730fb903f672785dd08fe35bc71d8845065e2ec41c28ac30ef501a609a8b210ac200845888349014e00e419c81ef00ee0a0c1aa85d300d22c6c15282a9034200c4193849b13de081c58e822302521ec205ec725164202f458d80310611029e2f48b2080730b2418e8b21066e03f458e8b1b161e1ac408a8add057600e405385e9040d00e615d831d066e2c6c58786b1022a2b745908567068203f458e848b0112051418982c900720b1c528830700020c841d982f7049224a431b8161021a12b43bb849d0ee618c4171840b03550c1e58d8b2117ea153215dc3370f7a2c6c18e80fd163a122c04482bb012216542ea83b1060d045619b87bd16362c8418e80fd163a122c04482c916222cc41948115040e0cac04885950baa0ec4183433796422c7c392833700622c6a19bcaf3163d0b261648b1f15e60b2458f8725164200c458d42c9863a03f40a282c8845f005433184ff045d0c4e0a2856f15e5041619c838d020a24042d642bb828a15bc21c8b1c80fb1534536807d0ef2080a053c0a70f45070639883368237021418d407980ee3b240188b130e6a01e44e68ea900ca3a2c1b085510166153458781c110d208a2057cb2100422c8408d80af16360d4c006846481770ddc58a853f069201dc2fe8532800f2c840188b130e6a0d4c1e383cb079a04b45098865163e001c0508d210922114c44d829b00aa02ea003c3cd025a284c58f8ea106d60ec418e8ec91d423a2c71c84df0812273c590803116261cd469a8daf025e04c45878cb710d206cc6538e4f0de627943ea8437012e1a4c28a8763000e348418941e783ce0aec3c943818d3e2c8a0d5c1ab16450dfe1df8b2286f72744591437387862c8a1b7c35116c50cee349808513010cde337830a84ef2c6c7278276866b16642ae84a2863f2ef437686cd012d0bd624c8c17096109de58c8e3b08a1020e6b7808309be039404241659c9e35bc69a86c71d42059404782d30d9212e420484c904ed0bae7508b1d1d162df425c426f89de1022126c74b0ea215f2082c10502721adc3e9422196221c8c12641b595ce35bc2e781f709de1bca020cb1102aa2c740448041066e0ca417a41259d42157c2b182e7174a2012083ceb516fa133c20180490f020a2207cca6b0aba099a074c423098a1e6c04b40c588661a4a042c7910ada2c7201fcd6f0fce1b6401f402b9ade14bc01588450eb2038a041c0c5162101e675a8eb7108224f44b7801b126610a404b86930faa3c6425985d301fd018e590803100f203a2026c49b11ea215439a86b1031a051c59083530b0e052c08880090d1600c44348e4f01f22dec3378335093623d442a814716421ac41a987350b0e052c0888009006221a402686af095a09bc534899f0d5608842788a8b077a298c52582f10d1e0154501885306750136590853f028e0d4c39a858703de26341bb8b15036a36bc71d837310462ec41758b03063e197c74580830f22013437780850b16049410b8f0b00c61e5c2728697020d0cd658c86af134a12b41378a69133e224411084f1077a204c17883350f71046e58d811b055a2c841b785f110dd0dbe5908541162621a439a889b06de2c4a009c01700262c4c1568549008212444c786550f121eaa1bcc1bd05550dde19c8603036e164c3548a6886eb0c744454373963214fc57740c7964200c458980c710d22c3a063cb2100622c4c2ff87351a6a36bc251821f046212445898045055a35bc063811b0a82226c1b7c0bb006a1f2a1b5cb2100622c4c2ff87351a6a36bc18e83b11d160f1c1e68ec9025e04c4096888b0bba1f345878cb701ba002c43481b314d62c546c28a0b1ade01141b28b1f06be2e5c2b48d21050e0dac3458103174e1cba1b2cb2100622c4c4348735036634d4745831d1d9204bc098812d09a227ac42e80cd050e12e44e786e9012e1a4c3ea89e51012393c0d84363821e1f32066c315028a0c745908569142a27dc58d8f1910de145c43f83cb078e2c740668ab3092210ec1b140cd863a2c8458d85171d162c7443783c71c9e3a840a28ec91b0a36bc5888d21046217fc47980cd043e231c2838a4317421b240d8840906ba0d7c58c8e39102e1bcc37f89e506b61c1a1b1c80f0c810d7e3e684bf061d0d762688f09018e073439f82c286030c0402b42b99e162c7c21184370572025a1adcea106b2211475480e1099627341fb8b5086b335bc0fb803e832f065c54e83e886af0ad445e40a1895602821a5cea1168a20221a1c4df032d0cf65ee8e38861b046c1568a5b061905a675081bf02d10c166b780448563399446b82b085d7022418282eb16050ac673288d5056101d635482ed00e90cce2048a9d032d0cc6404831b9e12279418cc2d105cf3c6458f8f0909a20b9a02ecdaf075e017471c422d948221720efc01516262c5c43481bd0ed1054658b8015162604bc43581d881932c745e08b17104a2c44427801516261cd40388b1f01aa032444e822d14a21bfc4578669156e1fd40ef817d02a10aee4d782ba862f0084764430f8a7e0d24299430b9d1a2c7420b81968463348448d4045962a3614198402f811209540528231117a0112016c02f005a035a0cccb130e360662184cbf509ad0be6195820703ae148a179c0a513121e8a087cb11055a043c4bc41f1963e)))) (q (q (ReplayFast.packedGroup 6 0x2c4439a81b3003e2c7c0a2848b104a022418e898d06722c540f781e5040e019c08e82110ae603c42c0832b03b60ec4067404d80422c8200fcb210042007a006c00d001e00441ef80af161d00be5888735013a012a00fcb0f163600bc6b780051a6a0a6469088f316262c442ff88f9003e36bc49c864f17421cd405086c5063a051c082804d00972c442ff8d6f1b5e08c41c2404180ca00a434b840705b6031404b403984a22c6a017c0d1003f2c3c58e85bb011205c418e800516262c840108b110e6a2634358814f163a11ec43485bb01120bec00f83b100e60c740028b1310d21ac45908021162207bc3da401f8fb22eac0f78a96800b2c840108b11000a2c7c58d8031163a007c1818b21161e00845888b1b00622c740028b1f003e0bec2dd8089005e2c5401c84db0082238200fcb1d08f61c8404083bb09e9001658d801f0c4a00140178b151642007c58c8b0f002a0084588806f04c21ac42e18039063a15cc0278573003e001458c8b2100422c440188b1d08f60d4c2b3802f162a01bc00a8261007206e402a804b09b603d422c80ca809f013c5908021162200c458e847b076203d2027c4db04560ad40c2804f02961462027c22f0b91012e115827b056a190a020c6b11642159c00a802f162a0c34588831d025604645fb822506d207bc2a682ed086a1d545af401f9d4200e40178d85002a35bc58a848f073e001471c8b19063a2c84010805300ee2c446908b1b1c9e36bc01888f3161e0ebc58e8e8d04ea105c1238af109b62e843ca84b9003e05cc0208b63031a013c02a818f0346000458f8f09037232dc6a48d3700b605141338bc9018610d40f881b5070a0d64436885505a20b7c7548b7f01d603a200fcea116422c6c0108b1100623a3458e8417000a38e40178d85002a35bc58a848f073e36bc1d78d2111e609d45788ba10f2a12e41238e4f00ee012c0288cb704ce011409a8845037e007c39a8d371792101416f858b0ede0b9c1578b1a803f001458c8b2100422c4458d802f162a00c458e8247009601540dc8039002a136c1d8847b01122c3c2b380ad00a60c740278b1f028a021c00f805f00d2196c2d98add07d6084c2dc80a2810f2c74044832b05f20fe404385ef093901a658f801503de016c3d182f310520a841ab860880bf2c840108b11000a2c6458f8a51005e2c540a28b1b00622c741d8847b0112126c18e8947143e075c138828f08da072c24e810a809700bc58a8039002a136c5908b1b00422c440188b1d076211ec044849b0ace02b403b899d00a6001458c831d048a2bac1a8827100be2c8458d849b15d609c40108b1100622c741d8847b0112159c0178b15015a014c39a81af00d21cec39e849d0e6a022401c800516320c740a281cb05f2016c0254069963e0c440e1405f809e2c7c0a28a510396017c58a8b0f002a04ac03482b50566191c10d8a2a80d3143c101820b00b616cc025405f8656081c17c808703ae08444bd899102b20b94134404f963a11ec04485bb160a04643fb8bf680972b740d440399636126c0258b2100422c4458d8353005e2c545878053009e159c01c800516320c74575838904e2017c0e581af10d21cd435780ed0391012e58d804f005e2c5459080419636159c03b849b06dd00e60178b151642007400c8b1f0c7a2c6c0188b1d0aa2012c273402f961e00bc19c82c6805f2c840108b10800b001458a802f163e027c58e833905b20c742e483cd164207840208b0f058d00be590872515e600c458d4005800a2c7c3928b2115e600c458d4005802a00e419c8d6f196e2be413a8af1091e36141cf81a102ae099c169800502c23a3401780151ade1b146d78044805f04a41854005814e00e419c81ef1642001475a8eb71082105c5a187c1088e2d1458e87a305960b042a18b1b00620882002c1a1000a058465b826700720ce400a8157163a3a340348b210b8600845888039067232dc13380151ade2c846d7804502ae11fc0538b0f0222052c0f7831d04822c6c72781450bba00c45ea8b1d1d1a0dc404483b1010a0be45bb80e3005e26b2034c135037d00160348cb7161e00e419c8d850222052c0f78015091e35bc59089e517ae0c5c5888d211b5e099c02280bd000a34dc5888b21161e0c7439a898d163600c42e1803908fe029c0f78b1d002a0ec4086891e800b00545888b21163600c458e80891d1a17742e18039067232dc69082671ade36bc022815708fe029c088814b063a2f240c984ad1c7609dc07e8e4f108a00141978bb1070a0ec44d3814505f1064e65b8d2116222c8458d8b0f0b8600e419c8267002a35bc6d780450d623614247831d032600e419c8cb7002a34840ab82671ade2c846d7804516222c6c0188e8d0296044472781b11792170c0918175064a1edc07e419383260f8465387848327016c72780311d1a2c742b3834901c61bbc5d8849b0762064c3ee86310826073a05ecea104823aa458d8e4f028a17740188b1d1d1a2ddc071884507c238ec017880d194e1792034c58b163602f4173806900722c840108b110692029c18e803117ea2c7419181ab0b860c743ee8573038a01dc10141ab8862170c23f820709aa116407a87dc834334840108b2082c32c6c590803100422c4209ac0151ade36bc7278045036104a600a8d6f1b5e011408ace4f036100be2568d6f063a) (q (ReplayFast.packedGroup 6 0x10a4070809716a21a4c71c87d506ea3c642af82850432009c05d403f806e2c4c39a81b3082a2c747458b2105e2393c32280e31e3202144f2858b063e1ba4070809717621a4c3ea8f0b028a177c4f5875d1d42205c75486fb0cf500f6002800716362c8428b8b1c800f001458b8b2106720b640038b1f10ba0f344378b1a800f00f45898b171642001c0b9873516360014588854110de27c45cb83cb07bd001e01f80070ad200f414d80551e162c5c59082d9163601fc0cc84c102d6049c0028b210a2e010c5888379161d010e002886f0be212ea01fc005162e2c8419c82d910ba0f344378b1a800f00247858077000a00f4589871b1a6a2c5c59083391b5e0b6458d8353093600fc587804d009e04c4097886f0876145c1e3800b0be20d7c5888231163238e4251839b0bfe1ae44848415038e0ebc5d086c900a200140048b2110de0d4c21d85f11622002c24a85731782001c01384650226015c11f8253046e13ec0214007800a35bc590886f06a601fc20c8f19000d0146207816b024e014403681bd0c5e298c5048a0b031a1c3c78c8d6f0412001c44b85a1081901460028009164221bc1a9843b0be22c441e3851716261c6c19c82d902d629a403681df0d0628246b788071e32096c00380750832009c2a6404f962e0ce43018593071a05ac2aa404d96420d4c0f6403f96421cd401f404380120c441a985fd0516078c12c85b100ad00fe588854102e623fc20085fc807b001401e83cd164221bc58d403d962e0ce416c885d163e2c6c2858b16806f3b24002c005162d00ae379831a804b2c5c590835316220ce416c89eb04f207b431c400996362c5458b80050012002c4378b2080132c5c0048b1d163600142d2400980122c5416c8b1706722c8458f8b1b06a6037c42e4009962e00245908b11000a2c6c1c98353172e0034232402197822c6c1a9801506720b6431c88f70982265c2b4876714d1002658780211642002458d4021963a2c5c58a82d9067200845908b1b06a607b442e40219e162c746c18597017e2c5c5908daf0042048439d8b1b1c9e0d4c19a81ed118e09945d082d30d9200ac01240218b2e2c5458b80210e7a1ab405b8d6f04ea2c745908daf1636393c19a8061004900867858b1d1b06165c05f8b17164236bc0dd80211636393c19a88c704ca2e8416986c9004a00ae58b86a91b06329c2cb80bf1b5e2c7458a8b2116360cd4463826517420b4c364800506a6218c005888b1c7200c469a8b130936393c74588671d920ce416c81b30b7e062c53481071d421aec2078cb719922f0407b80990056137c3974025962e001458a8b2106a6218c005888b1c7236bc2cb8b1d066a231c1328ba115ce0ce40188b1305aa34d47858b1f1d16219c7648d83036e02dc0c6812f1ade1f9c27785790b7e3a84003872f1e3200fc250823080432c5c39a8b13163a2c840188b1a80132c5c28b8005800a2c4c59080090e6a00845884009863a2c3c0028b130b0e0024587401f867e04fc0b44009800a2c4c0268b110e6a04440a581ef003e2c7c18e86b1131a0094256842d0d5e29440bc81751126072c4cf8009006e056c4fe8478806f0a9c207811d04ae178c09b8a2703a5009600f8b1f06722c540128b1d13d63a2c71d8825091e001469a8d6f05322bc46c2804d1622348447989530fce2fa4784804f196e393c13b8ea1011e2f240b28bc50de60b4401b8145004a2c740268b11028e007c58f89eb081e00145898735063a285450c8a01094e09341a6403796322c6c2ee82e71b5e069a012c0051a6a0ce405888251ade0a645788b15091e36140268b111a4223cc4a987e717d20b4c71d879516322c4c39a831d131a07bc00f8f09163e022401e80a50ae632dc0478bc5129a00942ea85c70b0216142548e8d04ee08d40df82df0631009619c8825000a2c4c0268b110e6a0c744c681ef007a026c58a8255049e010c58c80890a1e02942b9801f163e22f416682170916147443486b11642092c04a80931636014458c8b2105fa001458988690d62007c58f800102ea080c012803700a602d436d80f30ed61b942a585630a59014e30a80550fb22d92028c05b041618bc2b882030c2a26e41a3814503661b5436d819f0b46293c0cd404f803e189458f4043904a0ce40268b11000a2c5458c803d04aa02245898735063a26340f7809b014a15cc10b8051104a0ce458a8005009a2c4458c803d01122c4c39a831d131a143c088814b012a013c02180370126080c000805b057e262c2b84051849617542e98825000a2c4c0268b110e6a0c744c688690d6204440a581ef003e2c7c0a281b3115206940278179093a082402182bf0c5e26140b6404f8916022406b403d96362c8458c8341091600f412f882501120014589804d16221cd418e898d10d21ac419c8b1503de007c58f80090366013c00c83dd09fa0a3c2a585390a8a01442b985e3026e0774115825704b61d7451386d303fa0f9c10e89b904b2158c30240519642151429c854b051e0e640028b13009a2c4439a801f163e051424581ef104a0c744c6808906722c5428e8581053e0f8c08e88bd05ea089c129825907b6153c2b185d1085608cc2fd404f9632122c0f2820700ce0474108857301e20db40cf403d96322c6c19c8b15003e2c7c01e804f05fe091c1218624809f00145898869009a) (ReplayFast.packedGroup 6 0x103c785816702be004c4c1867f12ba2554727806113760ef417886c10c8a32dc0c68f1905ae026425e8b2f0362298c19982b7139e0e1437481030045004e0048025163a005c0b58149062a103c0b38741002a2c4c58782dd09362c846d784a31a6a24246b7864f174224e40088e8b10d21cd40d983530026001c01380b316a603743ec823d008a15340c681130602089c362825d01160ccc01f87870f0215fc3f040238676025a00bc009002201dc0248005002e00545898b21004621bc20e849b0262009458e89e3161e0b7418a801110d21cd41a9820b001e02cc3e6801306fa2c640a0814305d212041028a690e2e103c34781670f061e1c597828113761334482838f052e15a401e404984062e5c0028009006e00545898b21004a2c746d784a31a6a24246b7864f174224e439a8d2101421b141188017004621bc20f841d00ee126c09685df1e16278c0088e8b161e21a40d985ff06a6080c2a685fd041e044c0de837902fe0bb472785691776114c45681b1061e1064024868f011a0ccc58c8e3900aa14543a789cf00b6002407f819480b73c6437480970d261f544f2808501c603941c28027056208343e8403d80aa0cb2011c009006e009458e80170bbe3c2c2ec89e3002a2c4c5908daf094634d44848d6f0c9e2e8449c80111d161cd4587886900be08541bb806305de0ad46c280450ad201dc090820b0c5e1b1405d8e4f040615341788b191c7206c408988ad0ea610b442283430462012c1588405139e2d4406940178012004400a8b2100ee005c00684911135005e00480371d4200545898b21004a2c746d784a31a6a24246b7864f174224e474587350bfe2c3c4348d21046202842e786c5002e083c00781e9037a06340bf88551c9e2f540d8826f00b6001401b801516262c840128b1d1b5e128c69a89091ade193c5d089390e6a348405086c50bfe08c42e78e4f1d423a2c5ea826f0362126c587886903660d4c097812d03da21bc083880913ca162c01e8037002a34d45898023051a012c78c80e30af60c7a01ecb191c7201941ad89cd1b0a3aa401e871b06e6039440d8b7e80cb2c8418f82b91e3208b4080885c80b7017c031802f040a040c2b48a6314ca18bc0428ea90176171417889e5139a2c643a5858b063e0ae458089eb028a205a00bce4f006e0024002801516262c840128b1d1b5e128c69a89091ade193c5d089390e6a348405086c51d163a845878869036600443ec80130282133c25c80770406082c02d8353036220244f2858b002e38e423f8375059e0ddc394804b1e160ae45bd8078802f00dc0048005161e005458988690e6a06cc0128b1d00221f640098141099e3a846b78b211a4202846d784a31a6a24243278ba11d1606c440489390d8a12e44f2858b00ee080c105805b046217fc1a98845002e04c4097837503da0df458c82e9090207ac1028f0b05721c5c397807901ca0e147318e6506e6241409e4017806e35bc00a8b131a42028469a8231094636bc2ff8b0f10d2017c1bb82051b0a0a441ad82b88023001459083530022005c24d828b0b8100c6434829503061ab40ef40259642154401287d9000a1692012c005001200545898735161e21a4012800508f62c3c00a8b1310d22c841a983b10471009604481e9152e08a42d240159642001400a8b11162e00c428b8b1c802b2c840028009006e019c4008065163a005458b806f0bbe3a840a28077006201b406080251a4623cc351848f1ade09d46c287991b5e2e841698ab313d605542b383531d160ab41c581ed10de203c1bf84e1078e14f45178a0106c632dc0a68e3901f22d143ca8045097201a2037c009006e019458e8067002a2c5c40085df1d4205140568077006201b406080251a4623cc351848f1ade09d46c287991b5e2e841698ab313d605542b383531d160ab4098812f0e1a0e4c27c880f06fe265c2968e3904fa14f451789ef0a8e1e5429a8cb7029a12e407c831b008a137c1a5406d800a00240328b1d00ce27ac1a98801162e0514036812d03da21bc31c83c70a9a0b82036c065163a019c0a289eb06a607b4291406989be0cc2033c393163d019659080050a2d017e0a5849e80a7393c071405194d216f2027c037163e177c5888d210bfe07e400f831a804f2c840188b131a6a001c0258051161e32dc057801700122c4c5908ca70e6a36bc6b7848f1a6a36141f0804b0dce1504006807d09222efc2fe8781051217d2009ce8b007a34d46b7829915e236bc5d080b104da128c02286c50026137c1998b130bfe009c1c2804b008202ba013c03716261cd40d98e8b16420d4c343808513ca162c72780270f02126c01f40419a6a2e5c1184027806e1a1c2cd841514fa133c5a880e100820ae42ef8ea080273a2c01e8d351ade0a645788daf174202c413684a3008a1b145898b2106a638e4587802700122c4c39a8b21015e080400b84bf03d208ec2b48012804f012c12e8333006e2c4c39a81b3082a17747458b2106a6393c071849b007e02144f2858b009e0a44013405180ee0022027cb130f0229f43c3885b0f061cd40d98415004e00dc58e84cf082a3a2c2ef875d1d4220244f2804f163a27ac0a281fb102e1d2c0bf86ad0376103c0bd815d030215fc2c1404f9c76166c5d88040804f00dc7858b1d09363a2c59083531c9e038c04289e50572))) (q (q (ReplayFast.packedGroup 6 0xdc0048b21001a2c740008013004600941a98007163e2c5c2ef886f051603242f881171e3204bc0388015162607b409889eb081e05ec0f38b0f113a281c01086df16450086750801701aa348c4798daf1a6a098c0108a43092e2e843628d85194e3a2c4348f0904fe097419989cf06360e1c1a58809010a18b408483450d0e0bc40b78e38804b2c5c4128007163e2c3c00a8b130b260f3c3dd4023800e051458f4017800e2c8458f8145163a005c58e800701aa348c58f8071019227ac1a98b17161e36bc00a8d35162604c409781ed04c60084207817b1236079c10f4017800e2c5c4128b1f161e005458989ed0b260f3c0dd4013801a001c00080c9163a2c841a98b17161e082c009801700e22c7c06a81f302ea077a00bc1ed004d004e01b8b171642003458e8001000e03240118e39002a34d400b86b900ba24247458b0f1b5e3c24009800704162c7458f8b17002a2c4c1e781ba802700845788ba10d8a137c19989cf000a00dc00680070002032415680351642058c0598b1d163e01c444e8b1713d60d4c00980db004a0354207895106fa13a4241811f0fe207440ff880f0ca202e409240278042329c0734025800e051458f40238166001c58f847f06ea0b3c1bd89ec802f00542514013963a27ac01a82ad15660362000c001001a2c74590835301be005469a8d6f0d8e36bc14c800d163a002c5788ba105a61b247278007163e27ac5908b17028a177c2078013000a000400688891d162c846d78b171c72005c01b80151a6a35bc14c8af117422b9c7508d85000e01143f381b104de00aa00bc3351639004e0048007163e01dc24d814513d60d4c5878015162621a42af8a01142a286432284c306ce05cc5888ab30ce219042a5826b01f600d44f7400b962e0ce40038b1f009a284a000c007163e05140038b1f001a2c7458b85df006e00046d78d6f002a34d414c8cb70d32193c5d08939000e2c7c0068b1d13d63a2c58b8b0f162621a475084d100263c640118025079a002c2078d85008a005c362873502a61bec0fa8ca70f1a1d2c16b8af506b90096002849b16420d4c2e04023800a2c8424d80b306a60a2c2e040139642126c00080b306a62c5c5878015162621a4322801305160014590849b06a61702009c009023a2c4c59e813316221d140fa874b05e100060038b1f001a2c744f58b2106a62c5c0098ea1000204b40f68639000a36bc6b780151a6a0a6465b86990c9e2e8449c8b2110de002c02286c51b0a02cc1458353163a07b406e8007163e27ac7458b17161e3c2458984d1019a005c1b282ab0aa622544e94001806e004c7508daf1ade005469a8299196e1a643278ba11272001c58f800d163a27ac7458b21162e2c3c05480450d8a008c01b8daf1ade005469a8299196e1a643278ba11272001c58f800d163a27ac58b80a9008a1b14009849b1d162c841a98b0f162621a4000873500f607d458c8e3b0eb61d440d985dd01060bc4175864506350006590854b0026126c0038b1f001a2c744f58353162e2c3c00a8b1310d22c44559867100023c64580855f0b1e191450288ff0985000601b8cb7002a34d46918bc91b5e35bc14c86990c9e2e8449c8007163e003458e89eb162e02a402286c51b0a2c4c06e8b0f01da3a847458b211e1200943a181bb021600043ec810f1c7213441514025806e32dc00a8d351a462f246d78d6f05321a643278ba112721b1458980dd162e2c3c0768ea1001a3a2c58e8b2110d2001c7848b1f148a052c26882a31c7638e447688df021e0afc00087d880470644275864907022c6471d8ab30bba137c58884090106018c4fd831a802f002401b8d6f002a34d414c86990c9e2e8449c86c51642001c7848b111a46043c59e8bc91c723c641614013800e2c7c0068b1d0bbe2c5a008c037002a34d46b786c705322c4c04e8af11b5e2e841698b17000e2c7c2ef8e8d1622348401780a1022a014c362830b0235003600285171641001e58b8009000e2c4400a8b21001a01dc2fe8042800f001401b8009002200545898b21161e009458e85971a6a128c35c89091b5e3a2c434873503660d4c0038071104a2f04427829502a201740d6803111220a4c35686a902d605247278051081e2144750817b030e126c03b82c5008e21bc5d0840d057a031c71c819d020e1b240ea88b10362211478587e50e5e2ddc4d58763176e2dfc26d85ed012202ac36e81fc800f00dc00a8d3516262c840128b1d094624246d78e8b161e21a439a81b306a635bc32789391742005c0b581490936004c7508007002a329c6d78983004632dc04c4023806e2c3c00a8b1310d21cd40d98025163a050426780131d42126c00b814902d62c846d784a31a6a24246b7864f174224e474583530d8a12e401180050012009458e8017029205ac745801516262c3c4348b2106a6040c01e82d906721c6c1b98741046a096c0bb817d112221bc02b888d0311008e75489cd04ba20244f2858b0045001e0038027008a040c362825d1d520ccc01f80850f022794267858b139a008a01ecd6f002a2c4c6d785ff161e34d41c2804b008202ba011cb1310d22c8418f82b91e3227ac2078a190201004e01b849b004a2c7400b814902d6048c09c813b002a2c4c5908daf094634d44848d6f0c9e2e845878ca71d161cd42ff886906a60c5416e85df1156) (ReplayFast.packedGroup 5 0x36bc5d082d305161e540878e38801312e418d88090012005c1824009800a00240108d23164236bc00680151a6a145c58e800b092e2e846c28e8b0002006c00e880d0ec626cc5d3868b196e329c13f4021800a001c58f8b210022145c58e801f1566004c43783cd162e04b442e8145161e005458988690e6a01ec0e6874d15e9007e0028037002a34d400686b91642004428b8b1d10de0f2c00584971b5e2e8416983c7162e2c4c0038b1f13d60f34096885d019a177c750812f0262000458788691d16000c7848b110192012c39a80c7050e1b1412e81030e5d0046000801516262c3c58b886900220764588803b000e2c7c00f80051642008400880151626037458780ed162e20942c984b68043145c58e401f89a62c740a28024802300dc00280151a6a00344848001162e36bc59089b3000e3c2458f8d6f0c9e24e45d0801f016632dc0088d23179207dc3628021163a3a2c011801f00222c4459083530abe163c4cb40239e3213442ef800b1d4236141518e39021e0a2c4374021800a145c5904011800a00545898b0f003e2c5c4348b210e6a07d400887570eb6145c5908007163e2c744f58ab310f500460048daf001a005469a89091ade193c5d08001161e007c06e81b7008a123c65b8d85003600744068b13194e1b9c1f0868b12721b1458b8b2106a61d8c4d980071a4207e401c81c10042002401b8daf001a005469a89091ade193c5d08001161e007c06e81b7008a123c65b8d85003600744068b13194e1b9c1f0868b0ec624e436289b31a4207e40e08039162e21a411e8b5316420d4c003808900b200b40118001003e2d4c587801516262c5c434823d005a016406e873516420d4c3158010804706fc24d84870635008658e804f093601aa00fc005003e169458e401f800a16946d7800d002a34d44848d6f0c9e2e8449c800116261d8c745801f004200dc0098b170002005400f8e8b1b5e003469a89091ade193c5d0893916420d4c3b18003000e2c7c24d800b008a1b14727806b17aa06c40a2834f099e065c2ef84450635008669080a10d8a0084005804b0d1609740cb8037000e0c6c08180848043126c590835300d6000200fc007163e05140038b1f16422c4455982ad000200ec4f58b170152007c4f1862312a2036200fccb71b5e003400a8d35121235bc3278ba1127201143628d8500023a2c00d801d101a1d8c4d980f7070a1a2c12e8197194e002401b8005000e3c244e78b2100022c440198d23091e35bc00d801d101a1d8c4d98b1f002a34d40fc8b77003e279418d80e9167a00a4145833d0539004e5908001163211fc3af400d802a128a000ccb7000a)) (q (ReplayFast.packedGroup 2 0x2c640778b108013001401b800d1b5e0044590886f162e04b40038b1f0a2e2c744f583cd1d160d4c00085df00162174750801f0076004c55985f104e600840048007163e05144f58b210002006c00c80031d6a3adc267893f0c320ff452640098012001401080151a6a003435c8b210a2e2c74437800b092e) (ReplayFast.packedGroup 1 0xb1b000a2c840008003000e145c4378b1d079a0f1c004800f016611ac3e680330902))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000004000000000001000000004040000088000000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000004000000000001000000004040000088000000420000060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000004000000000001000000004040000088000000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 87, 91, 114, 122, 156, 206, 231, 234] 0x48000004000000000001000000004040000088000000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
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
