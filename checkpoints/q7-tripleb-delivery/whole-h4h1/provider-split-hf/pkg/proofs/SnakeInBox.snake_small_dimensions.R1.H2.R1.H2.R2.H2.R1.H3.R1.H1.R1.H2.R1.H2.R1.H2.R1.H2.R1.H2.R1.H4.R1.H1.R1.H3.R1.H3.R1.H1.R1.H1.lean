import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11e88c)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf7de825a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc39867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12689c)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x1ba2744d81d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615428)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c43786d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd159b244)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1035ff3fc)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1378be)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x120890)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfe5f525e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144858))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe35bf37c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394568a5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x113e2043e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd85a9248)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x109e0c264)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5602c)) (.fork (leaf 0x15a2744688b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb956b236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x121e3c272)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23746689d)) (.fork (leaf 0x1d21a433829) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f88e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4780f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xfb5ef3dc)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe0dba24c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2744a88d) (leaf 0x2b7))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11161b268)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc31833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x106605262)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb5563234)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11de34270)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023846f8d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcd593242)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xba16c0e81b)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130830)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3946a8c5)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1368bc)) (leaf 0x3a03c0700d119c32048050))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63ac6586b)) (.fork (leaf 0xea1cc32835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb035e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10c611266)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x72064)) (.fork (leaf 0x19a2744680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf3de0258)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11d80a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643484)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc3d802fe)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x18620c21803)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12e82c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdfdb824c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619268)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1318b2)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13224444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb355f2bc)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11be3026e)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xcb58f240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a228448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xff5f73ec)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c1380)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x114e22442)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1d439865) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbc5712e0)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13a844)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758730c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xda1341680d)) (.fork (leaf 0x12223c46889) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe25bd24e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13583a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd65a5348)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x20230440841)) (.fork (leaf 0x1722644b889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1328b4)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7)) (.fork (leaf 0x13623c45883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11b806)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11fe38270)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcf597242)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1025fd3f8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe75c7250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac678cb)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x117e2826c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb2362)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613424)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x10e18d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf5de4258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc05792f0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13b846)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc357f23c)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf8dea25a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2844e895) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1348b8)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021c437831) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c336)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e27c4c897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x103e003fe)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb255d2b8)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xca58d240)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1541a815)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfedf63ea)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe3dc037e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2dc578a7)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x114621440)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63b4758cb)) (.fork (leaf 0xf21d439855) (leaf 0x141852))) (.fork (.fork (leaf 0x107145) (leaf 0xd95ab248)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153876))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x19a2b44688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xba56d236)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x122e3e272)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc6d8623e)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xba1340e80d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x10d1ef)) (.fork (leaf 0x1ee1dc39837) (leaf 0x145683286))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12781e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2744681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x111e1c268)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1722d41c835)) (.fork (leaf 0x13225c4a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x107607262)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5)) (.fork (leaf 0x11e23445883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb6565234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xce595242)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x101dfc260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c668cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11762726c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdc5b1360)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x79072)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf4de2258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbf57723a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x126645274)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21e434867) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc4d82302)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4780f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfadee25c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x110e1a268)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc31833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x123896)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x105e04262)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb4561234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x138840)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x121812)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x12e25449883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xffdf83ee)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x102a03) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1288a0)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba354668c5)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x115623444)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfa1d439835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdb5af24a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133836)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12c828)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbd5732e4)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124e42274)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc8589310)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12f82e)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021e434859) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe2dbe37a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11361f26a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x124898)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde19c27847)) (.fork (leaf 0x1422644a889) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10960b264)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4e01c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb8569236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1398c2)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x122894)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x102dfe3fa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x118e2a26c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdd5b3364)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2744d895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14426)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12d8aa)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x128649276)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc2d7e23c)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf85e925a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdedb624c)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744a88d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x134838)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021c437851) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd1d9c244)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x103e00260)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb1d5c2b6)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a62d26e)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6789f)) (.fork (leaf 0xda1942682d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc9d8c240)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x16224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfedf625e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe3dc024e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a8a5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11462126a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd8daa248)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22844c889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x109e0c416)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf05d9256)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb9d6c236)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12263d272)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc658523e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x13a2544681d) (leaf 0x2b9))) (.fork (.fork (leaf 0x10215d) (leaf 0x11161b434)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe618c29833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd55a3246)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x106e06262)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc60881)) (.fork (leaf 0x1922a444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xb5d64234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e635270)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcdd94242)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1308b0)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c678c7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x116e2626c)) (leaf 0x10e1d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdc5b124a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d81b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ce12266)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x73066)) (.fork (leaf 0x19a2b44680d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf45e1258)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11d88a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x125e44274)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a433829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc4581300)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12e8ac)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3345688d)) (.fork (leaf 0x1422744681d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110619430)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61d439863) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x123816)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x105603262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11a804)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcbd9031e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xffdf825e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x128820)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11562326a)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d439855) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12589a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10ae0e41a)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x6704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x149862))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbcd722e2)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13a8c4)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21b43582d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc7d8830e)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021e43a839) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe2dbe24e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca15424845) (leaf 0x124818)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x87)) (.fork (leaf 0x19626c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb7d68236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x139842)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x122814)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x102dfe260)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x20220430841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe75c738c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c6a8d3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11862926c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1942a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdd5b324a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac33863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10de14266)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2402803004003004)) (.fork (leaf 0x10f18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12d82a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b8c6)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235464859)) (.fork (leaf 0x1d21c434867) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc357f2fc)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf95eb25a)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdf5b736c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2844e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10fe18268)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c434851) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x131832)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18628c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb2d5e2ba)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b62f26e)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 5 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcad8e240)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16228448889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xff5f725e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe45c124e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e2226a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d439835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2744d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5d03a)) (.fork (leaf 0x15a2744888d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xbbd702de)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12363f272)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc758723e)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a2340e80d)) (.fork (leaf 0x11018f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023c4778e9)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12789e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x111e1c436)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xd5da4346)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10760740c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x85)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xb6d66234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xced96242)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1025fd260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1458da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc638a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac668cb)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11762744c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x142854))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdcdb224a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613266)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14a864))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf55e3258)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x126e46274)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11f80e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xfb5ef25c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe05b9370)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2844e81d) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc31833) (leaf 0x140850))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd45a1246)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105e04406)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb4d62234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1388c0)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 21 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10d1df)) (.fork (leaf 0xde1ac3384f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x121892)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1005f93f0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da394668c5)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13683c)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xea1cc32855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdbdb024a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1338b6)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x6d05a)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c8a8)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbdd742e6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x125643274)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x120810)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12f8ae)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63d479873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe35bf24e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x113e2026a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd7da8248)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22644a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4f01e)) (.fork (leaf 0x19a2444688b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb8d6a236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12163b272)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x108a0f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd0d9a244)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1035ff260)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x112a23)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13783e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ea1d432835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf75e725a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11e80c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x128e4a276)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cac3c6444f82a20fb2226c347068a093a0cbc19711c5111e3cb879104ad111647484eb0f2e1d82221c59f11b9110624784548843125445e88e4883b1fdc20e4205840a1f4420ec7fb04ad106e2d188dc8833239424980a303f1102e4aa86a68813124c22a44038f6a1ee412443e1870223721e7c78b11d5081647687cd040a1f421e0c60311ca123c47943bb85960b4412743b99b16366a17bc2f717cd0ede17b8be4876b0bdc5f143b385ee2f821d8c2f717bd0b5e16b8af8875b0b5c57b43a985ae2bd21d3c2d715e50e8e16b8af082ab0554575439f82aa2ba21ccc15515cd0e160aa8ae486f7055457142eb85d62b321b0c2eb15950ce61758ac886670bac563433185d62b12196c00b15790c8617d8a6486370bec531431985f62982188c2fb14bd0c3e1768a4285e70bcc519430d85e628c217ac2f514490bfe17a8a2285d3285417f82e9140d0c2e17f8a028613235c27b40ab91b202aa183c38311dd097e12f872711e10c161bc8366860709d415e42fd8ba61754480407580ea091a17bcbdb00022f72178c6b90d761af435f82570f4e1eac48041938326238a177ca3b147a024e2a1809311d902a62a980a911c90bae56082791585055656f8ae102a7054c30288e502aa23ca0a9c8e302a623ca16dcacf12822b4216bcaed04fa2bba14cc57311cd0a5e5568aab14fe24e4540400b80162a9c54a400b86060b5c17d8a6705f2296417b8a4905e628e4178829905b60bac1778297001636646cb89c88017002c4eb4297852e2792177c2ef13dd0bae17589fc85b70b6c506429985322872178c2f114550b5e17d82f905da0bcc17a8a7b14fa29ac5328a5514ae29345228a33144a0bf417482d7140a281c50089f5020a27ca17eca1514220bf2181c2fb05f20bb45488a9314fe2a041808a7714ca295c5218a3b124628f2180ca8114fe29a44998a6a85ff0bfc4f8825b13e50bfe16b89f485fb16bc46f42fb94b609ec52e42f985da0bdc52342ed85f20bec17682e905ae285c50c8a11140a281c50089f5020627ca17dc2f5144d0be61798a3485ef0bdc17a82f114510bde1798a3685eb287c0018a2085e728b41378a2e85e30a641768a1a85330b6c14c8a0a85b70bac16d89fa85d70bbc17589ec85df0bbc1788d971b2a271a178c00b13a90bbe14b89e285db0a641748a0885330b6c14c89f885b70bac16d89ea85d70bac1768d951b262712176c00b13a50bae14b89e085d30a6416b89f685330b6c14c89e885b70b6c1748d931b22270a174c00b13a10b6e14b89de85af0a644f382d705b6363c6c689be85b7002c4e642d7852e276a14cc29905ae36446c789c085af002c4e7429993ba0a5e46c89d8801723544e540098012261400542858012260c0054283801226040054281801225fc005427f801225d40054007801225640054005800a2444003427d800a243c003427b800a24340034003800a242c00340018002242400142798002241c001426f80022414001425b8002240c001425791b6235c47e424f91b2235447d424991ae236c47c424791aa236447b42458016234c004424391a2002a11fc8c1001508f644c800a8477225c00542399062002a11bc73d000d08d639d800684631ce4003422f8e6e001a102c735000d07ee399800683bf1cc400341d98e5e001a0ebc70d0005070e385800283231c14005417d8c3a001a0b6c61b000d05ae30c800682d3185c00341638c26001a0b0c611000d057e307800682bb1834003415b8bce000a0acc5e50005055e2f18002829f158c003414b8ac2001a0a1c55f000d04de2ae80068267156c00341318ab2001a097c557000d04b62aa8006825714bc00141298a56001a08bc529000d045629380068227149400341118a46001a087c521000d043628f80068217147400341098a36001a083c519000d041626b8002820713540014101800e134c00240ff800e134400240fd800e133c00240fb800e133400240f9800e132c00240f7800e132400240f58006131c00040f38006131400040f18006130c00040ef8006130400040ed800612fc00040eb800612f400040e9801212ec00540db896e002206cc4b50011035e259800881a7127400440d189360022064c4470011031e2228008818b110c00440c388820022060c3bb001102fe1dc8008817b0edc00440bb876a002205cc285000902de1418004816b0a0400240b384fe0012058c27d0009029e13d8004814b09e400240a18492000204fc2450001026e1218000812f08fc0044095847a0022044c23b001102060b1800480ff0584002407d82be001203dc15d000901e60ad800480ef04cc000407582620002038c12f000101be096800080db04ac000406b82520002034c0c10009019e05f800480cb02f400240618176001202fc0b90009017605b800480b302d4002405781660012029c0b10009014603f8000808301ec000403f80f2000201ec075000100ee0388004806f01bc002403580d20012019c067000900c60328004805f00dc000402d806a0002015c033000100a60188000804f00bc0004025805a0002011c029000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x33e06788ee86330c6454a45439942150c651417182e22382380c8f3092e23cc0a882da8dff23743738541088519ce5988673166519363268a1286330c6454f447d88fa358a379c47d1ac10bbe1778a3e8bc3178452746e991da1c8440b87cc8db71d7c47446cd9a7e350421c88f28d8f07cc4a181f48d6f10cc21588fe8d5f23b41c0838711d21c843ea42d3989e0b4c62846ad97061b045c246a999421ff4651469397061b1c5c246898cf6070412b8005049d1a0e5e0832d177d1a065c88b9317062e145bb895716dd19ae627879918a1199640289008cc31ab4472436591de0d94498836e8c9f09d41fb463d82a20fd2287c50f11bd189e223860f04ad066e0cd88e28b4f0dac4b083648af3223c47544f98f6e110622088f489bb2374072891501c1136e472820704010fc64778373072e0dba1d2c6270c5a09221aec8cd09f10cb6473870111bd0c6e1d288df061f15442da430189b623d217dc8e9021e045c3ad42f986ba1ff447642c3858623aa176c63b0c7a0922175c3f111e50b6e21b85a285af096c26e41418c7218c4124413f827e0504470415591d21d0c43d876481ab313c16f8c5080170b6c32782d702aa0bcc56e82eb06360c3c00582ed05f20bec55e8abf06020cb45358a69155a2aac51d8a3d01aa15e446e432d9486295c1968a6b155a29342d388de865b29945298a6314f22a3454a8aa2861f0c3c539832d052e2a2218dc32d052e0c6c5468aa500162afa327c61b160d0b6e58d8b190c9e2c2416d8b0a8c9f0bcc56c839f075a0d8630d8b0485e70d843278319154a0bcc18d8a8e8c9f2aec18c8a9f15290c661798a8b15120c0417ac2e914dd0bce174830f14e90ba618c864f0cc20bcc17a864d05d119861778a408c9f1784528464d8c9a237c507850f14211936475864d11be28442868a0e8c9b238c5088063141d19265e68007179d190e6038005181118fe60a863f182a305c14788ee8c7f23a431f8c1511de0a5460b463f91d61d1c60b463791be334c1d78cd48c3f18dc30f88f11a6e221469a463791d218dc30f88f11a6a221c69b463791c234d42148d368c3f34d42128d3688fb11f46af84771ab911f6478847d1abe11cc6ae447d88fa23d230ecd7b050a35f2190cd830012361218dc30f14f20c842f082f914a90c3e18d861d05de0c3a30ec5e114a50bbe51d82ef11ba024451e461b95f6239c31f8afc8c332fec479827717f107e60fc88e484332e0c10c8b848bc3292c0548a4c8bbf2aac55685e10bbe095a30bcc4918ba317c6278c511886259c61c461589c2166a309c25704f6093a308c4e70ca5183e38c87648c1b204c40789008a5b0004144852c8c17222443b88728a5b094c125438391ba0e0c1bc852d0885182643e88728bd7164c2f5460791e208d40fd884a8c0b15a427084dc83bf23c4475871f10a2077c11a87868bf71d0c2f7c87b10e50b96172879911d117ae3a984c88bcf34642038d1a8253238c333815d0252095a2f2c8f1109a26c442745e391be04cc0a785b68bbb1f2c476415d91c615540ae86668bb70b9c170824e8bab238c38186030aa9174e47188df0e06155425986010a8a095a2aec8e50aba16ce04e824e8b6323940a4855e8b5b32846518349101623b2101c20311c911ce23985ab88ee23c222dc45b11e9029e19b80a70679168e13a83ec8b4320dc41c82488b3f193447045938e8623bc1c088e888ef22a423b88f48b17237c2dc812f0aff171412b457d8b4223720e2c1c5010515ee3a7875104910ff61fe83ff049d15ce3d287af04ad159e47687d113621f4a097c8df0b7204bc2da45638f9a23b22b0c84911e1157e10482008abb07e40ff80790ab7082c1274559811e03722abc807101a095a212c425110223a22aac66511c5154e29b859a8a9312a4477453591ce1bac29a447d9aba357c23e88ad11d9150e40087ff04ad14d647386210ad61bf425a4531928a0662297c6cd120114b629e88ec85830b04475452b966e2d32294cb83041e2e12293c5850afa1354292c98f0b7d148e47386210dbd14863ea88ec825704ac0ac824889eb0ef427a451f91c606744a381968a3b127c3af451b8be217a228ccd490502352a1a4cca10692328a28bc6eb11cd14561de88f0815302a446f451398e6322213fccdf04fe338227bcd6909ed1446477836489fb0f1422a44fb8d6e2392269c57d0b0a134c26a4283850635ca27bc2831ae10ebe41583af11d513061de84c089eb11bc22f44db88be254422a44d989a616ea26bc8e9045e08d43ad44d3931a16f2268c8e10dd61342130c26109a513562be85850b75134631584d089a71c9447844d191c219340b1864a899f0e6c47544cd9056142c25944cb8ace14ca264c36711dd131e23a84c5838e116a261c47508b5130647a848f093512fe68c84011a3511f66ae847d1abd12f6474875d136a1d6a141cd6d050635ba259c4b311bd12ee46f850b096112de46f857f0b1a16ea25ac9ab0dbd12ce2da899d0b6d12c646f86fd0ad616d2255c8cb11cd06760ce88e289470d94477449f8f261e54480436986d223ba24dc8f5038e126a24ec14f046f08dc12b4205840a23b224dc47108b9125647582c512ba0b02162c2c511d505060a085fb11e1118e47086eb0c56118a248c45911e911e6389875c88c72384276887f0c95114e4758257088e) (ReplayFast.packedGroup 6 0x19266148c448c7f192431f476397122e7a3b0cb8917491d7e3098b728ebb2d745b9475b96ba2de21d1c3a316990cc61988b288eb32c3c594475786622c8a344cb0f16451a0e3218787194d190e30c87851925186630c876518fd18661d8876318d90ec61c2868318ad0e16186864318810c3630c830d070a0ec45f846198c3230aa186c61f061a1d845db461f8c3a1d7c5d0461d8c361d745c5461b8c261d6c5ba46138c261d645af461387461d5c5a743a386f6186c59c437b86620e8c592433186f60cc45884519875e20b2256c2e70f3a1e7c1708612887f19d40dc8688873f23343d94265887e09921c9c4ad07250ba6174839e85ff0ba454d82ff0c3e2aca1bdc2e906f6187454e447d8a3211f23c4c78908f91e3628c878c90371e243c648139a2e349a408cd151a4d202e68b8d24900b3454692480399ea341a400ccf51a091ffe66183b68feb327c65947dd993a32ca3ebcc9f19611f5664e8cb08fa731cc64547d198ea32223e7cc4b18c11f366268c608f97312c63147bf989a318a3dec3a918690bde5d582f68f772eb417b47af97022e523d5cb7f17291e9e5c08b968f4b2d545b4479996ae2daa005c00b16890eb60058b42873f2a6c1bd42e9873e0ba4538439f94da2a1a190cd7506410d866ba8d7885e70bcc596430b85e62caa005c2f300162cba17ac30b16250bce3cc8361075a0e7c17a82f315b51e661858b168f1f0c2c58a43219aee0c82141cd6b050511f66ad847c8f1b356423e46f39aae1bca3c5cd550de5146669985188f1334c428c464d9a5e193231bcd2d0c99178669585e0876f33441db43b5999e0ed213fcccd04fe18dc66c427f84fe33923c3cc8f0f0b31ec3b2cc690ec7314c341cc3d0c87186461343a997ee0ea21d3cbf5074d0e665f983988c7f2fbc1c24619876218fc3218bed0c322ff2321c643181518fe31f8c1885ef2ef417b433397760cca188cbb9062119265da830c87631d841d8864917661a0c5e146498c922f423b0cb9d0ebf2e1c3aecb710eb72d6c3accb4b0eaf2cd430dcb2107470cc4586437b95620bfa198c61f0c360e8c1bd8ad3155e0cc230dc61b15fd187e54c861d94da2a0a177ca0105dd0ee64ff82ee86430ee4190861d1b010c861908d8887730ee430f861d1afd187e1908d868a3314646a3861f1a79146628c8d508c9b19346a2861f1a75193628c8d4e8bc317846a1861f1a71178628c8d4c876f0edc31b8cdc876f09fc67443b5876a18dc66d43b584fe339a1d9c3b30c6e335a1d9c27f19c50ea61d483b30c3230121d9c64318250ea631f8c20874f0e9c1d4861918050ea63218c10874f18fc60f439987320e9c30c8c00874f190c60743998c7e30721c2c385073218645ff43998c8630321c2c63f18350bde17b83850d062f2a1c2c64917b10cce1db83330d062f22199c64917ad0c461da83110d062f1a188c64917a90c361d9830d0d062f12186c64917a50c2e18583a905ea2b5c1cc430b8c362c0a17fc2ff074e0e141998ad485ff186c58042ef86221784177830d05fe0c2c32644ef89de012c46e466599920c1c66343af875e237a307c6b911d21af435f86bb04ae18343074605874a15ec12485070c09115647a848d08a916b66508ca30b5a1992357c37d0d5d020e13780870105193e479848d0c9d184647086710c211d4e12d86048a3709e428d41c584de07122afc8e5028a157a269c4d311bd149e29388de8aa723742b78552899709bc26544d589aa237a266c4cd11bd1d3633a81b9155a2aac2e885cb0d12047446e473f867a257c19f405380c2014c19d459d80ae019c19d417591ba16744ca841a82e723840b9893d02e9116647a8458896b12d447346678cce238a22ec45d11e91c2622a88f488bf117c47a43ed87da23ca35ac6b511c91ac635888e48d671acc4724007800e1c22334c66911c5194e32988e0863f0c7c476470f80021c3a39ec0050e7d12be3c288ea850b0a1425740e181c223721b7c36f11dd0db61b688ee8e770dac477459b8b3623722ccc59911b91ce62ce88dc8acb09ec2b247378fa623b239ac7cf11d902ae05480aa8497000412547338fa223b2398c76511d11cbe3b188e88e4f1e3c47547258f1a23aa38ec78711d51c4e3c488ea87a70f4c478413584f204d2191c32311d90c9e19388ec864b0c94476444984de020a072c0e511b9037606e88dc81bf037c46e40e381c62372157c2af11d100e612d80388333066447142ad855a23a21ebc3d711e10f561ea88f087df0fbc47943f787ee23ca1fac3f511e50fce1f988f285030a042244195832a238a0bcc17911c11c360b988e080e7000c039416f82de23820bbc17711c117a613c85e883fb07f447241ff83fe2392120c0070481080610088e4857f0afc47542b3856623a2158c2b111d11c2e42688f08e0f213c47846518ca2238236fc75b11d1192e32588e08b7f214447845bd8eba23a22ddc76111d10b1e16388ea857b0af447545b9908e23c222bc45711e916de2dd88de8a6709bc29945b58b7e237a279c5b511bd12e62de88de88ef16dc46f43398dbe239a18cc5b911bd002600484b8809b23c444184770ac1012e026804b11d213cc47042f586720c6455a8ab7052e1c1c18c8ab5052e2aac5568ab70b962a5c54d8a8505ea29a414c8a6a8e0f237454a8a9b150a0bd4382ca6914d6))) (q (ReplayFast.packedGroup 6 0x167a256cc4f095a31424efcb83042e2e12382c289051a091a1e7c8e311d6223c09483ce86d723bc1be836a898b23d424984c48b4f169c47745cb955a172c555456d94d229ac382856d11b90ba64768c7906920ba24eecd231a16343a4edc8e109c21bbc32549d99a32218c68d49d7809e0ee41bd852b074619cc58f42cd859a0b3c47f426b877609ac163491f91ba037c48f80e293ab30ec4758c5d18be274e1698c4313a3308c61647418e821d14124497391de0dbc48a829111a1250e25488f5118e239a4a0c74310e524de20888f292430e041b3488587360cda366c6eb011e23721d6c7170ac1002e1dc83ad0d9a2c7427889d100151b36185800a89e306a458444ef99d60f3467643b9959e04fc56842ef8d9a23ac4798d4112422212027c04f05de13bc1dc404f91c2013c177897311ba13c41dc404f91d20ee402782ee922f245c4768937128623a2332ccc9198e0e2c332894111d10e2e1c588dc93a30bd417949cf888e15cc24a49cd8ce62c2a4e5c8f304ea272621783ec938f23b429f89c5901a177216dc2db11e5270e47a848d00d9218e431886104ad233646688f0938323c4474871b0e6208d42dc48bd84ea0e6c1a048b9917222f422f492b925623ba082c105020613ca4dfc5b7021213ca4dec8f111d2095c44d871b046a1cc2049c0930a820c924dac5c70b9224024d9c8df0b8615142da4995932a14824d8c8df04ae14042c549ad91d6238c447850b028219124d5c8df0b8615142db44cb8a96132a442c88f11c52076442842511e12066475888f0a1612ba0fdc6db03f616f21c5c819103a0e2c4744819903223b24d4c8df0a02173e46f85510965021604c80848b9b173c2e68900933b0e6c1b2499398de24a66438c9912512646474844704ae1c6c398498d85aa093a4c2c48f08c1260e3378256825b04dc096847693032cc40d88b3292ff2e0c3658b8485ff19cc58f868885d3320464a8ca8852f0ba414b82fe92eb012c27680dc92e70ee402582ee92e331644b7cc2d188519f6598867d166525b668c88631a3500d6070803501b906a659881a9166525ae650835519451b26470824f1082011c3644969892e09d419b897306850bae47982eb12ba0fd24b2ccfd1a1d258e598867b166518065ac8b6082d7238c47286010cd205ac27d496191c6239430086b502d619a2281c7970a051b3e5c186cf1709155e65085571945057e359815f0cc1050e29081430ac5257e390887b120910ee21d88e292b30a4c148824692ab2cc433a8b32929f23cc68584bf100a3444690891a92872fa41308bea9283331c1c68cc8922f2fa412f8bea87f70fec48b49298fea20c43ff8cbf10020ed449446bf81520cda35cc6b90d7d24f647583af0e26142c46f424391d21c840aa41918322090c480493b955a2aac08e8123049d24e62d085fa8d7f1afc4804449993232b2042c085089104a607d80f7021a04a249bcbe904ba2faa49ac05b007124ce087810708ed24be475844704ae1cac393492b86fa1322088c64b02221942222c883088924a64028cf31236249e68089239a22348217cc2f9049d248669f843b1a81246e40d863705061e2c1b084f70641245e1fc88fe8d7b1af412b491591de1cec4b184c892232d845bb450391d213ac48843cf91d6140c44783ce922321fc487c6db135a16ea486c8eb0a06223c389490b8a7214ca484c8e9088e095c38d8154920f237c41188df0aa2142c27949058ac205a42df490382fa058435a48fd8b6a266418c48fb91d221ec47cc721022716f4089873091ef237c2e185470b6d236e23a845691b323b439088b50ac5235e47484ed110616f22d5c54d0a65013647887210bf2013223fc47f0b551ca646e85c30a76110a1f0c729066d0e0e1f083810b860e0a469c6e50a45234606580cd048d097612f825d11d907fe0fe894503fd233e06580cd109523362fb88630b711b26470870d127e05e2361c4470d921b0a093c127024a23fa465c8f50926131a464c8a511ea11cc0e3845a9183138c16b414591ca08240a28202917f18cc31782488e5302a427947118e221ca43874645895e1c4c0ec81288c4b18a431282488c831904322856089cb139416b483f808615621e6c83f11ea0f3447948b3865a02a427948ad906a0c0424688f2826b04e40a6813491532374065884e838b032c0e248a191ca082c04e81fc826304c40a585b6913b237429e85c30885226e47885bf0e0e1c6c2fb8256845f1c1c117856091331c5438746278c4e23a2298c09311b9080e4728201125a080a0cbc8e30a62065a2acc8dd0442156244bc22d046623fa443c251049500e602180cd02ce00e227ac273049501b627a88f480d701b40358708910323d423a84c708b61a6c472487791ea11d40e6845a898f131c47a486f8df62392434c1d1039e091a428c8f508e2072c22b484f91ba088404380dc909b06840d2844c90970f2c1e4824690932384211813d02df05bc4a48170908f05e4420c1a1034a093a41ec08f063d07160518087038920ee4708221027205c2419c5750a650e361c6881711d91b0e24f86c3088d1c8e396870e84bf097c39188e8906332b46578349192a31dc640448791e60fec24383f6905b33ec68643b399de332c1d9482b994a32e2412cc7d192d1ece63e8c908f0f31546354785861a30fa3b2cc29187d) (q (ReplayFast.packedGroup 6 0x83410388fe8ae7313c2b98c50889f113c4794a2b886e23aa227c437089d1096212842911e221f44704987918e239a2bec8dd0afa261c44e46f1976208945d742f38de20bcc4a68b2685e70bcc59f494d96622ccc58f894d1639230611488f28ae315c446040b791d609a41a080b7058928a62e885d704ad289e46388e684cf099c12546918d0a1a3c34888e511ea123c25384fc944b2384372850e889f23cc247844e942f15d42bb8248834f069c0d188fe8a6714dc2994977851e132216dc8f305b610dc13a897707dd278e6428d21193234446568a1b13fd2786477839b1001255e585875911c22cec59e81a9163a1a22183c30711d1200647782871001050647181410aa924f637d856b0b6d249642c890f995232ac3548c8d0f6519be470866f0bea1942031c06311bd235646f86f70b8e16d2452c71f0e691d4e077875291230dfc47f48038afe16d2400c37906dd15f646e853d0b8615f23d7c8df1046173a3a9c3a50ea50c9e5c1821517090c964768325124a0c9a3d3c7af0f4e2e0c5c28b7b16de255c5b644b5896a242c47a423f8ac208fc38547ff88fe2294503456d91be2a542b682968f5b313c62882d30f5a23a233cc7ff0cf10ede1db867887330edc400431186220e62185c30b167d1bc61798b408cf3278440143a993c2340a13fc27f194a32f21d3c3a7122e0ea461b4677874e30ca21dc3a7186109fe13f89e2876b33041da4439869223b42ab86790cee16b2114c43911d6224421d4225844a238411486f111b90b8e2d08a1681e703cc171429581e20a52456c3cd115920f6476847b1079199647386fd0cc9184607c861086db23bc1cd828706d9234e1cd893c913f15ac37a85c7063120ce46988e68a731a3429c8832826b059409a463d91e6123c31e45698e9615a2369c79d0bb61e7c40945e79a32346c2f386d2877f243c4744273877e09cc2964473921611cc44f845a84c7097446a82628eb31e3c3ac4a238e4221ec2de4a2189d21cba50fc3c511e5287639088e8943732fc1da4a198a16155250bc2490282180c343872c942b23a443f84ed0b7926b647084e10a1d1cb62f985e88ad314142b443fb91c623ac40c872d13590a661fd88f0819f033c14c88dc91af1c8446b4a138ffe200216ecc2518590b6616c82dd11fd14361bd83a30a5606a458e406380c614344714983995221664f18cbb04fd07fe42c8d1a80d307fc472406180c201a40f946718ce2260a508c6970d2a0922507c16d04ad269600f801d127623742e588de8e1f1bec46f42dd989e0b7462842e38b421c5c38742d998a2313c16c82e312cf23ac33588e885cb313c4b38c5085bb0b9416e88ea905720ac1d947138a161c4a485c4a911dd05de4708179123205da3a3c6b3134a1ac2071c0e311b90fee2fc887d0ac10a56201890a851f0a5414788eb0e8e23a208dc3fb023604841fe4a0d816e093a505c8e516da1ab45bb8b8c924f18dc30bc9e1124d156e30b89d488c308242ad43f588ea1182058c3ed01620fd241fc8dd06fa2374066883e941323c42fa8560940f23d424781c708b128165c18b850d261b44480468197261a045b68b7692b723ac161895b0581136626c88de87bb0f741ef8336940725fc36782568da7103447f41bf97061b4c5c241bb837606fc47f4a01995a348465f8d11076a27fe4f08d0093fb14f412b49fb881e23ca4fcc5370e2e092212fc33d12b60cea12ec25d04be23a2298c6fb0cc10246048853093ef218c001824e93eb000c1a8824e829b05341f649f3827208840f849f190f626f24f7c8550e7927b63108650846330e44758c5918b619ac612876481bf1cc4089823104ad017e06e805f01bd07065988b3303720704127457f8b8615fa4cbc8df0632265c25c407d83e201f40f949eb8a160c62443c273110d277605c824e8a1f23842fc887d0c95018e031850f11d52656032805f03dd261614b8a948c5311c44c244e58aee18a428384e4932711d418f491b91c6051c0d08198902709f412b473591da265439a42ef85de344c40989dd123519962b5833889df0bbc33284ef18be31c462c899285eb0ee458f88e311c22c2c0d482f5164e2cea494c2ef0cca13bc494494f85de253a4f4c2ef12351e2617787888fff19943ff43b389de19941d945e185de178213fc66504fd1e3e1dc878e8c7f245c31f430d8772245c027830d18890e6648b83988c3b0ee4027861d17490e9e48b83a68f7b245c3de430b87720c2a4f3c3b905e90cc602783b906610bce1dc82f28c33013c48b83b90c3232421c2c3b9122e013c1c24785809e0ee448b87848ebf0ee4027875e8c370ee4027861a8c87013c48b83b90c850ec602783b9122e0ec46354757809e0ee43ab461f8772013c30f49e5809e0ee430e8b9e87470ee402783a286f70ee4027837a852f0ee402782968c270ee4027861316f11e9600587a48f33002c3cc481b85de206a23ec2ef08f91e36177878c8c9b0bbc326463785de18da401c4ef100520062778800876b19941da43b78cca33141db49e389de33c24f0c4ef19e509862b785710491097e12f826111d918e60a882008ad315a431c88c090f314a45c846d590ea21e4480461191be03ec27f858a8b3f238430884e70ce2167a369c6d50da6095a489c275066d09de13b88f281c7038c48980e0934302cc127459f9342) (ReplayFast.packedGroup 6 0xac230fc61f0c7d2b16478842307a52b0e40289ff1247248c4f44917888e245a560c4e90db52afe1e68abd8bf623c21b3c36711dd056e68c815b1a3514366418c95121e14346544abb942e092428382d6871f089c1c782849573092455bc54d0a712ad64788ab38e4221ec45a85608f0b1e141c2878715630b4c61143fb91be238c47583fb0a16208c45243d387a623c2242c48508ce1172415c7650f0d0abe4748381055d190e46f88230aa216da027c04f0c863234354882a89cf05142ae417589ce17140ba46058c0a09221d2c5370749181612d860495371c842ee44158d2e10524b8cb1d1536238a486c50b0baa15ea221c10f0885104e47388c7082518c640c81d90b15153e61d88eb11d2309416989708253238c094890c8a6718c43018a40882b153c299441391e6105447a8413091a0c02557c3af13610a9615281729553089419c4a9b8eae2a6a553c41d0a7a159a552c56b11bd2a8e34a86970af628442d087238e2e1c8a1ecc54107b12a8640a87210b791c4612487110ce90fee1fd88ea953f231c4734a9d92d6093c1a8cca106a2328a54dc52b139a0eca4d8c9ab13612a6607d89b093eb3284651896b13ea155a265c53709952a5e3fb8204952714f44e246758cea19ec12b4a9191be1bf41d8498f81fe03f42bf85b5131e26aa10acb83042a2e12547c57f0c2213fc4ccc9990b690fee2bd83fa94b72e0c5c64a318e2e27e24a7c109022a199a46dc8f511b5245e1df84e90c4d224613d825687f723ac471850b104604bc1fd4369856e0da23cdc79b136921e62a5857a8f171e143c346f18f3a095a341c82b009e14361a48c7689331e2c27b43b991de23a41dc889105650ee647780c5112223fc05d836e8283319424c814085df12641d482ef129e28c21d9c87914b61432027cc6514b621e437883b3122e013c1dc868319710bde632849905ed2a3624c82ee89df319424c84ee93af21e452d89d69253126449449e9893227a23c3cc650f0d0c3643c8a5b0de20c3230eca5b10f218723e9cc650fa5144e63285128663296c198461998ca296c43c86f10c311e1652d88790f091d7e52d88790ebd186e52d88790c35190e632887914b61bc4321475794b61d5a30fca5b10f2187a4f2ca5b10f227921d1ca5b10f20e8a1bdca5b06f50a5e52d82968a5721e4295461390f2296c30947a590f21e92005c87900162d545b5428389320a0a27bc49909ed2a2e6328c6e951321e45a94a8790f22d42542cc6518e12366477889111fe0e541b7408991ca083447f8089037a08040a9866887b3205446c413d827a11c41ec495391be1bec2bf85258a4a16da459c8eb1046141c25746bd91ea117c4a984568d77011415745b18d761af21e9c13d08e20f4a1d8c8df0ad6208c47b89b0870b21e46328a5b070a1e1c53c83b0841314a45b6415b947209ec431414991ca052447282090b6222cc0fe415982b2056c2b04a8393f220ca53ecb8f16b21d7253dc5950b791916285812f0c891d8610988fe8a3f238c285888f0ccd0eae3b083108277054c2aa408191c20124470813b084605c201bc081049d00c601880370a3d00261d58008840723940a8820294f330e41728c3a893323cc6b284991acd1e6643c8b530f3129de5be868094eb054c24c82ea936f110c4c4841a8e5f15ac46f42fb815216d210bc8e905f6045c4db872e842b085c10a824e94e723bc14780cf09460e6c47588df0bd615ac46e4a71891a23ca43ccb4703922d2234dc8e516de2dec43c41c991ce1a6c0e488e494df23d4249897894db0c642c482d692f323d44bc870894d70e3447449e39a1e32a44f14a69948a10ea533c9ff1a2129963b1863e94c70b34163492d8f6620aa19fc33f125a0d02530c44d0651297e1b288dc94bb296c46f8a950b960dea4c2c98514b729a40678a6a94b32d8c5bb8a3294af10ec6234a5591da20542a085dc83e31d243a58248812302440f84a53848e29460518336949f23c443d85be92f325e422d431386260d024fcc68b0d1a092231dc8ed0e6a27e42b3414d91e6212c13a814c8bd318ec2f44a4d827e04f42b0489186ea2242409c351100e204a2edcc4f0bb63142525c311171a2e8a524cc4f148f1b4c62849e390b233f2199c2e910b10c46378831085ef1bc43d38b7d05ee2e443de8ba70f9e0ccc289843b0faa311c5098c5d100a31c44f189e88c7f1bc431f4a458de20cca3ddc6f10f75207637882f6870b1bc41c247858de21e121d8c6f10761204e409824e884b207421288e894870cf419d83af04ee1c9a3e8c8e7118626d230bc46508d6069a03dc8f304ea193c03d83ec8ab700fc19b405d8682017419b4141985a312407a87bf18e21f4464287d51932284c65688051436185c4f440f59892156a078c0f501e2238c2858140948320e43964a3f8d523232300cb910d021ab43004a3d9216231c22f4a3b91d2111c31384eb077d28e64fd8937049d2586472816b1336258251bc8e50df22844124860309f519fe598867f166528d6471850b0dfa05723cfcc4f0f3e3142519c529171928c667b8cfc93ef24dc4fb4a0f8222283c3284907920e1c0c46f428588da0a124c5cc4f18a203544c646538ca6262c3284205840a23b2517c00504ad27de4fd89f6945b01ec1fb48a58a9a13ca102c9fd04091fde47687f7114927264e488f2841b)))) (q (q (ReplayFast.packedGroup 6 0x172c1d982d916c6031a0bbc8e5045a136a063cb9915b1025e05484cd11d5014e47088f311d2239c5cc88c711ea123448588ef06020ef467b8d0b07b634641e58cb7134e230469480531096073443b845b18ee237c54a856d018e255c2168437086a2a1c4758c39012e30945cc8b0b13ce0bcc3cc8a8916ce1e9c40e87bd0df623d4246845b08da119c18083bd19ee0f3447488e11a52109448c8873051e29cc3a8874f1646236450888dd14fe086c19c85cb07661b9c5b18b5914ee1d6c5d38a6903c1025e5908177012e2c620bbc8df0b96309458589e705e61e64544856d12ae2a1c5b387a7103a1ef454a8d5311d2238453f83b316c629dc5d38a450876291c1888ba314fa14a45c6875b162205da063c8e711c61be402988e111e623a45cc88c711ea123448588ef06020ef467b83c907960f346a989a7118234a40d18afd084a2c840f58049163205cc063809683d7237c2e58a9511c6342c1ed8d1907ce2c2c4708a7f12520ecc285854f0aaa294c35584cc834723cc47388c711ea1234485830111d20a3c591890c80a7238447988e911ce2e6446388f5091a242c4778301077a33dc68583db1a320f9c6a98c251616279c1798a890f3234a414680451646237453f898512ae2a1c5b387a7103a1ef446f8a950e221bec2b585cb085a10dc21a83b311d630e45b18a77174e291421d81a3188e1efc4778cb7184a23a464681c712a22b445d18311185a291c07a8c4318ee2a141bc87d305620dbc27783af18a226ac36982e7003a014a0d1c45b08ce11b446c81a3043605e40f081eb14b51c4647388e30df223cc47488c711ea242c24688ef06020a3459188dd11c2011412d8b99077a33dc47883cd1aa6269c4608d2911be24342b584cb0b962bf449484250a3e142c0b985d513661c4252dcb590eb5014e0298a6083c323d465b8d5311d2238422d846708ea236463b81a3148e05e418881e114b62e8a591c8ef0702233c1b3490d91be238c47988e71732231c47a848d12160c041de8cf71aa6269c4608d2911ba132c2e5890d12512c8647488dd00920e044098b1895c32e9c5224adb984a2c2c4f382f30f321eac40e87bd185a31243df856d12ae2a1c4708a9514fe0ecc5b18cb711de23a41ed8d191a162b9457082d3050e0ae456d4929963a29fc4c28957150e2c2c4708a9507662d8c1ed8d191a162b94294854f984a2c2c4f382f3151215b44ab8a8716ce2d8c53b8ba7148a10ec3cc87a7103a1ef458e88e3196e23a46468b6d15a22e8c1888c2d01ea312454287bf0fa624a4545854f1646309461680f5150a323465b8b0b13ce0bcc3cc8a890ada255c5438b670f4e20743de8c490f7e1f4c4948a8b0a9e2c7447188ef11d20b4c14389e1057231dc56d8b2102812c8e61c8ae118860c9c4bf84ad09dd2c86193897f13e9133e26785109637346451c8d1a902722a4382435586aa204a111c4a106fe088a58cc8e900920aba515ca2b11c5283602e803b8076283258bcb3b150d2c564b18a02962727d44c143d391e20ef41e9443f887e2cca09ec42302792c460f58b5886ef0e541bb873a961f31645454921850e2482586c27d1451025e477828907020e3c4708049044205cc41d870511a20734043873b01ce119c06b8395012e23fa092c1250b6d2c1e344852a960b0a3c4ce4b0383960734123499d933a23ba580c04b009216f2147c28f11dd06ee6508ca3153a0d4c1a681ba922f205448b4aff97460c4461644cb8d2e132a57ec9a710e505de4c28957150e23840d48b0b14ba14ac5b1875b15ee2d6458f81e9030205da53eca7f130a255c54388dd1616238446f8a950b960ecc5b18a7d17322e8a523cc470f7e144c6128c8d185a05046218ca1194613bc4068c4f188e1efc2898c2511d232346168141188625ac52384ee83c307540f0845a95f7323425689f5159f31743ea8a85142632144028c99159d2be653f88dd14b911862958b62814f01a4053846095ef237c54a85cb0c252bd647188df0dfa238c31a8c8d1a52237c54a85cb146a147c4b8843914b22b240a047ad8a561d722d9c44d0b651ea66278c510f5a1ea44804af395a22e3429589df03812bc66508ca312d6204a4c7c545131d1bce2f084f78de613da577c76514921e1a576cc2f1885204e406881295d704ec0fe4ae19872311c6468b0b11c223a46128c2d01ea310c54287d3125213bc5458c4f18a208c4170879d0cea2b8256dc7cd191a2c2c47088e9184a0ac41bc8c2d18ee31240a0851309de19246508ca306a218fc403867515b52ba664a8ae798b22a2c64042d5989e0b546284ae5987623ac65b88e9184a27841698c7715b12b8e3908a4e95c32b6c31f4adf842a2b760028a0295b72b1c3b1467596622ccc0e0827b0ce92b6658589e705e62a244c28957150e2d9c53b8ba7148a10ec62387990f4e20743de87cf0a26323447082f709de25ac1a88c43038230b43098a4a95af32345bd8601174e291421d8b77171a1f3456acc47174631741888a85185a1f4c569cc4309dd2b465b18a7c959f28044f44acd86222d8c5d18a7d96da282c5bb8a7c959732544c145b386820cf413485b295932e8c18849dd868201744ee4ac794fe237446f8a950b961d7a158c2b111d1120e24180d30681119e241846708b50a1602e83ba8447088c14242b38a9e2a2a158c2b31232) (q (ReplayFast.packedGroup 6 0x10ec3e68513125230ec15c882314b60ac41bf837504192b1648588f311ce231c0634a8f856e31dc47188e905a6237461286a90bc230ec3e785131252136c5434929996e0b4c4db843b188e31744f287d7142620144f48d211a2227fc50d8cad0d6e2c3c4948c42856f23a4143880106f20ada1f5c04907020372125c24b07d60c020c7cd53141a1f5c509880513d2348468889ff143632b464d8c81119631da0c5c8df1046230431a84bb152202a451a818f031607e22ffc8390d2a17b42ff85e89517123438445e191be142c38187ae89ef13dc2f08d1d1a3e12fc67b882c9513308c53e4925904a2492543cb5916c21d6c0a04a85993632b253ec649161e02043358c3b0ec9281e1de8471140d29a65ac861b14ca08241524a6188ea281a52dc1fd015212ea20ac56f08291d865c18b8504321d8252cc3bd027a11c41f18458949b23c41de8ac4948b2c2c4708a65054a1b3c21fc43f1661278e4f18d1c94873484519cd1913ee346a4c7c8ef073614421b4c36905610ade15b82b080e30724038414d8026003c0a644cb899623ba3ddc98f11bd0e9e3dd83a6903b20741d347bd8f761ef21b0c81d0f790a0e14183608fa72a143e94a0d950a321a4f2ca8519090c2e1858a8885e70bcc54449b7975229124b4cb3d150d245e48b88e88a9f153c477493d84be290a498c96911dd0c1618288ee8de31bc4477446788ce23d226dc4db11cd05d60ba88dc8e471ed43914485890a23d23a9c93d11bd1a1e075875281e703bc079429581d60a52111c4270445133e26788e68a671a1c29943d987b223b210bc9b711b9043e087821689cb1d14272489f913e237a369c6d315a1143628682e88ec72964568463f8ec618fa15ac2b5056e0d9215dc0cb126223444ac824b057625ca1a6caad15560d3449d4999827e24324b4c37d1229255e38784ce8a6323942a88530927f11c422b492997322bfa491c1cf03a21c1241dc8e102ca20ea490c16702ca091a152c9e50c7d01660fc805904010a8e15182a492332e341d546d38da6296230ec8df01f62a3a188c61d0621136e34284da921b23c443d87210ac11ade64d86b71901234e2a385648b17237c2bf89990b15206640289228e6f1fec39b47998a561d6a3b1c75f0a521d8a3c2c5050aa90bd617a8a868e230e6c4b446f592ae2a1a040cc5b151501c606788d1067201c404046f1850e2672374c43b15a91b4e1a98b8c868328341a046b793c231da1a7ca1b10b20edc177434b924223ba0decb31166607040de834b069e1ada142c275050903c6471870301e1031606282ac89ff13fc2da43d7955a2aac586893a87ab23c41eb893f07a9174e37a84ce8a9f25644ce45398a9614e226dc6e7099f269c19c44cb8e860a3c267444384fa262a1f3c9b5136d0d4e3568b6e83b3076431f434d800a28a2173c5df0f090b9653f88dd1616238446f8a950b960eca118ca3311c90206112808084370ea468842078ad6237a0f5c79d05c2078631f867503b31eb43b141b9984a23a44758c3b05a620aa0d1cc4f18a21e7c37841798a02265a095c4430b35022658588e111c62c7c0d48b0680a72a2c17282308047239c46380228077310c587402391c223cc029803b11ce23bc4728497118223d40e381a3128611cc53780c7098a119c26388f1079a0f9c1e483cb08da21ec39085fb15fa29342b088eb11be1d243a5828f14e610dc2158433073622f41b7851111c6294c05f86e90dfa00ac011808902562aa40bc41a3934e239a01dc8e7118e00ea0c4c743051e2674475414195a214a45c6403b91ce014c47988f50076031c48588f48077123447088c1079a0f9c1de88f110f62bf43a187490e960a3c47788eb142210dc1cd88bd11c6017431a86f9121629cc58285111552237446f855b0996212c0f88023004e00ac30182c50cd217a409f8179037200ea094c43b028103c630180f0823f3284651834d06a623fa06bc8eb187219ac56940c791ea12341804097823e046a029c8f311d2239c46388c3118a23d46a988ef091a242c18083e707d20f2c1e480c711ce231c47a88f3091a242c4778301077a33dc68583db1a3232dc6a98c251616279c1798a890f3223846948b9900a6025c21b81a902ce06244758c3910962c7c17a88770ada2a1c63b868916ce14ac3d38b63103a29dc3de8ba7148a10ec523831117462b4429481c5171a237453f8af6812f238447988e911ce2e6446388f5091a242c4778301077a33dc1e483cb079a354c4d388c11a52238c37c809711ce238c37c805311e6231c47a848d121623bc18089a711d22304015802f0b4e2c8c1d7839b11be068c46e88eb0252234c40c850b03b2174a04bc84b039a068c57e8425164207ac1c088cf01060db404b873a818f23940e384c5098e119c2368c77018e10b421a817711fe23641ca828d14a5031e58589e705e62a241f388ef091a23942b68957150e2d9c34d8a9511be11b40e3852916de0ef467b8d0b07b634641e483cb07d232dc61288e11a522c740638c251616279c17987990a521eac3dd87bd11de15b44ab8a87152a237c1de8cf71a160f6c68c88e911c223041468b2311ba29fc2e583b314b22ea4522843b173215b44ab8a8711be172c58588e1152a0ecc5b18b1d196e30946948af515c9031e4258a530146071406b839b03fa237453f8c39040e) (ReplayFast.packedGroup 6 0x14242b840df8286037c29044ff81f218721dac50d076913de47186fd0f09134e33b8c468887110c2b94485933613ea210c53d0e6d0da661d88eb185e29f46218c2305a62c3a048c41301210c8634285b10d4d0b8e3b08ad685070a0c19042ad91ce1a1437c83388457311c3df88e90a26291c57d897f075507ae61288e9161e02046278c5103d61d920fec1c1162d078e2498a50831714dc2b140bb891a0c02048c90b11e6230405d887b11ce231c0488afd079a031a0c2c94f04ad024647980bb0e8623ac147809111ca239c463890b038e03640c5809111ca23cc05d874311d6239c48588c7038e0364503886d051e008c4ce88eb086e238c46f86fd091e23742b588c9102a24342f68184831707c44ce848f0e42237440a85370ac623220c2c61d152d024647980bb11ce231c43d88c11216024457e83cd018d05ee5058ac8824f2ab45148aaa8123239c05d88f3004602440938ab711bd024605d874311d60a3c485899d0121031646f88e3129e13fa048cb0b13ce0bcc0058b5916ca1e9c47980bb0e8623ac21b8b1d164e239c47186f918761d2c3a48a1110da2e644638d53196e230c4d388c500461aa44608d291216238446e8a7f102a10544c281f10d12180c4b485e90aaa19a45b0813f0bda042c5be8681083a2b841d3872f06722aa4371809112a2071c5b68b7706ea2b2433b8c470f7e27543e988df152a0b942a885cb0a62031421088b71a1630bc3d48c43161e28343eb818500da22e467b83db1426346440289e91a4234444ff8a1b195a326c35b817b190506162b387f109a5024606c8091152d05ee611882a812302442b3414191be154441181051575024623f8090824f1d2c3a4874305c628aa06cc8db12fa130a068c97d08ad03163ae8a6513be291205dc0bb11ce231c0a088ef11d223cc48580c5019a063a062c8e7121623bc47488f30176231c062828d031d031648588ef0a4e050205dc14111de239c46388f3121602ec4678a8a817723cc27b88e5091e23844748141009223bc1c080c511ce231c460890b01b210d44a38127079a0f2c0c5828f0e0a2bf4214873b08b60ab405d88e511c2028c20c81fd02f6061411680d10e1a08ac47f418b91d20e041b3412791ce242c4638a8b11e5036601188df11c2242c47788e902820e04473836911d613dc46388c3134e231446088f311c61bf4285855502a6237c474838106d223ac28586fd104623942478049018a088411184c30316213c48f80dd01b20f2c382836681b3239422c848503c608040fe80d90152049c23b452791d20e041b344f791e6239c463814111de242c27b88cf151513de47088f311ce23a4477814109ee10dc47589a707020124011890b0a4e22a41b3828d0e0a212c09a452791be208c37d85510ad61ebc3a985070b1e2a8c19c44f791c223a40a088ef0702239c463802311e6242c27b88cf151513de47188df11820da447580f1120e0d9c50b828f08fb20dc391436991d20a1c1b443e98dce1992062c8e9083e0312170c2970d11092e623820d98ba27920a0c141041a071c472420d91ce231c6a98cb7134e05040e48b0b14fe26143ac88dd11de309447480230d5223cc694890b13ce0bcc00588e1041a10dc0d488eb18722c5c5b387a7038e2e645b6818f06c22dec022860111be2a5417285e115c2172c41185510ad61bec5688b1f087626fc47b8aa909b62b2462389d910922d645348c2d01ea1efc67b876518861f4c0408a0d0fae284c685880513d2348468889ff143632b464d8c830f0e0e144bf81a2841b239c4638d53161626143ac88dd11de309401188f31a52242c4f382f3001623844718b1d0df21a244b48b670f4e237c17285e10ad62d8c4758b7d0d021ef406383bd07b6342c67b8d19151d063e0e6884b039a072c3828247049505066128b0b13ce0bcc53f89850eb2237452e896916ce0b945b18b7d0d0205045b78763136e10ec00587a70f7a083461c8c470f7e23cc472848f11de23a401186a91a52242c47082230a52239c46288c7118632dc52c84c319ee31dc28982e107d20f6c6858d190316238c58f81a9086a05dc56383ab185a03d4621818f161e119c16c42e1921623cc47388c7018d062e46f856b11d6208c460818b0a161bf439587f706321c74457879a8283238401188dd041a23ac2f088e3035229fc1728b0b130a1d6452e896916c6237c2e58a95163e184c4798551184a279c179800b16ce1e9c5be86810f7a208c61c86a91a52242c0a089b70876311c3df82e112fa0ef41ed8d0b19ee346447389a7118e15ac37d8cb7098613cc4df8c770a0e144c5518b9909b60ce45648a690a4e12dc61680f50c921d942b380810fbe10740c7815e85c323cc48588e7118e031a0f0c9690c022db45b081e116ee0dd20f0cc3911d630944748ae10876311c3df85130faa284c5648c2d01ea310c4f28c99195a286c4ff8a8d19fa21646548c9519022c3c0408c4f18a21e7c3b2879d05c2280c0f0437582822bcc5c6852b000a2c5215cccff1a1e348c31b847d050613dc190420d961626143ac88dd11de309447480230d5223cc694890b13ce0bcc00588e1086610dc21582d3050e238c58e868912d22d9c3d388df05ca2d8c5be86810f7a0adc63b88e7118e15ac37e8d53158a25f41f483bd07b6342c67b8d19151e23945b78763136e))) (q (q (ReplayFast.packedGroup 6 0x23ca30ec2070e1e136a30cc8dd09d2171439c438f991a06f2035c0e900d610dc47941718ad6136a0b2c7b90f6a0494201414185da20e42d0812591be1bec0a0406b91c223ac477817111ce239446f86fb01d214242f488f311de228c0b288e900d6169c1d7839511d2238458c828d0702012446f8435085a0884063838f031e20ec590884b08ce020c2b5808711fe02a409280e682e30a3c3a18b1880d7123406788cf00d61c2411281c912ad059646088e70a1210c430c887b115a2bf2035c0cb11c20124035870509ea2342035c8e102ca01ac0b8461991e623841e985088bd3142447088f301220f4a2b6cc95185e18ba28ac8df0df626c2218c0e9086223ca284c8e7118e23d2248c74311d110ae47388c711e90dd600c8374882726ec52a4375802e006c36442bb98ba1f4a15bcc770f650ad653f88dd11be2a5456385cb056329943568a688453186434141fd91ea0ef4246849083c319ac61241bd91d623a4611866b185a31743e980d681d303a4479416b943a16f2098c7210ecd04a64758c390cd620aa074c7a9121614543d488e311ca239c37c82291616279c58e8b2716da0bcc00588e1025204c40e486990d0a1a5434b8b591a1629345b28b7b0f4e07f40b5842f05a634a431a80d90ada31dc3448375136e0e9c07486a9080606f447782870df21b7446f85050ad20c6c52f41bd984a0ac421d88dd0f9a2a9428988df109e154461d80c5056903a647081c911de296467b8287044610bc69484330856354c1148b1d11c6123437880c708ce236439a88dd173203a46128ac90ec210ec46f85cb15b505ae47088e511c6239c09881290f521a5c34a86990392145411488eb14b233dc0de84030a1215ec0b541bd996e23ac47088e511c62c2c4f38b1d164e1a145b682f316b22d945bd81fd00161e9c34c81c90df208a464680c712f622ac6948c250c6a237c54a87bd052e23144618b990d1217a40f0416b8fca1fac2574131825214543d488e311ca239c37c82291616279c58e8b2716da0bcc00588e10262309415d842f05a634a431a8a4d11de0adc1588c7711ba15b4552868912d22d9c5bd87a703fa1ef40b586a90f6e2584172884f0c3a1d8c61d8d0b0f9e144c15a416b8262309458589e705e6002c58e8b27057614543d4812911de0a1c2b6868912d22d9c3d388e111ca238c5b68b7b03fa1ef447382b111ba2a9453f82b718ee088c65b842f0c6a0b4c219842b12ba1be41148c8d082612341cd88df152a2d641ba88bd066e01741b785cb136e02a40de80bf087605ac06283110ec21f342ab8c2d0c3e144c07a86490faa27945878c99190220c464a8a1b19520edc42c8d2905de228c6a946e98d9e1a064ef843e856b354c3f280c713560ef44ec8cf712510ac64778287056a0e04158441391c618d446f86f107d2237215dc51505762394473822911d6213a15dc131184a04a428a87a911c623944738b0b13ce2c745938b6d05e6002c470848d11de2a5414b88a30d120c044b483db077a0f2c5b38d1919ee2dec3d381fd0f7a1a04471822911d6104c47288df1146354c31a8d0b146a34a465b8c8d1872309437c856b0f760aec0d1837517321f3c4db86e88d032374024838110262c8a15dc8e30c6a0fa2098c1290a2a1ea447188e511ce1be411488e10d0210bc31a884912c223bc1438a4d11be154415d88e511be154443d87210f721ed44dd86350df22a9430e8569080628dc2d08603118a230c43985310eaa1f9c3f188b702621d4c12b89ef13690aee46e838106ca24541d780cf119e0aec2798279122d212647388e30d0210bc31a851504521ea4451895d025223842468a4d060221ec45686bd10e623bc14784cb07360dbc2ad82a71092212a48bc505080522fe03184949093009c24a468191c6239c3d488eb11561234463830082531ea4473822911c623944748849117e10bc31a81290d2e123439a412991ce238c45f842f0c6a212461188e90a2a1ea4472822911c204a43dc83d511be1a041e683e30c061fb429846819092031a1eac8f1077a11c41ea83008253238c21786351a5225746a988e50df208a458589e7163a2c9c5b682f300162384646848d06020f341ed83bd1a1634644788cf710f623bc65b8873073622f4147818914e60cdc1b788dd15f202a418a88df17320fa44b4816b018a31dc5ac837516ce2d842ab8ac916f61e9c340836115c204a246dc26109b522fe42488e90f52239c47188eb091a0c04455c22912f618d435e48a580820cda427c7b50a4d1af61e686bc9093145445187a991ea231c473479b931609ec2b9478581ee155a39bc8e9102a138c25e4735839225e422d870911e211fc1e6872110f605641f1471992f22afc38446bd877a2af235bc38106d907866a988e516b2036463b81e083fb18040fe8963162d199e2ab8ca88a2b23cc33388f512161454063466991d21d0c48b4667918e239a1bacb5916da23944b4891106e907f65c88add03f914560488514840b199c10245ef91d630ec169803a87c707c42f743d587c60f52333c7190e6918be6218ae683fb2e4430089df03f917b65018003042917a6471850b146a10e433345d583921a3c38445b188fe22ac35e452791c6237c28588230a4e241c2ea8a168aab152c27943f5838e0fd21a9c3ab06a60c42293c6fd0c5e22fc50b88a48287) (ReplayFast.packedGroup 6 0x25ac17c476391be15fc12b85470971046e128831e8233231c47340978236025c08c83fc8ec326242dd45718e960bb42b8475591da11d418f417182e2239a0bbc8e5038e05da213c4270e7325240ca4735877a23ca046c08d068e0c8a2cfc8e10dd618842cf466f91c21884337472d8432239a11bca09046e16fa393cd211a2227fc50d834919591c8e58e88e311c22c243398b0684cf28b41f6424d849a099a387c61315910bc64ef80b4830332ac42c417f830205fc15e426984d21e84178460196c21a6c5be86008947033c2514307902e0c1a01fc03f09451bc62bd8aba8dbb0e6c02ec27500b91b4e57188f08d93015458d4613930a1e3c5938b1716c6184c3698208871718dc1c546c591ea11c41de84568d77237c4da87528d73205c1be80de8c4f1d0439141698ac216fc0b4862681eb30e433b80f48d331e5c51043538c360d4a152cb6f0549154e46e88150aa514ae36286c28253308c094438b8f1a126410c8282870f0f341de890c83830e1c1c540b596622ccc0e088e10ce6238c4c080b4875723bc468837d09910da61b488ee8623069402a8196841326143c78b27162e1a242958a8716b2186c1888209075503ce0f880f304910aae193834c84d31ae43d182f0828b051413482aa8d070b7c4c6451d91d21d0c28e4427865a109a336c15111c9198638b86408cb7016c123436d870223441b6463991ba08841f5461d81460d02134c2cb04d1181e0e38b6c8bd7144c3ea417d82fa1214481436991a21322190c6e50bf2194216ac53f064109a613482c681ab2c3c1b482d501aa085453245e98ce219b21ffc3ff118e23d22eccaad0bb22aaa2aec8f911d11426581893e897b23a440a88d711d10ffe463821907fe23ca257c8e5142214c2248c71705310e0e1c183af06dd122e4ed8248886b283c383440d8972267c23b4407902a13b425e4397872e125205ac1af049d029605a80a48583015416041ad881a101c47f40a5814a0fba0d5c1ad035623fa218c85915d232a2216c24f07760154164442b88062ae2213c1530cb6064a09ac1cb026901ee479848d00f507fe0ff8d18884b073404143ff878a031a1eac1c906710f4e5708164877323cc24689ca8013122c004438f80c613ca1b8c2250dd603721a0c8e5091e05440fc430f91ca123c31c42ff8eb22c5c17f896885d71bec187414d91e612340a642e391e6051c1ff82ea8557157414fc05505a2256a125c8e909da21fc0f885bc84570e6c1b842199216231c47a41d7916a17cc39685410dce054c20582008387075c0e18afc842730e447587cf0f96313c628879f188e1e7421d8a03031f2e344db40e98eba261404440c3902a29ea035c1a10681008e011890b0855008e0748023086e23ca011c02301d21424218806b0186063c3dc87b5084a34a447388e1035223944758c390e861d44479857b11d230945088279084623c441c821311d623bc14785eb11a2233c27a42139616279c179800b14fe26143ac8b1716ce1e9c4728b6d16f618043de88dd19ee23c465b87b71aa61aa446f8a9505ca178437d88230ad6172c3b18b1f0f5e26a43dd89b70ed2276421d8c51188e1f3462e87d3042623c445a85f30dce1504117832084272d641888c2d18862c3c50687d71426342c40289e91a4234444ff8a1b195a326c64087ed18ee14c43e387c502ae15820c7c8e111e6024421b88f111d6108c24840c381d2030c21b88f282830a7c15584c88187239c01180c308621424035842511c21edc4608afd11ca1ee43da88eb11e60f540a041658876092a061c8e711c2142404888f3118e0f52011c0e9004610dc4794023886223ac0b28743184a2c2c4f382f30016238407481a9152a0a5c3ac8b1716ce1e9c4728b6d16f618043de88e711be1bec284802300d623a421188f1115a10944518d5319ee109c5398cb711de0a3c61c80c31a5223cc6858435018e2c8c1ed88dd05ca34643dd876316c626dc21d818f14e6136a0c7cb590eba08ac63b87c70f8a0de42b085bf06de2e640b4839503460b8a0b2c5090862008c03584251182239c4518afd079a23cc246830081eb311c1c7406b81d201ac21b88f280d710c428485e907a622b40c787e50fde1fb465b87b71aa61ed435488ef11c203a40d48b0b00d629fc4c28759162e23945b689e705e62d9c5bd860100161e9c46e8d291182239c4758c390c5e23a461282230f7a0594147875111e628442168435018e084c1de83db19ee342c68c88df152a0b942f087530df6172c2e18763163e057c3af81a3136e0eac3e7843b185a03d462187d3161e28343eb8a13100a27a46908d1113fe286c6568c9b19061e1c3b28b990569059646e88ad11d61f943f787eb0fda1ed43dc82ed0f6e239457e8727095e21d4462810d11e6031c1de88df02ca1d4c37d85c30d2a1f440af82570cc222bc0ab8606831f03a40c7843711e5063e28485e91146063a109cb83170a086410983b8831f1424479848d0c3a2d6447080e903522c2c03589850eb22c5c4728b6d13ce0bcc5b38b7b0c02002c3d388c111ce10c41e988ad11d618bc61287bd11d232dc61c88ef1a52354c06383bd07960f6c67b8d0b1a320b943b1875d136e10ec1158c7701b20de443b818f0e0a1aea115c22b148e0c9c1d5461d91ce01ac46e88e50c3918be43d874315f90f4e28488e107a6)) (q (ReplayFast.packedGroup 6 0x23945b686ad10b906de47381718df605c20dac30b16b2002c5b287a68007000c58d411f837606d40db811e89eb212c27a42a58c360a92094c12911d1194e32988e081c3237426e8a6b01c1109e471832d02a6109a35bc08f08ea072c4f942a585620a9233dc6b711dd192e0e0873a8b4722d454d42e9991a0ba22ccc04b0092192a274c48d0b45043e47484e9021e16622f7cd191a3621844fd8b311666006c1a2815b11c219ec0b6c1a911c5014e2f78053161d058e0b1816d0bc9037e48280de8ecb239c463870f11e50206587808114f21d92004c2330011046e08d88ec92c729944aec01b0cfe2b7a4adc4370605113e4798271089d0ffe1ff88e683fb23d423881fc8c732374043863892af11d4476494f914e03424a5ccf719fa086454643b9943e0ee24a4c8c100c61e0c18146cb8d96083c47247398e72064a4a3c8f5091e08640e384c2871330ec47586f50f9e2ac421d411b8712046a17fc2ff16161bac473430391d60e6c181493f944623a217fc2ff052e2a52297c50b0a5d24be4718b1d0ce6245a48ec60115c1236e31a88f5038e223c24988db0e1e23ca46dc90b0e311f36475839b02891f1e47781c112291efe43484408d3f1a7c3ae45538ebe232c5b6443d91d2237427686eb097a154c0f84009887a00223cbc6e30dda24022a1c8dd11e22054390889d0c32241412b445591ea0f2422a42f98a860be209ac3cb0269117623883bd08b91bd63df87cd14f2311a361c9eb11bd022604488e7130e086406388f28c0f2e443038b7a8d13261434445c18aa214be41185c0848b1e543c982450a5e1b0a172c2e511d11b3e474897f0d9e0b922bcc8eb0e8624ba2b8c6f90a6615c2172c44715822642044c2e505ea236c044898488a310ec3e78c470a262b3a172c8e705ca1bd414b8a9485cb236c47983c5077a23c448e8011001a114403b83cd127e1f1c474887b11de1e5c1728afd131e15e249fc8f3077a23c41e2891d079a24d43e388e8926b0a3c43d8afd111e23bc14988ea85cb234417247c7923a0044006845100ee240c172479785ca240c0c488e8846308c4564417d82fa1e5c27487c692531c54427491d839a212c479484796b2071c5b08b9911ca2db45bb8ac915be2e320eac8e11706277c0ea8846922f2c9c58b455591be285c2aa8248920723bc382838106d123f65cc8ae091f323bc38288d10609213e42788f0882f0f3448a84c911d6105c4478afc91b7071c5cc8acc80d301a457548d791ce1bf429148d391ce1bec267414d91e610dc0a6485d96f62e4242bc85710ba2402310c8eb04ea12342ad8620915723ac61c866b007518861e5884b005a009c15e45e98c4217a240bc88f102d0d1633f834490772924587453b81ee14ea2d2c5410b491de6031828f04ea0e6c21b8779057914ee07c8a9889732c7c47188e1161620ea18cc57f0a7507e646f8319097202a40fc44fd89fa23d2449c0b90859102620488f4912319cc470453b8dce14ea409c81311c119be46388f48b1316242c1856682bf239437d855102bd0eee47a848f0e110b0633788e084d723ac1dd8437058209aa3f5c53d0fd507ce0f981f508fe266243acaa111d1046e476808f08ea046a40fc8df0b92207c2db484f8b7e268c385484991fa237a41dc1a9041116ce1cd85b2805b0284016824688f3205423c48179432238a29dc53b042d204e276864a8fd7170c3fd88d28fcf0e6c55788ea89c7138c5114185946a06123e8c2490e82050a3e5c9f111e11f1e4d786da8c3b187447245e384ea0fba1fec3fd1472293a096c5e3025a17723e2c8df10460baa27ec48d09f915961be8974880f101c474419d8a7e15920cdc8e3033624740ce43458cfa224405a433b83921a3c220426d84da0d1419d422f91e217e443e822e84d709ac12747b9803a12b2393cc8119361fd450988050e4e27a23d7c859069232a23d4c09f063d11f63a7847c81a323d4068845a82632054276888302611d8624b8a528e1f23d41e284a7018d1bc647487610e611a7e4c2869e8767275c1d988e08d7303fc07e812711bd053e29486cf11c904ce0a7813308190c2e1858b3105e6279c5858b0912962cca1c8c8ed060e0e42184c8dd00960c220a2c14511d5075e34581d682d3044c0b4462987021ae2053c0a711c90d4e1a98208840b23b440a82048c27071c31442ed85da1bc21d1c3a30c251a661d1870e86db0db447740d581aa23aa284c50911e915c646d88e68187030c47440bb817623d2295c0cf12ad03ae0758570811b02344764245848a14aa188c31111c505f634c88e882c305840be42eb85d6237a35ec3c50d79050e319814287d30fa4473429f853e23aa1f5c3eb11b9130e26188f481b3036447a47a3898623d2210c42111d91e7e54588f48f3b298447a47479182224a35ac74711c9121647284850d69103620688de8f0f0a4c49a4769940e23d220ac7b908291c4e3dc8ab685f30be465042ff85fe1bd2226c71311d5006e00d801701690076010801d01690cfe47983870c7904960928248864b188c30441f9865a1bec0fc425991da09641a28324858f113419f4075814200bc03a4033858e00cc15e416f82de23823b3ca8911d119be375866e8237046c476454384fa150a391c8eb050a09d4163469f92e21c8a162c8eb058a2474163469d8d3e1a7410b42f99946) (ReplayFast.packedGroup 6 0xf14346868b03e20f3457e866311be018c39c88b50e4224141e583c901a2102c108872913790b361ec82cb073609d41498760812730ec47583970d1a1a2c14c81f10d1e354c373820311ca282c479848f11de342c03188ed18f201b4348870901a223c467b8d29079a0f241e5847f08d6119443d89eb15fa06a43318b1f0e72237c54a8233045a172c4b88b9905b22c9c58b89ab13322b843e78513196e102c53f87570c4a134c1068211184630b46218b0f0d86346468d896d0bce218418c857f06e628cc10b869d06b2158412e809284232394116823308ca11ac475843702a2123c18882cd0422225c30b83df083e0a0214cc3970d1e354c34588f311ca2dbc4778d0b11d230941f8841b086a31dc65b8661079a0f141de8d2911e233dc45a8321173206a446f8a950b961404283850b12e227e430d8b1f0e2e32345938299059e2c5c5858a7f1332283c31f8699087630bc324808113e6144c6408c99192a1fd44188a130a1d19861cb868f0dce080c4728a0b0811143e50d89ff05de206442c896d0ccd10d61cb868f0dce080c50588f301b1106e47488f311de018c475843712e90c86346868b0dce2384315887d0bf2143c4d683210836168433043f1872e1a3c3738203141623cc06c88ec832f10dc0cb4369936e0da21d0c8f111c218ac43e85f9045e10d21cbc6e70406133a167c3cb136e2c8a165c95b11d50b0e4708b090cfa2532127c7430ef223aa108c8eb050e20041f882c307420b2c16782d1059a225c10080590422093a188c8eb050e0b341cb42c786220b1a50fc79913b5065e24981a1032d28760408c80908b2c9c2d9484390862114378431981fe0c62312cb6f0c4a239250cc75909e21182507ca95052e237c2e58a5d141b25c44d58a0903522c243ac89a288a326ac4cc8ae108a1282e0e484ce93db09744c9403b8ede1e0c01d465991c219644f64a0988c2268a503cb0f1319102e46889308077314401d430f916a150447285f90816071c1874a0189a626424f9cc2d0f7127c63ab846093cb141c215462588c22792245c4610f31106e470862509150426084841a84070864101461b88fa10aa24bc8f3092e186a39cc151086e1ce24f7c9a50bb527ae47085f908c500ee61c803a93d325644ce49d3891a0ef422f490f9096031a101c2030df6237a101c8f3065a231c47a88e5038e13140f382028f732624487475584ba1d52393c80513d11b0e4768c790e4d169608481070b49106e083841a84c31d745328c2511d220ac3dc838481df1bf436140ed81da03bc130474d923a2c744718a9511ba29fc2e587570e9907664728b6f0a5207624c8c20d13a626424f4ca01071527965bb89db8a52292a244cb59135d1206244848111fd275e3548c8d1929264e047899289bb237426e80e501c2012c0b549d5934a02d2039c1a500aa01ca4e5c1bb16b218024e4c32d099d26fe23f80d09317231c47a848d1479261661689848b4b1b9c2d2497d91ea2c0c06c483d907a23b24bdc8e70d1e0fa218cc31911b9253e617864887e723cc1f7897d07e521563ae87ad134a10fa3b8c47f129d1ad642a82568d63237c285897b0d8518ce31988e6884f1acc35a84270d611d362308b331662237c54a874d0ee1259e68c885f1a3515ce646850c80bb123402e41a38ae6068c47482d311d5176e4c585db12cd174e15d87c90fa506362b586e30ba50516475839b086e0c0c0c68144925f07b44978b0a92d319cc4a6c2e10f59247658e891c868b0d143d6490f841a26443e4ca7918851dde63b87c918f10cf6249833c869f2094657890f069d1dc623089cd0eb1156646e837d0ab11b1e3bb87710e6107b63638b1712d2253434441e983d207b406e47398e72238a4dbc1c50e0918264bc870911e20f3430448a788fe229c22d4565811e15924d8ca65016a1eb24d7c79914961e3c489c529135120f61be883c8ca7237c54a85cb0ead16ce58b84f1052d0f9e1f388dc878f1eb4278875c835f210412781af0ca506860d281a10b6509c61e38271139118ce37585228c2b123448944f791c618cc27b426184c21bac30a4321864223824d5c75b0d3526a65b687ac8e831d0444c49a391ca2dbc294899b96ee063a30dc61b11e5189e3138248852f0a5c58b8969129a0b8248ec971164e25a44978b0b05c1104e1ec88ec82db1d642308b0b0ce605b458443d98e4222d420983d8903b1e9448e430580161d6c3d381bb10390a76477838111da023c182829d0ea92666005875b0f4e1a6c40e47cb8f9623a2198c9710661264662f89e4931b317c50647d398be1f4a37acc5d141919de33b86f4931319dc624443b88761bd24c2c43b18911efe5c789b68f1f2e3c564430b86162d92179c2f316c91d6e1798b6680170bcc00543b387661d6a3aec3b30eb91d661d98b628d8f26143ac44f5930a1e3a14bc2970eb107ce36381f2802b005427a410f821e2372309c7bf11e915c62b888e687472a0c473435387460d4a2d1c5a311d913a627488f288bb117447a447988f223a2159c3bd0c25035606a82b29303231c47a497f918e239a292c52511bd03ae07780ea82c3058447241438e8a050a4bdc12f030925d64758287060524763d3891c903b2b8440e491d923a20722fdc88f0bf51a1e3a88686902f205c4714971852e1e3a343c5070d0d186e0a882da8377))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc479848d010e233c180408791ba238411088ef118e23d448588dd07020d9c14488e111e60fac09a808712050d664748c230cd610ec52b8513041a32643ee8359185a310c5878c811062325450d83b705de21646548ca1194625ac4068a3301ea33dc1de830086bb23c41de830086b32c2c0f688f502f6022423087190d120d3e4478b1e84c330e447582610cd61e2a1a1c5d716360cbe578872684bf30e447584d303b9027604e834704bd0b1e1cd843704ea0b1a157c0490846094c157432184ea10dc15e81e30cb50c7647983bd0c9d014e6178c4300a50c4663b820c85ef07843c542e9970a1b2c5c140218042007c2ed42d981ee03e40d1410181fe04040d14269802e00642ed4039807226020eec20d03c227ca0e8c8c711e9046651780b481c704a43d9404d8ae6216201dc8ed18f20d2449640398076013446e803903a2073c2a74039807600e447280e311ba238447286e501e624c413488ec81c7237447086e501e60d2c474403b809a071c01d88e50072013446f82d911c21b943158a25020623cc46388dd11de03cc134848d11da01b41be836b065e04642d080e308fe077419142d991ba23bc474838111c21b94079836705120a3458141198dca07242ba88d280770b64472803911c21b940798cb715022c2402685f910fa196458f862b144a040c46388df05d209a454a8c8d11da0d2427a81ed0eb606ec00587a711fa0e9c61c88eb0cd61f3c63c85130faa23cc4e18cf71426342c47286fb1aa634a43568b6d03922e6419c85750b5224e4556875902f6134c1068c99195a286c4ff8051103200ec2f78119185d0ba646e88ef11d20e041b38289051a2c0a16cc76511dd09a647988c70bf222d41c380c680a3354c47682e910b20ea402888f282331d7c5cc8a6480a3270c4a54039809a237447988ef007223ac3c3805103a20462028c04d007223ac46e826911da24c4028828084d3013401c88eb11ba09a4028828084d3018c02688ef00720bdc46e88eb05b2239446f87c7122a1544474887b118623144748721116a239403182f711e623ac21b81c9091a0b2c1cd814d04ea1de44ac8731008209a41a184270ffa1fb435743098b420f8a086c75b0c0e23f2083c10d020e1b7a17bc8eb11e61234165839b029a09d4452895885b323cc01c88eb086e23bc0318974859f230c4628268859b346468d81ff13b2217c2e6403991de00e447688f3091a231c14dc301107e0f244be4039809a23bc4d3829b11e6123446388e911ba018c0ee81cd03b60c0435e88cf10961dbc0218039048603741af864a8537237402688f3118e093a14cc8ef070207440e7892302de221c4814281829a153a127c8ef091a072c0e683010e0a2c8a0deca1b1aa62b0a08cc84b089e21a2026c04d11d223744798119037a23944bf823b91de0b3c3cf41bd918e237447086e511de03cc31585f910fa16641c081e901a106b6477838102de110208cc8dd009a23a447988ef00920e0408c879f01a2233c0f4419d803a0d320b7c8ef07920f2c1b4404d809a23ca0a0ca1916ed03ce342852a809b013447740e391da0df447088830bf215840478754812b218c44d404d809a0ef4463879e809b237404a88c710f61234127879f09fa116c45383cd119e2bf433180e3121a1b4c02685f3047623140a080f311bd0506460806311d625d43a387c70aba24fc44a810306ba0c22079c47d13c9038e46380d911d902562468095118e25e204ac8c7091a229c127887b09ea002c46e8d530f3e13f422a80d1079a0f2c4678d2915fa198c58f8b2701c61e7c1e680d1033a06b404a868510f61e7c1e6824f09fa2bf446e88cf01a212344538387009a04fc2f980f311be01240a0816f044a234a079c48d11be06f418b88bd11d6141c3b7877d04861f0c29c80f2837b21ec390848d11ba0844475876f04860efc1c6804b03d106b606c88ec833b2384026895681c723945b78a950b6626ac3ad87a701b223b402688e1161606a43448a09173218941d3867701c60e041b440e398ee144c68588ed0da61c843318b1f19ee093c646887b150223746118c2d13e6262464c87f5196e08440de88eb1a3200ec4fd8937190224ec1a7863f02510256140887b0f3e0f3412784fd15fa34a406884551aa612344538d0b079a0f2c46e88cf0da60e1c2f9819d1182093c24688dd06fa11ac2328317063a038c45e88eb0ede1df41d5836b11be0e541ce8a17034e22643e1824307d6050414d8095035a23fa0cecc77035213d43318b1f164e2c5c0268b0b0d12118411d887b0e4224143ad86ad19ee093c2468c8d0016237c50b85750b5e16a465b819d11ba233c1e5863912050676611821111d630e4335876f0efa223428087410e62155c30787c1033a27645cc82f6850303644764211920a1f1c45e855d138e1f2a0d6c1ad0501080e101856b11bd080e049820309b5024e049856b11bd024e47988e511de080c3738a0b072e1a2c346829903e2024c108854111860b341e683c5077a23c445a887b0c5e0e1c36988890ede223442188df059e150c42d83e6859b1a3c2044211872e1a3c3738203141623cc06c88ec81270a641cb868f0dce080c4728a0b11de23cc03188eb0126125c478840907920f2c166829911e623bc47286e70406282c1cb88eb012620542d2849711e227ac43d868f0812) (q (ReplayFast.packedGroup 6 0x231c47a80470926238404388df11de0e6c47984970e02053421b827502a222f436e83c903c601cc52983f312b2248446e805b0172034c19082c910820304064819f112e025c0df40d7991a085a04bc8ef06fe12841b7407387361e1c5294047810e231c47a88e511be0534477839b00e6231c47a88f3091a23bc04386dd073609d421b814d11be23940b888dd008e19ec1b68287119e093406b404791be2394463808711e6011c0b888dd11e222d447a88ef04ea12341cd8337029a23a443d8721012e231c48588f4812f0a044b98b05019601041be8709079a0842039c8ed02e223741be890b12e5011e46388f511e612340438275086e239446f86fb0d0a0ef418e82db05c6121c0a988ef073622f407a833713ba02a427d86c1047623840d283f9094a05c446e8097008e01cc06088ff043e0dd40c1824084771e7c02081710502237210bc831024632620f4cc8d0fba1f5464c834918ee27ca091c6f50f92263207ac8f5094211a44e940d780f610b2043c8c711ea242c463808703d2231c47a808701ae03d44798493024623c439a849a83d3232c476417d83fe259c480412391ea23a42fc88b5070e031a07ac8c711ea242c46380f511da232c04340f5918e23d448588c711ea23ac06b80f5040e048c47888b50dca23cc0f488df0d0e085c346817d13f1085e4e4830e82fb16842484123918e23d40438493038e25e207ac8dd118e23d404388f3038e08ea06bcb0b01ea29fc0f68123118e23d465b89a71216230c462830511c206a45cc8087040e237c54a8a5d02e2172c50682ef187229fc0f6862509a6279c4cc867716de172c3738d0b19ee23c447a849311d6354c6948c8d0a8205f4612866b102a085c15d812b059a035c617863f049e2c7a0becc3903da189426989e7133219dc68588f319ee23c46a98c8d185a310c2e988cb18ee27cc64c87dd14260cbc58784ef190220c468c8d1b12da05f2177c8cb11d906fe2b588f111d221ec3a186e7121622d440a8721113a22b40b4417d992a286c2088b1305dd03d646388f51216021c1888123118e021c47a890b11e6237c0b88b6f0406342c4778cb7134e230c462830519ee23c458589e700162e642498c3911d6354c6948c8d03ee23a4611866b0e8621ec40a87210de205f43ca8791037e1eac1b087cf152a0a5c4d58ae101ea063444f81c90ed61c6207ac49f0b5a259c22880f518ee02241ac837d08822c7c46784168623232c476424f911e071c38c41f791e623d448581c70475048e47988ef118e23840438343118e021c47a890b11ba237c58589e7150207b44778cb7134e0c1467b88f111c206a45cc849311d634a409188c7010e23cc46e88f5038e08ea091c8e9069e30e45cc8b0b13ce002c0f6875b0f4e308c1b088eb11d219ac3e78d0b11ea32dc4d3890b19ee23c42498d531a521ab454a812305c20dec58f89a50d72223c519824f0e31048e61c8b991616279c00581ed0eb61e9c611836111d623a433587cf196e33dc646846114ee2b8452b82bb0246284c3ee87d519320d241884123984630e45cc8b0b13ce07b43ad846114ee2b8452b88f511d6242c54a88e90cd6342c4798cb7134e33dc47884931aa634a464681f701121c644478947163e31dc34c820d1932048a0fbcc231872295c34286ad1732279c00581ed0eb61e9c1b088eb11d219ac3e787431a1623cc47a8cb7134e242c46188c50926354c6948c8d01ea30b468c8d1b12da310c430885f0822049c58789f5131a32644188a1b05de21642868ca9025232545328c8118ee154c58f888f0a6617ec35e8719106e28f40fb82af062e1b841ae434f96de26ac5708a9506be02241ac834f0e310d7e47588e90cd630e44f3800b03da1d6c3d38c2306c21f3c52b82bb1a1623cc6a98c8d01ea30b468c8d1b12da310c4308411161e049c4fa898d0faa3264509883114360bbc42c850d025218fc46d8b1e86870d0c476429991ea0a6411d435d893e24f21acc8e103522c2c1ac434391ba23d43ce883f038a212a091ccf7155a2aac4d2812306850cbe67b88f104d20b640ad832e86b318941708a94868f199c42c4305918e021c3b488f2855f285c469424f8112043407a417b85120aba043c8c711ea23cc2468305068e0c141a48c3917322db447286ad09ea002c3d5824f18460d8447588e90cd61f3c043862b0dca342c4798685118e354c47a8d29191a17e465b88df0a92234c0b884e5138615d446e8a81127233dc2d0888f152a2c7c59385b30eb606ec5708a5705761f545098ab318f2083464c8cad143601444ff8b0f1032310c68c8d1b0bde30b4207886102f60f5c4f8434791e2242c036430591e6231c47a830511e20ef4246890b06010c1604385f911da093c47488c711ea23cc45a8387091a242c180424f91e6093c47888c711ea0ef424685490601093e4728087118e07a60f4817111bd07a647a88f312161b9443e862b0bf223742cc868511de0e0429588f503d2093c06842fb9a32346c0ff896d14662764430885f136a0d1c28087e705f61cfa043c08711ca05c446f427391ea09cc58181fc810f231c47a890b11c223cc477848d0536231c47a890b11e612341ae8c7711da32dc4d388c711ea242c58589e703da1d6c0dd88e1035223cc2468d0b187223ac6a98d29191a2e641828ae106b2231c47a890b11ba) (ReplayFast.packedGroup 6 0x7c42d085f301e90466023804b11d2042c47781d1022200e40728931037e1e1c0b088690e4221ec4798437116a04640e088fb01e60f3431e84f9119a18a208cc039122903ce48289bc81cb074448580e5133a00e2072c8ef0072074448580e501960a02072c8ef008e012c46f810b007223cc07988e9051e2394390887b03820df41b18731037e0b3c47d88e50aa21bec34288e90e4221ec45a81d1090a1acc07281a1137a095c20e8837107227042ee86a3055d03ce01c88ef12862452072c3bd14ea0f4445c404b91de00e41438943133900e60e888ef01e62394479848f1286231c01c88cf060100e64778943134e231c079814b11d2239447588f303a2071c0dd80f311ca23cc46388ef0ed2011c0e881c702220884085814b11d21c8443d88eb11be208c3898151091e250c01c847d116a219c0d689050be61a94350842b142e0bb4267811903f2012c19685d10402079407241bb8d7a11020d6c8c110ce03d6390887b116a23cc55980f5067d052e0e888ef01e6239447988c71286071c0d640f3808e23ac46f88230aa21bec08587130d0a23bc4a18039134e11f445a814b008e23ac46f882311de250c0798039021611f4088838105d6285c13c86390e0a0d9a0a5c8e910f61d0c175821f024a1b6408b85f30296085a0c1c5130fad045641d8c808217042c41a83cd11da23cc0c188ef008e07444a1811511d6042c41c883711be285c10887c483071e74472410b822a042a0b0c8f30792113a08ac8ef03a223b41be8943122a032c140410b83a2242c47781d111da042c474811506fa23cc0b781d111da23cc24783f4822b042c47288c711d223bc47688eb01e624ac14688f3051225f2085c10b03a2231c479848f11da131a085c10b1616279c005819f11d618bc44782f50eb61e9c58f866b187232dc477804703a223b463c8d0b11e604440d48d2911ca06ec4638d53022a33dc46f8a950df60b842308183074e1f3c289816111d62394079829d03a1058661180c102c230b445586c31a32346c4b6848d10c20ec414d416181120362079c0f3008d045647688f3118e270a079c0cf01e61f143738038821723b447988c7128e042c47488c70dca23bc47688f311ca1a14295892b05120a344be410b918e23b447989470c5621f42fc86e511de011c476837d11ca1a14295873b075e05842758655022a042c10f416183b621f42fc88ef03a223b41be822f03b623bc476837d008e067c37288e50d0a14ac39d83af11d618ac3a1860b118a230c43e88b111be1bec2a884e50d7600e423b85cd02c108be4f68560843f237c2a8840c82c3114c2ff8161125215520edc8ed118e270c479419b918e24c447980cd119e113c309411191c2087c1e688ef128621f437285f90c5604440e888f3077a076c45a8387074223a40cd838111ca05ba0edc1d1043e23bc47988cf11c20f344a188ed12560df41de83c9118e18ac512822f03b61dc2117c8ed11c221f42fc89ed0ac1076e4be81db051a1594474421f91e6231c4778943018d085e4758823107217fc12b871f0e56214c11a821713721c7204ec8e9184602720a5c8df0a7e151c353814b0819085e47588230e4908461018038823323ac474874508a6111c08c41bf8ff614fc2d187c6822f045c49983be834317dc0b085b8833f1d94477419b81fe0b520cbc8f31096113c12341958a0217142e0418391ca2db4356899a82cf15bc14a416580b61ce208cc4df0b75011e463804681eb100442940c983fe259c17e82cc8183308c47488eb187219ac0b240b9868a299204ecc2d1155024e68c8d1b12da10441a6404791ea024c4798047078a12341804093808e23d425388ee810f237c4778383025d01fe38f85dc808f021c46388f5008e23bc1cd88f3023209d447281e312160a02023c07f008e021c46388f511ba23cc0a680c9086e09d424688e5092e1c0447883cd079217e443e88ef0736237c5298337038e1bf42b584ab00b60a4c05488c5118611cc04982bd096216d411787071042171c42b857e80ff021c46388f511e609d403f811911ca23bc1cd81e312160a0203fc8c711ea23cc246808704ea10dc0a688dd0192239424b870102a20f341e483f300fe011c478887d0bf2237446388f5091a021c13a89eb156623b446f809d0ad603d44fb884f0e3623bc1cd80b903c6248205cc493034209d40a882c7032e22140cd827d00c602a4196880280ff23a4477839b0dba22f41438761090602e404b842d00b6101403f81950592030444b4119808e1b9404388c711ea1a14477839b01e619ec474811911e217e446f88d30a9215d42bb836b0b422acc476411991ea23bc4798275091a0e6c19b8549050201044bc40c982e2237a039c67d0cfe0462023c087008e032446388f5092623844798701029a09d41e4807311dd032646388f5019223b40438183019223b41a48c8d18f223740238087118e23d447988df02e22a545858a7f03da172c52e8a0d1732279c4cc88e10352189433b85130faa2dbc13a843702a20fcc38083c9079a125c67b88f1029a342c249809d1aa634a407a887b146627dc427871502ce18d42b489f907d1060e474890b13c1059e54a82750692124c0d48c8d163e18fc61787b9193232b41cc88050716348468889ff143632d41cd8a5300b6059c0cb40f591ba15ac07e83188193))) (q (q (ReplayFast.packedGroup 6 0xece13e81010bbd0eb626088f4870b2d64415802104d2176c10a8384875708344c8802104d2085452540c594fe031446e437f94fe237446f8a9506fd0e164d28384875329fc32988dc872f23c44c388f508e2066c479438d86920d5c476435196b225ac1a8835713610dce15d85d305a627421abc2e9064e27d21a2c00311cd04c6223813084ef2a9c12b40038432000a0a1c4150df223a440a814308fa090c50887d1118623143018344800723ac1c6800306ae09da18ec0c1184630e452b8c8d11d623a4335809d185a09fc06b8c811a32346c4b68a1b192a24dc4fa831c84ef23a4471888f0c6a21ec13b88f30e1e23ba13bc941079a031c479408d8f5a27341b9400391c6237400188eb011a1782103c635111e050c49c408d843223941ab88f311ba23ac001808d11ea123c0e3838d0986238c31a888f11ea123c10388c911be142c37e8823146a162c25d87ef0fed07ae01081010ce9000e001835711e61c3c47741a392da3482062c8df152a172c34f400384320d5c47a838d11d6238c4478635196e34a40468c3916b229fc1988b6109ea0bcc30081f711ba081c45685fb184a1ef447980c7091a0ef467b88df152a172c37e8817146a054c00187bb1a16068c3e781eb11c6223c31a88df146a23d410386fd0f76068c40b8d0b115a17ec6128cb71a52323446586ab18ee0314289855713b206f45cc83d283d72db45bb869f0f7e295c15d81eb11d6237c471888f01e203141cb854b04ee15ec1e741eb93b209fc5cc878e80072c7453f8a9511ba237c2e5875706ae23d41de8cf7091a13d45ac82f3066218040fb8c250f7a32340468c3916c2238c4728b6f134614a40e388cb16ee1a7c1388a57114231dc48c8513185a097c0f48a1300062e640f540039902035c64a8a1b1a16299c1ae8295060a155c0018d20872f238c30880c5075e1afa1cacc3911d62b8452b81dd041a292c17484ac871b0d5c47a88f108e208640cd88f28717063c48987be870f32346408c95130606044b583510f6602d417b436d96b211241088ca1194625ac64a880d087e0db46404321864232021b6c1d900a50d5e46388e6867f0d5c19f4205883a081219fcb1d06da238a12cc8e90e42220c203408d91e60e1c47a88ed067e0e2c47388ef08ea31e453f84f516b20bcc198860103ee2c7446e838d06f2237c54a85cb0eae096404680b50752238c31a88eb111e23bc46f856b0dfa0e5451a8cb70f76068c5198d0b043223d46948c3911d62d844e188ad11fa33dc3178b99074e09c461289af072d0ea64a388e4872f144c13f439591d6237c40b88f511c617841fd88e5078212a4263438d91ea23ac471888f0c6a11d447486bd13150e2e47983870e1e23ba1c3c8c711cd0e0e2b586fd07050dce53f88dd06e61eb21c1c5470b8614ba1bfc5cb070907ae61c8c25185a310c472852916de23ac5ac805303d622440ec437591ca14a45b78b5914fe23740ec8a6506e725543ae885501fe177a1b6c2b50d0229921b1cb590bde27643d68357829e29921a1c34306ae287c4e6811886330c6447942f7987223ac17b838486bf238c475864511bd0d7668588108633342c18c435b8bbe1d721acc4bf11e50d5e4ed8342869f260c0c0896b15de1eca1a2c24509090d0e5b68b7711ca292c37489ae867f23b447388f108f6261c10c88f1033623ca198c4f5125d0cbe63b80c085ab134c16a432180a6027218eca67052b1f5c4c18a1319fa20446878d2305290a76694829c8633204415c431184d22bc40de430f84d210c2003c6f7000d0b1e16381ec860b13f409082fd9a5218da17ccd210c990bd6478883707590bbe3d689d5078d0b8e0ad82f913c50b7658f875685b733dc4b241db91d21d0c281412183b60af2058cb1b0242179a01bc8f302a2123c31e80b1006d09fe2698c2d03d2310c5098b0f100a035c13f42cf8dea0b3c09142d58576174c167c66b05b90a6e0f2898305350b361ab835b11fd0a6e10d829a858f13c448b429583ca0a5215ec1bf05050abe64a82d915cd012e14b84f1009506f63ea8449142606f214ec1e50537348414ac295050509fe0f28a1b04fe0a0a14ac637037d0a0618384c884ff249c0df42419022090425f8d08847733f411d4271987223ac3e781e10875093e654827e849b20b468f424193fe202a11dc9ff1a2508be64d8cae842f32643ee4211993232ba005c00b0f55080e3d287aa83ef002c3d341e59aa6206a0edcd530f1906fe6a98498837707044a1873a835b06fc47641a18d62238a0c8c5c70b9206442e285c310ae1ad204ac09511e1067e20588ee82cf1a340b3419b93a623d2077c0ef11bd06564c988ec831b1ce447140ed81da23720b8c74d11bd05be13888f282970634473411981ea0eca088c94312ed042e500825e81eb07b43ac40398072231c47a40eb8df615ac0ca4039807223bc4a188c711e223cc1de88f3018d012e1988b1680730744485803911d2012c46381f681cb05bc2648923088100e60258039008e0744477841301ca067c025804703a200e410180eb0216237c389861b0b4217cc0d6862e81cb066c475404b807223940b888de8073074448588c7008e074408588f3007210dc02588e901ca23bc08888df0e2603d43c3816110d2123c4bc81190222074447980e511de00e43c3816110d2233c1dd40f58e96) (ReplayFast.packedGroup 6 0xe446948cb7072e23a41df815f0c0607c432f86570cba2c74599827d19060a5463c8415020e0f8a0f8c8df11d221ec42482eb03f616140f887e50b550e4e38d873c8723289c38788ee83f721242c5858d0b0e07ea1b1c2e5063a239c513863511d2223c35e80c685cb23cc47180ad063a0b9447788e7039a25441ec884b13150b9646e80ad03920e5c473831d038e0b9214ac0fb1436342c412815504360d244e18cf705290b9646f856b11d221ec47288df05ca1bec2a888230296234c45d88b70c861bb42c384b70a390b96474874310f6239446f83e70df6154441188d302be12dc172431d91ce231c47a40ad815a23d446388e68627231c47a431191c217c423142b3918e23d20ffc8dd11be15ac1f3896703fe27640bc8619104220a43cb42ad946603dc1b1427f90b61aea019c8eb1a32056c1ef839b0065007658e88e3184623a461d827d105600744aa879a83d713d40f6875b01ea29dc57089f3041a07ac34c423196de29fc54a80f5046105e60bc88de821f23cc13a843707dd02b605688f311ce242c463879e815b02b41de88f2815b02b4473810f11d2242c47888ad11e217dc48588c7156a23b406c88f2821f23bc3b288e7021e09fc463890b1195078e1cd849304ea0f2c18981e312b20dba13fc10f11ce231c4858a6f11ba23a447680ad021e239c463890b11e222d420483cd04fe15ac46f410f91ce043c463890b11e60ef43cf410f91e602b447288e7134e242c08788c701b1043e47888dd0dce23a447684130a82205445a8721008e168c08788e3055a15c42b78a73106e081c3e58a7111d6203445e88f284ff23c446e86e711da150440a86d30dfe168c095849c81e7044c079423196ee08c2125c35919ed02b648580ac840b23a40b8c6c70c5d056650187a11409055641287ae81f70d2454240bf86921f5a056c39711d2237447388ef11e602b443d848f017e23b4390881501f623ac3a181550f261e443ca82b3119222b40b480df0a7a228c2ee870f1012237c57e856b0a8622343cb40fb91ba23a405f88ed102a0e5c3908c7711e602b4247887b11de29fc27a8b5907660bcc1258c2302e2237447480bf11da20541cb8721015a23cc0ac80fa82e30e6c13a82b3119222b445e86dd03c633dc48288df152a05c42e58a770f7a062c51984430cd230ec3e78513196e2e645708a2708121c3c4258d2907b2342c13f88e3163a0ea41a1418b952623b20acc3cd020e1ffc27c818a81f7237447388df0ad603ec37e84ff11d208143a580bf11da23cc056848f072e231c22e88150e4221ec4648311120a1b4c54b8257083a100c26b85dd02b2164426740fb817e237446f88e311da02b447488f302a210dc473856b091e0e5c463845d102a1c8443d88c906222414369831d01f61b5c30c431d90c6178a102c8e7017e23744798397118e0f4a05fc8f311ce231c06c40ad91d20e5c43d88f311de239c61184f516b20ecc17988dd11ca2db41f888ed18ee205405f88dd11d20fc44768815072e1c8443d88f311de239c46388df0ad602b41f888dd072e239c47988c7040902b624681fd073622b413a80d100ba22f419b847f08da1b4c48280ad11f621d437882350a86095c2c889c4817f23ac61c866b0e8609643678b0b10ba07b43de8b610f9e2ddc289818f11d602fc47488ed102a1d0c43d86cf18ee2e6452588c70e1e07f46948cf71a1632dc18e40bf91da23a443d87210e6e1d0c40a841508fa09242ff82e508420c443db89be815b0a3c1b7803f017e02ac1c883930159081647688e5082a041c46f85510df615ac47488150e4221ec36280d107a611fc3a4874b03e20c44369890d120a055c07d841d040a095c25785dd09ae1f8c2c185b687a723a4476872110f61b14068847f120a0f4c36943f191e6239c46380d8862323b43fd83f485cf308c6168c4311d22d6453f82e711b909fe13f82d918ee23b4646827f13e60c421e9c8e911da2054390887b11f61cc420e823513fa1772083c8e9102a20dc41c824903e2138a07dc0fb020e162a0b8c8dd11be172c54a8a7f16c2012c0b843a5961603d45ac83430971092e48588dd0496033c1cb88e911c20e9447684cb09790e9647983f108ea0342125c8f307e223841cb88dd11ce1bac12580d911d9092e46e88e911c213b444183d3102a166c1d288dd11d2205439088e1110613b42cd88130a6e17c412543f9869206f215ac9df05690fd629e85dc8537286c3eb83b7100a0a6a1f8c8c711cd007e00b801e86b72d645848b6d0eba2394470896314d1007e472801f1142251427342ef8ad6234a002ca6505de00141ad43eb94fe2a541d483c682eb23742b586eb02e90bbe5ac88e516de14a4177435b961229fc46e82c306b50bbe1778a6487cf15ac1f341798b8a05e21f3c6fb0f7509ae27a8b5905e62c240f6860116c223841e0818f00e6269408c4019802e006413543d991d610dc02d829306050f5e5ac8b0903da2d84470811906f6292c4ef8b59135e292c15ac14f00e509f654a8c3b11d60ad413e43d391d21d2423c40d598761e3c4b780d4879f32541348ae687832d643cc838a872f0e5c4a188ee87670bcc0fb42e794fa2c3c17383b314d10b9e6118c2d18860b9a1dfc1c9038e14c21ddc0d1154a0f52173c767161e27bc152427d96b229fc46e882b070a040413e832705cd)) (q (ReplayFast.packedGroup 6 0x7200dc04d003629fc27a8a9511ba237c2e5804b0eb62c7c3ab816d14ee02fc47e8106817f07a40ab847511be01342a888eb10460e5c5ac8cb714fe13d454a88dd0b96012c3ad8b1f0eae05b453b88e31a5230e468588f3000602fc48581e8817f03640e481c711fa239c5cc8b6d09a603ac2b583e70df6231417783eb13b2207c37586ed11c22c2c0d482b100a60b3c05f81bd16b230e447582f705d20c9c5028385111206420decc8301f6286c1db880500463484533819b19ed06462bc8c2480372d6453f84f5152a237446f85cb00961d6c58f875702da29dc47188eb03ee01440908b9b01d60f9c00d415791ba07a446f88eb009a23b41cb847d1216154441188f311ce03ac2b586fb0f8a10544628753103e141c2d082490b8e28442ff88c305de0ec420e84b709aa1c7c2b3848d018e17743f683bd115e232425786d50322055c3854121874e09c2028cae1103a09c200dc3c1003606a456f826a809b07a4479848d04c60c041de8cf7191a0e5c5ac8cb714fe13d454a88dd11be172c025875b163e1d5c0b68a7711c634a461c88eb1a16000c4738b99003a2b8440e84d30cee041c0de81c9038e0bbc5b686eb11c22c2c0d48a69185e014c06b82cf1436085c1db805d00a204840268c7703a20fe2090cc3914fe13d454a88dd11be172c025875b163e1d5c0b68a7717322b8400e84d311ce2d644718d0b0006238458581a914d230bc02980d70242286c02e41bd94fe13d454a88dd11be172c025875b163e1d5c0b68a7717322b845ac881d003a19dc0838c3909a623ac47383e703d223cc246826306020ef467b8c8d072e32dc4718d291a16000c3d1845b11da31dc23f825f042e284c13288dd11be239c1f38cf71a52342c0fd887d02ea0bd44ec85f50aae06f2132c8e1161606a45348c2f00a6035c6408a1b192a01745338983102225ac521830484c7242c0f4426181a21dc423783a084a7261c063422991e6099c391420584ee23b20ffc48d0e1e18220fdc6eb0ad61a1c50888d2827b0ef4284830104a614b41f2813c83e3237447685410ac603b451841e991ea231c473400594fe2c243448b6f16b200120e8cd191a3617bc4b68861081e17b41304197821627cc61d85fb184904c63a1813082fb346468d896d10c21d8a00ecb5911c629fc27a8b1f058e2d8454a83a90039059623e860481ab238437780d482bf09d41cd877507c1012e0258330824709d41cd8760824332346408387192a0d5c4c1410791d630e416a40d58c5a26b2057c285059102b64b589828157237c38185450f761334251409d91c623cc0b2819680072374001809d015a237c0db81c711c902760e888e6811b32341a4844880bb086c408815f0045000e00188f2807729fc46e88df152a172c3ae40238c6e0864090401d891206a41eb40038076007400188eb04ea23bc1cd88e7015a072446e88df0ad6023447a8951038e072c0e6848d00ba23944ac88bd066e234c05586eb015e0994485898b0336263c1b783c90c420c541318022811b231c473403b803a23b41a48c79000630ec0838d2914fe13d45ac83b318462e641b088e7196e323417980ad0392237446f8a950b9615ac01d88c711cd00ee47a81c711ca2db446986eb05fe2c2c044860111fa04643ae8c2d13e610ec52b80d50ba6085c2248a1b076e242c028400394fe13d45ac83b318462e641b082f311ba0e5c01d8259161607b43008ae10876239c083812311d2205468587430cd621ec6948cb7003a323405688df152a29742e583a5185a26242e981e9011a30e4001809d0352035c50d83b702fa231c473417d91ea071c4728b6d02961b3c0ff8b1f06fe2014114804d0436086415c415f9a42348c0a1c35905b502364748721102a21ec10283cd106a0864063403b803a23b41a48c8d11d20e5c47381070296050c63c8b9914fe13d45ac82f311c62c7c163860115c20304224866b0766308c1b08c390f9e144c3ea8cb714360edc6858d29015a072446e88df152a172c2b5808d11a61bac4708b0b097206a417382a5066604a410d803b04320c62046c0ad11ca02340e388f48297231c31a88f5043222b42fd4143803a09d44748743072e21ec47388ef015a072446e88df0ad6050c47380ad038e0aca0a1c8e50df6234c0a180a9110a123418941438a4a16342c386db0ee61db4259410791de1c3c46388e6811b231c473403b991a00ea00ec8f3020e34a446e82e5011a23b4056831d038e239c4728397028623ac46288c303921be451386350d5231dc477890b16da073453f84f516b20ecc6118b9906c232dc17988df152a172c2b585510cca052c17f8633103e342c5b0860111fa2384585808902fa2ddc21d89f30eba144c06a8c81018e2a14425829b07b20074412412391d2237447083110879007619f801c820f289c38788ee811b0c7448588f306c623ac46e88e705ca18d405681c9063a071c47286f9144e23bc4a881cb039a25641dd86e30e5e2314461839711d2237c2a8881f011a22dc45c89011096222c1ec839b131e1f7c3f887f312c2009c26c88f70afe06444e78392811b0d8c4758a7f09ea2d641d98c2317320d8417988dd11ce0b9431a80ad03920c740e388e50df2289c4a883bb0dd62c2c0f6860111fa10ec0448c2d13120dcc5b68b6116ee29744708a95011a035409188df0e5e) (ReplayFast.packedGroup 6 0x8c43e88ef050e0e6c063898f115a0dbc1de83cb0792156c0e082470afa239c319825b02ea05e40e48a11118211cc38b81c3046e148201fc5eb015d00ae00180cf11de0a1c4c7402391de237c46e81b703d201ec4568045163a000c470822311e6031c5ac848d003609d41cd833701521b7445e828714fe13d446e88df0b962a54025875b161603d41bd8c8d00da31dc47682d31a16239c5cc863515c2008c40e8677032e07fc015863511be1c0c25d850b111e02ac292876d10521dd4410877b11aa0614439871f100e1cf442d86d4805730ec65b898f06de00fc310884b0866009c01580b7092a0a8c05a811f0249011603d88f3018e07a400d806d000605fc03688f303d223844738635003610dc03d80c70792123413a839b066e02a4001828711ba12ec447803f0eea21cc490884b0852016c022817300d60b220bfc43707360a1c13a817f059618841628187054608aa036c06d072d05ee52b820d08920e6440281e5050606fc13b8a67196e286a092ca69015d01b647388ed11ba01b4470807b03d2237c0bd88ef115a006c1cd8003050e154443e88e311e61bec2b589a7118a1bac0ba83bb06de049423f81c10596018c1c788490fb21f942c484d1152d05ee03688e1003623cc471843711ce05e6479801b04ea07a4246807b11be000c46e86fb0ad6269c37588ef099e0f54143839b018e1a5434b898f066e18842bd80a90c121e043c184b28287204414e40af84ce08342248a1b076e2bb45738c95130602ba036cb1f075229fc46e88df0b962a5402584f50eb6238c0d4817b03ee006c00188ed00da23bc14381e900f62e6457083a707360dbc0e084a311e609d42468cb70d52154421b8c7705a6342c06388e7115a0ef41e486fb082a269c46288c319ee207c0db801d0cee04941ec82cb053e0b145818063071e0a9c239884911aa1f643f285c5019214842c48a970e2e17fc42b824905ae050c43280810bca17d458541439876099c106818314262bb457381b9150a209450d880505c6299c0f282f90579049646f85510df6207c20a88ef08fa208c29281790f8a171c3bc89490efe1dcc0928afd0bfe1b544a9841d0e3e216c39e406d80da23ba057c21b102207940a1828280db23cc00d827503d21234471843700f6000c143839b00da0cdc1e4803f1096248402d891b015d075657380ac837b0dec08c838b0d02063a040c8e3163e02020a1c1bf04ee050c13e4081835229a2011cb5900460f5a03dc90b03d100ce0df82771a320f6c019406d91e610dc1cd8275091a193c03d8053886e0a1c45e86dd1125006e47788f303d2006c1e284a7018d006e46e88df036e23cc0f488dd0036237c38182b108ea0acc47381e911ba006c15888f3091a237c381856b00a6242c37588810a45014e1cb88dd11d6006c2f081e90562052c6128c3916b20d140d48a7f11be172c54a8b0b023213d4025875b0c020dec1c58a5703ee1ef410980030c6a23bc1bc8cb700a615ac47981350692123464687031a162e6401188c51216094c461894712de01b444080d910ee0f2417d8b6d037a33dc5548b030e0a24843d68a13008a0dbc40284cd03ca02a4141826d037e075413b8a650102299a159c8e10c46239c2b586eb07aa12d406840818102023450d42b191de2374479801b05662374475801b11be223c38188f311ce18d42b582b10dd612d41ea81070e9e07ea158cb0b11d6006c1cb814b184a23ac1cb801b196e23740298a7f09ea237c2e58a9500961d6c0fb8b590c020d140d4811906f60e2c0908c7711da17846468c3903d2342c4798b990046242c12989f312de0ef40ff8cf7142602b4573826905b2276457882b08567239c470862311d6237c44787030ad61bac25a83d5020e1d3c0fd42b1900a1124152c1e514360a0c5338277037d02b664a822f1436299c1ae81e5050606fc13b827d146602b44b2429b86a60a94617830c852b13d41638330850b24744b8884484fb348c17e42779a420bf2135ccff1a1d099e617898884cb34a437941e59a520792131cd290f11085e15d8216849f1f4c10b41ff8a26085a0e8c2bb0fa906f63e987d483470aec3eb41918fa61f5a07ac0f514ed05ee2308a76810302044c6416d8102320a0abcb0f1905041e0ff88f48047008c1a140eb91de0e041b440d7874a2382061c3eb018902fe1e3869e80bb030c001405387ce237a026c17b11d1005600880148047012c0b6400591ce006c47288f30ed233dc0028c8d14fe2a5446e88df0b96012c58f875702da006c27a875b14ee268c0fb812111ca14a45b78b7711c62d641f58919020e31dc12f821711da30e426981e9038e23cc0a8848f11420e5c69481a90ed2239c67b8023161601345cc81d8804723cc3b48cf7035214a453f8a9511ba237c2e5804b0eae05b45bb83eb123230e468580030c3e30bc02980d7073206a429488e700462e6417b4023991a31dc6408c9511da0ed43d9805d14ce093c4088ca11946008c4068a42800b23842948a7f152a237446f85cb00962c7c3ab816d16de2ddc4718b5907d6246427a875b14ee268c63b825f11da30e426981f70242041c1cb804d17320012026c8df02ea323410b8d291872342c0018c2f00a6035c6408399192a32dc50d805d14ce260c40885570346008a00dc8e7118e237446f81b711ba237c2e5801b1732)))) (q (q (ReplayFast.packedGroup 6 0x2d644888529031e0e9c1cb8d0b000623ac61d838905a60a1c5cc8a4b0216060c65b8a13018e051434f8a6515da2b9c5428a1b14ce20440f280330505006600d8b6f14fe237446f85cb152a012c48884f50eb61a6c0c781f7074e0e2461d8a4b0216060c509800311d60b4c68588f3089202bc50d8a6514ce031440880190539002646388e6800b0e5c471801d000a011c473400583d2242c02d88e303d223cc00d88e5091e05440bb801d0006001446388e6800b0014262846d11de23cc0a8848f050e22f4004839b04ea043c0698053080a236202dc1e91216006c47281e911e6123c0e384c3118e239a02cc15703c205b201bc8f311d60f640b0814d0245007600d88e503d2071c00e4023876e050a00ec8e711ba0074373801b11be15ac47188f311ca05440f4848f006e0cb4267868b0d1a0164411805b03d2242c011405b91da11f44fc82ed0a0e04140fc87e10fde1622011c8f3004607a400d88e5091e130a02cc1e91216006c4728a7f152a237446f85cb11c62dbc58f83a900d62e644ed84f500961d6c34d8ae11876134c00188eb05a600dc19689990cee008c473801d0dce15ac65b88ef1a1623cc02c800313c223aa02cc8ed18ee104c3548541041a060c612896f15ce2a1450d83b700aa20440f28283037e09dc68c8d1b12da006443081090b1501565338a6f19ed006600188eb050e056c1cd8018806f07a448588df03d2006c47188e514fe23742e58a95009613d45cc89990eb61a6c5708b6f163e0ea403580730352276c33b8023196e00dc585863f04ce015400d88e503d223cc011848f098501564768c7711ca23cc3b48cf700fd00de01b81e9003623cc4718341015223940a8848f0402008c00e88e711be01b446e403791e607a400d88e5091e238c0a88059040201cc4758437031a016c02a80370832212a039c02311ce237400e86e711be15ac0f488f311c203543158097065a133c25a868b0d1a27e42d080731046059447b88ed04c101ce46f88dd0ad6238431586e7096a17e443e801b11ca23ac03988ed116a29bc17a409791c2008c00e88e711e6006c47288e302a207a424788df11ba08041a080a9012e242c036409791c6006c472800311d623bc14388f3086e07a424787cc80e7237c46e856b11c218ac37388ef096a000c1cd880080db18ac0f380d908b223b41e6816703ae0592011c8c711cd00760f4890b11c6006c47288dd03d2237c65b85cb1732007453f8a95009613d44cc875b0d362b8433b8b6f163e2d64061852914ca099c03688ed18ee008c03988f30ed233dc03f8233065a06a4354848f02a205dc0e388e70ad6342c00180971046077429d88f703062764509880503ca0a0c0df827714ce286c54288ad114223245248ae7129e0a6c6128b0b12be04c203fc8f311c604d435488e5038e05442478d0b040201642af820f0bb61fac1068a330306284c40281e500fe238c47288f3150a2b9c30e8aed013a30e203fca1b14ce09dc0df890b050501ce46388e6804707a448580ab11ce01b447688df11c205d458486a918ee29fc27a88dd0b962a54025875b00361a6c5cc8ae1003a2dbc58f8b59018623942948a6504ce266433b88e303d223cc247815102ee071c2b58cb71a16000c1d68cf700fe0cb411980971046077447b818313b2284c40281e5050606fc13b8a6714362a1445080731492008a03fc01b11ca23cc05583ad19ee2c24470806d11da1aa463b8a7f09ea237446f85cb152a012c3ad869b17322b8400e8b6f163e2d64061852914ca099c4cc867703d2071c65b88e302a2123c685820100b2157c10785db0fd60834519807303060a6c03f409791de23ac21b828708ce0e6c13a809714c502ae46388e680db07a4485806c81230d240c8406d83d223cc00d88e711ca071c036407b866a169a036c8c701b10116408804480d7012c0a0404584d609f4131828304ca3474125824c805723ac2bd88eb111e237c28586310899006e4c3801a80470a6c573401b803623bc38788f2803701ec001801b13c20e5c03d80230056006a011c8dd11be01b4381802309fe01ac476801b11de01ec4798091015623740368023003601ec4778003050e07a402288f2815721f4476862311ce18cc37581c907761b1423f87f70ce2095c2fa82f50caa1384508409180060a1c2be839b016d01ae03d801b0056237446f81b714fe13d446e88df0b962a54025875b161603d40fb806d11c22d6400d807b0e06008c47688ef00060a1c27f806b01fe06f41d385e1071207a41bd8c3b0d5231dc47988e71732035c08581830156018c04840ab80da18d465b88dd11be1c0c01184ff0aa2207c2f08c3b0006006c47688ef050e1aa463b807b05a623cc18d85cf109226cc46a836f104e27640e080ab016a0f542c287d90acd0246143839b06060dbc24a82a1012103fe47680fd01fe0e6c10280b7860e0dba05ac8ed082a168436280d108fe2a5c2ff82490c761c5c3fc86d5120902ae46f81e91a1623cc00188dd04b615a409e8c2519ee25bc03fca1315ce201454282a480d7237447981e9003601ec0368023000623bc143804591da1ed44dd88df11de1544381848d07361f943f6836f09b2173c0e0850511ce100c50886030bfe234c298857f09aa232403f402391be01b438188ed00f6006c0f488f30006237424682750056) (q (ReplayFast.packedGroup 6 0xf3441a879e814f238c46f86fd06bd011e147859306cd00b663b8ae1074e09c42f5825f0892286c1db87ad14ca00b4013824b008d028e22288e880a7027407c80a6807f23845848968805b31dc570825f11da009c05680fd01ee155c016803f184900b663b88ed005a014c05180ac814f323463b88ed089208441e78af0814703f42ab409d98ee27cc4b78c7711da112410882af0aad025e170806880a7112450d8a671022079414181bf04ee09f42f7896513061eb4029403b92de065c224803a810f32341a48aca80ff2a144eb822e80e72a5458482e105862a5446f87ad033a02fa029ca6500a501ae63b806b11d90086010810100aa02e200dcc77004e325400d406d94962574034406b889208441a8856c80d3122c4ed89a90f1d016e46f856b0a29015601082690429008e50d821b0045006e63b801a80972dbc47285290015011e50d8c95076e260c402821b053900fe4758c39024219ac01f402d929e287200ec191147e093a00dc01d01fa006a015cacb004f30e4190400991e233e4004401d98ee23b44c18785003730e41a788ea8033212c3cf4009847609040f28283037e09dc13e84bf1a122592001c3ff00050016479842f05160f141dc82750736054c40b822880070014001863511cd000e25588ef001223740f4801b11ca001446f81c711e6007422a8019091e000c537879f01a223c41e5847f11ce0fa42b586e7004e006400488e7008e2c7446e800511be0fa4346868b196e006c53f85cb152a012c27a8b9913321d6c34d8ae1118a230c2b586fd03d223cc00e88e5038e1e7c1e58a6f19ee23c40688c8d091e2dbc68580030a16223c38c851f0af6057461284390c1210ec4708b0b0462261402a8c7706f200ac22581e311dd00ae01583af0b4e0dbc01680a318f20c5c19e402791d60a1c1cd88bd024627844c7836f04b6009c47681c113f212542a0812b0e2e0b441aa85dc80ab17ac0f58a130892286c533881103ca0a0c0df827704fa17bc4b2863f1306014e4a78a1d192900ee50d8a671022079414181bf04ee09f40ad830f12c9007600c88dd000a25ec46f401991ba07a400d88e5000a237c0e38009191a23cc2478a7f09ea172c54a804b0eb61a6c5b781f71a16000c5ac83970a5224440c783a700322a7c22e87a319ee23b463b801d0a16223c3cf88ad0e32309421d88e717321bf42b58a4b196e065c0ff8a1300760e5c00288dd03d2006c47288df038e006454f801d111e002447988ef11ce32dc247845d19ee1e8c63b8c8d14fe13d42e58a9500961d6c34d81f716de2d644888529031e0e9c38c8c25087622b45cc8a4b032e07fc509856b0dfa142c685800305a609d41cd815f066e041c0548b0b0a4a0dec2e18375129e075201dcc39068a25bc00f803301fa03dc2e1812f0aae14941d780a907ba029c68c826902f500ce08a80ac803b002447981e90036239424787a318ee23b422e8cf714fe13d446e88df0b962a54025875b0d3607dc5b78b59122214a40c783a7072e32340028d0b000623ac61d838905a62e64525810b03fe23bc01b88bd163a1a7c1d48a6506da2bb41cc8ae7196e02bc651880d0159006653f84f511ba237c2e58a9500961d6c00d869b03ee2dbc5ac891111ca14a40c783a7072e07a400281c700123234479848f1a16000c4708b0910fa19cc1bd803b123219dc4738b990a6a1bf42b5859f0dd60b040ec845d0f4623bc67b88ed18ee155c4568cb70bd6065c50980190a16223c38c8873184a0a3c4a78a1d010e02b2004c005001218d4473400983d2242c00d88e5003a23c4479800903d2071c24789788013237446f800512f6002200ec005003a18d4473401d803a00cc476847d001222d446e8541000a223c46f88230a16014c47383e90dfa15ac25d87130d1627e42bd88b314da1fa43ed873280a7237c46e8005003a142c41188f3003623bc004803300a612cc2a680a911ca23b423e854111ce0fa42b5868b13f215ec53687110fde159a029c6fd11cd00ce019801b03d223cc48588e5038e123c2614033918e239a00ec8ef0012001400d88e514fe13d446e88df0b962a54025875b0d3607dc685800311d630ec169801d006623b463b84130d5230943de87cf196e239c37e856b0c6a1b9c50584b509fe2e641f48ae114ae08340d1805300060b4c63b88dd0826309453f84f511be172c54a804b0eb6006c34d8b9915c2295c106856b0dfa23b445a85410d520a1c5428ae7073625bc1b7823103822c2c0f880ed0f6a0e8a029ca1b00a60edc40281e5050606fc02a827680a7000c475828711e6237468c8d1b12da056c430858b07360b4445f4033800623ac004800511ba237c47386fd0ad618d437384b513c1007646388e6801307a448588dd11be239c2b580050dfa13fc31a800914fe13d42e58a9500961d6c00d869b03ee2dbc5ac891111ca14a40c783a703d2071c1cb88f3091e342c1d68cf7098623b463b86a9003a142c411888f09760e0c077847d029205f4054854d196e01a4103820b184a176c21d8b99149627cc0c18a13100a079414181bf04ee299c50d8a8515ce1f843f7894f1192162453287f705da00ec5488b0b0bfa17a200ec1e9003623940e3800911e6123c47784c311da1aa463b83ad19ee237446f88e70ad6001437e84ff14fe13d42e58a9500961d6c34d81f716de) (ReplayFast.packedGroup 6 0x23cc06c8123039200941b888d311bd002647688ef00e20974001837d013a00d4470872d0222132404d88f302460a3400485811429002604e800311da1cb44988c391732238c01c8b1f006a2c244f38b59013e2db4477808d01be2b8447080a115021a240f6891100da134c63c825f00e20df4264809b025e0484475873b022209740478475064632dc03988f31a16036409181cb051a00bc01280c51846028c48f80dd0cd625bc0338227043a074c0488ae7170603ec532812902aa008c00480b101b600c204fc8ed013e239a050c8ed11ce239404fc11511e5027647388ef11da11d4479804b131500d6477872d11be02cc476810f11c600e4038825d08ea000c1be808f0646088435b80a1020a21ec01a8189013a04f442681c9039a2394469811b0006026c04f80f506560d9208dcb031242010c41f85170e1a165c2ca82a90b7900d6476807108ea088404788e706fa033c2b5883f006a24ac04d8b02821f1cb405988ed08ea043c47680030e5a239c05081050236033449580d51269046e05988ed08ea000c1be808f064601c43968b030136027c075832b06dd043e06888f2820b1cb447888ed021e23ca059c66f11cd0286059872d0141031639688e90006073447c40b583f2265c33640a1800a23a4476800302361adc48181cd013b23b423a8003018a041404e832b016a02841b240b591da0414001832b11de23441b5409d813a23ba046c8ed011e11d41be808c803720ac05a801a82b7071c43783d4824b000c0658424813b000c476837d011e027201ac035063d02e609280b881c7038c4764047808e000a05bc381016d055e0d68004829b27a4477414983f6239a058c0b10005025604a8004828b0bbc473414392be23c206ac8ad01a901c60388002828326dc001413d815e232a09dc3c3015e2142049c0930005012e46780028017002c025413182760fb2093c805024a09dc05cc1270171002650d86790046056c004412f963e238c01c81b482572c7c471803916b20c2a002c0050005049e05781be816702cc47a402d815e00b2061c0af018500ee057803a803302bc00c4023815e008a092c0af03c900260578008806702bc01940ad815e02b2091c0af12f9047e057819a823302bc0fe4115815e251a087c0af138504260578408820f02bc38740d1815e034206cc0af01b1041605787a2820302bc3cf40bb815e02ea07fc0af0e3103f6057876881f302bc23340c7815e031a07ac0af060103c646388f481df02bc26240ed815e0c02075c0af08bd035641a88f4818b115c057c8c711cd0236057832280fb260c354808c806b01f401a40bf91d223ac3358c391846323452b81d1042e0d2419740b3918e239a057c0b30329027647684750645018601c8b59152a0a1448880d50f1e06a403940558f1e292c069875c805b31dc5708c39005a01540574035864600d403089a0806f21fc478872103821cc411c88fb0aae30ec475823d06fa31dc0b58cb7097a2a0467b8c2312e22d6417981f7016e243436986410fca191c68582351666323428c8b09024e095c417837b01ea04640a7839f018a1ef43d8843b05be17ac0ad8a13100a079405c81bf04ee299c50d809d0412246458e80bf006e2db2072c3af0b4d011e447804710e5038e140812c81c3205407040518c02014201cc039000501de1be807711a21ea206fc2f30c0221741788916816f07041be80b711d9035e47682551079035654a88df16b201a4525875701a70ba415540878302021c15b40c596b2063c15a838a816f23c4474872101bd02d602c80868017002c0fb86ad16b20bca053c34b18450236646898303020d44071407191da0df40ca40398072239a01fcb1d007e238a029c8e3111e11f4293400591ce23a400288ef050e08644ce404d811a014a002c00511d223cc026807111de0a3405a88e711d200e447288df036e23ac471888f01e20e0439688c711ea029c02488a9121d029e47388c711ca238413980a6816b23c413988c711cd029e45a88e70df21a14419887d0bf20bd450b4071809a23cc47488ed11de0a3414488e70e5a231c4be404d91e6239c01c88e3000a239437c88e90c6a23bc1c0804d11d223bc1c088eb11ce00e4471888f0c6a001447286f90a66237c285872d09920dbc06783af09e621e4053404d91e202d4470804d0e5a231c26488f5019603340388018816b239c34286e50a5602da002c8e7000a231c47a400591e6239c01c800511d223bc1c080b5018a1cb446380d511c2034c264836f019a233c1d785b10c2601341cd88e311be1bf431a88eb111e142c05381a110ca21b40ef40d5891e239c01c88e30c6a035447386e511de0e0401c88e3122a237c467833b11ad0356475888f01aa00043a780eb039e182206ac8e70dca00e44718635111e237c37e8a0b07461d4430440c591e623a44778381019e031439680e481a7248c4db83cb0881031646388e68187060c5428a131436201453381e504ee030a002c0d3018a239c01c88e30c6a23cc47788e905160e0405a84a7078a123c1b784c90baa0ebc06688df0dfa2a7c419861310d621c44708001009a0d7c478800502de054c27b8a410855034e54f88f4818b23bc474828b0702033c39684c8818706fc05cc72d0505014e4b78c8d00a502de39684c8816b23b447488e711e61cb446382988157))) (q (q (ReplayFast.packedGroup 6 0x32dc00285ef055a00b2012c0c711e5007e007801d004a21f4473862b005200bc4a888eb11ce18ac14a8b1f111e23cc01a872d003e072c0e6870500060e043968366806b23a435e898a805f2c2c0f6402991d60a5458f872d003e23cc0558046804b2c2c14b8a94803f23cc048401d91e623c423888e7077a262a00cc5ad00e1005e408827d0171004600881c70e5a042200ac8e3163e06a404b401191d6003463b803116b230e4473800f196e00145cc8003079a23cc68580fd079623c467b8011028223a4611866b0c5e230444788e3163e04ac097815106c21f3c00a860115c2005c4708b0b0352071442580750052246c0cc81a5152a2c6c54e82e100d201c200bc00f001223ac47983cb0022050401880fd11e2096454083cd11ce1cb40ed8b9916b223a4317888f025600543008ae1187219ac611812f06c21f3c4718151118233dc247804b1a16071c0068c77196e000c0e2801901de03e4239807511be00a42368143032606642ab8233045a2a541bb81ab034e179c1a683d700e1005658f8294802323ac00883cd11e603f402581c70e5a003c47388f111d218bc44788e310f61d0c247800d00120d9c28881c1075e090c3b788c911be23c4474872102d204cc07185dd133e04dc05a401191e6000c3968b22801f041c479400d91e6003400783c90e5a048a007c8e711e611d44c5400d91e6019c00888e7002e000c007872d033e00c45ac8c3908ea23cc06881c906fa0334264802f004a00a439d89a700120034474872110f600545b688e504b61d0c3358c231a16023c0028b9911be2a5437d897100160bcc1b087cf00862a0441f80dd123e23845848225044e08740e980bd052e0f545c1860711fa24442ba8a4b14ae24e42d0896f1182223c503801d11c62c7c039801f0252016403f80350c4e17c428d865102a6064c0cc80db036206cc0d782cd09020294194403591ce32dc0028035073a02c40114043801201740a2401591e60454473400d80060054006800f00221cb448140158e5a23cc021812304a20052021c8f305120a343968122803f2a5446f8a6501a60d6a00bc10711e5001633788f3196e1cb402f88ef173223a46858c2300ae33dc47880051612279c470862b12d609ec00b80090006062425e81ed0eb607dc1b0808500ca23ac61c803103b617ec3358b5913b2238c3e7808b018e180400f804b15c2237c52b84e50086017c5cc80051612279c00488e100ae23c400188e90e5a06240f6875b010a01940188b590c022b8431588eb0bf6238c00f8c39184607dc1b0866b0f9e09ec0ed89d9091a32dc685872110fa33dc4b580170bfe17c451d856108e61ddc0464043808611f464680bf1426049c5338a1b089208345038c7712de211c06c404394221bec00288e100ae23c443e80090006285c12488d30a96089402184dc810b015c06a88f080cb017c477806f05260014470805711e2000c474872d031221f457e88c10026053404c812480bf1cb44778003018e0f2c02583c91206073404240578cde1cb447983bd018d001e1d3843b014e0482002c66f000a23c423888f31216047a002c66f0006001c4748049000a088447783810116015c477872d0135015e073806500ae017c09281390e0a1cb4264409b91e6012c0634091809602ea037c0030e5a267202fc1ef12a207d2003c8ef0cde23cc00383cd0e5a031a021c11d0a49001e43d80030e5a062457e88c1000e267414882930026053446881cd0109001e001872d0312269c479848d11be09ec00488eb0bf6238c0458221018e04d400f83bd00960f240378057023a001c09280871046026c4818043043e17fc02f85011211001e479872d0062031c1de8cf70792012c4d388eb0bf6238c00f81350006088404589df02562c7c5ac887b03122bf4444866b187232dc46188c51732123446f8d0b00121c844b5827b00ca015c08e859d152a07cc092808707be25c41428951038e043448180431a3201444ca8b6d184601dc02f813f00e223ec121823f18ee24243c98245093e15640b18797000d01be004872110f6000c0708091160207240738473070205a2009c8f300260f2c037409d80062674149839b11e6002418387c712e6032c025806f803201bc274409b8df6002423e8a170c850246004872110f6000c07084dd16020514073838100b90236423807080bf0c1c40a805e810f0494123401d940e007203bc8e300722d6458f8a95050a24440048003149601845c18b850d262a04368860d0de2044c0ac407192de2b9c08580c2803f23940e38493003d019e47888e700ce11c41de898a80cf19bc4734035991a23ac0948059192a021a00dcc3912de323400d88ea80631cb4475803111ce00e44718635111e001447986bd018d00c607888e68013002447888ed006211bc396800311de0df439a80eb011e04ec06b832311a20cac39d40318cde239a004c0090cde239a004c00911ca23b4396813c8013239c47788ed00060df4396803511c2002437c8067039200c429186cd08ea01c40e58323011a234403b809b01da0cac1b7408d8d9a23bc1be892b06e2026c0128b0280cf1cb447680d911e500c647388ef11da000c1be872d001200d447080cf12620444475888f064a20dc41c8a1711bd00260048035000623bc476807106fa028404e808f11c2239c39684c90136) (ReplayFast.packedGroup 6 0x239c47980c7077a0024246800100de0a4c1488b0308e61b4c4d3887b00062c1443988c104ea238c008814708220fba008c00f0006239c47488f30e5a031c000806f0526212c4d3887b160a035443980090e420e6c02581bb0e6208f45cc81c511ca2db446288c300ee238c47d8159001a2d6454a897105e621745708203000e0ef42468291160611cc4828557024631dc67b88c1001630ec13a8d0b184632dc00285db0d0601c436482be801b239c007803911c618d4000839b11d221ec47980030e5a01bc06a80c7160a0a4c439804b109623040dd81c511ca003c004800311d200043968b0511f624fc473806f05260a4401c88e30a661be431a88b511e6123413a872110f6004c0a688d1033e09bc006886700220ef40798157138e22f2008c00f001222d4479848d00020e6c13a810101d60fdc02083d1012a055c30a400d87c60c241e681030261002e00788e900121c8443d88e711e600040a588e3086e1cb406a809d02e10006473800f196e00245cc88eb187200c40068b5918ee00445b6801d003e24440008b0b13ce0bcc4e5805115c2002c646801511d2308c06080bf0cd6052c685801711ce23cc23883bd1315005e67b8a13003225bc0268ae714363254533872d024e005c056896d12ca03dc1a340198f1e03a200ac01519ee11c4479872d023d00560058c8d1732007c008803116b2000458589e705e6272c5708051003a23ac0068c771872239c0078cb7000a002400a825f03fe284c00c8d0b029630944b7804d1436299c09380171a32346c4b68b1b12ca24dc4fa830e8033239c0078cb7003e00c45ac8b9900022c2c4f382f300a2002c64688eb001a31dc00889cb15c2005412f81ff142600745b68c39000a002458f8d0b152a0b8400c8c250cd601ac50d8a67024e005c68c8d1b12da0ab44b2893713ea00aa00cc00116162c7c54a82e11a16239c0078cb7003e00c45ac8b9913ce0bcc028800b191a23ac0068c770022272c570801504be07fc509801d16da30e4002804d1436299c093801716360ab44b282690035005600088e11616007c0188b5917320054473800f196e007c0188b591732000458589e705e60144475800d18ee002c646801116da2444525838d0bd6284c00e8005029e28cc1938089139618d444788f31a1612340938a67143611241ca8c250e5a03fa00ac0151529002e46f800f11ce002c4748d0b11e623ac0068c77003e00c45ac8b9900022c2c4f382f300a20024354801113962b843358c2311ca1bec461872d118a238400e8c39196e2a5400c800111c223ac0078009003a004447288e700a606a454a800b11d2342c0068c77003e00c45ac8b991616279c17980510d52272c57080c1030621ec3a1866b1846154441186fb1186269c396847d118a2db44888c39196e000c2b585770aea285c54089390bfe0154447896f163e2b9c03f8a1b076e0084475888f163e2224474866b184600c45ac8c39001216a43b78aad048602044078129140a2494027821b0089008610f81170192114c01186b9029e0bdc4924019920e190c00a80c900e233dc1de80c6801723ac473872d001e002400e847d0006000447083810092002c067856b142e22a413c870506cd002e475801111ca239c37d800f134e1cb4004801d08fa000c02988f30f8a190c2838a110016163c19c400b800223840018381009222a401040018e5a237c007801d10fa239c315801111ca23ac004800300162a0446182590dd605242b588c502b600043a78717106e182c4798101091a04641e5804b08e6240c07289050b7e020c02d80a904fd002e0058d0b11be239c007862b003a23ac01680d51186231400c801d001e035443e88e70c5623ac04d804680332c7c00c80030702009400e800f01aa002c46f887d0022239447588e70b9605243a78afd152a223c16e4025805a002c3448b09009222a401088f2803323a4611866b0e8623cc30580c7077a33dc5cc801f002200c45ac84f505e6272c5708051003a2db4475800d18ee30e40078cb70012000c54a80610eae176404980188043000c06381350792240a005cd0b1732007c008803116b213d417989cb15c223ac0068c7716da2444472806d04be0144007801d11ce30e465b80050012002c6508ca30d5220346468a3306a207fc0138aed00fe325450d802300fa0edc0198cf70e6a0092005cb99003e00440188b5909ea0bcc4e58ae111d6003463b8b6d12222394036825f00a2237c473800f196e0024001818300163234461802f001e004447288e7003a00c45ac8b6d003e24445cc806d09ea0bcc0028021055a00a404888f280532e6400f801113962b840188b5900a2003c475800d18ee30e465b800311e6031c1de83cb079233dc0388029184500be013807f14360edc017801111ca15444758823001e239c46286fb003a003463b8cb7019e16dc06480c319ee11c408f88f2805f23cc06383bd07960f2467b8a67002e259449280290251002e475800d18ee007c0188b59173213d417980510022272c5708b6d12222394036825f0306003c65b844914360edc005812714ce33dc39a80c711e500b647588f311c6003c00e887d11ce18ac06380d50096011a014c02900f63232014c1251205002e475800d18ee007c0188b5917320bcc028801113962b8412f818316da002c00e88e7001e)) (q (ReplayFast.packedGroup 3 0x1cc4369890511ca2db446f8a950aae08f411a81590df625c412b820305e62174570800714ae004400980110006003c47388e911e61cb4063804b173200240008b05073606ec47d88c3118a01bc149884b038a23944d3887b01aa21cc3908731047a05645b6800d16b22a544b882f310ba2b841018007077a12341488b0308e62414369823504ae155c46f83cb12e602dc0918c7719ee002c61d8d0b184632dc3f28015015e00da00acc8d117a2c2c2f5818b052e284c540891100aa00ea009c12d00c6198c15f891d05be1a0c4888b1b07fa292c1d580c307e625bc50e807914ca07cc110803e8023003c39680d511d2) (ReplayFast.packedGroup 2 0x8e70cde23bc0008003050e01ba001c8f3000623c41de872d018d000e007800911d21c8443d88e71a1623cc6118001196e00145cc800304ea0e6c246800b187600345ac872d134e230c462806f01aa031c5828291052621cc1de83cb0096048c58180871096230467b81bb18ee11cc01e81c511f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084004000000000000000000000000000000008400000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084004000000000000000000000000000000008400000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084004000000000000000000000000000000008400000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 82, 87, 218, 230, 235, 251] 0x800084004000000000000000000000000000000008400000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
