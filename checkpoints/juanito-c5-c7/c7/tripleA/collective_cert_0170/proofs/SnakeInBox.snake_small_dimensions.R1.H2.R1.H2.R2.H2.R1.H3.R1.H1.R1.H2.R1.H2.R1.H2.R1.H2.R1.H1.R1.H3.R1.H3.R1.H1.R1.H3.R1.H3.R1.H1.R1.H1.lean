import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleACollective
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd9dac356)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f4588ad)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x105e04406)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15a24446885) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12b8a6)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xc257d23c)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1021f43c871) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xb7567236)) (leaf 0x3403005089e13826048020)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10e615428)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe21a418829)) (.fork (leaf 0x16a2744a885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12e82c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd0599244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x128649490)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 11 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 5 2 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 2 1 (by decide))⟩,(low h 80 [79, 78, 76, 72, 96, 16] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2023f4768dd)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xde5b524c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x10a60d264)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x15e23c1780f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xf4de2258)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc958b240)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x121e3c272)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x4e01c)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe8dca252)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xbc5712e0)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x114e2226a)) (leaf 0x1c23746c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf21d434865)) (.fork (leaf 0x1b22844c895) (leaf 0x158880))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xffdf825e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xd55a3246)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12d653278)) (leaf 0x1fa3d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 13 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 19 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 7 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1fa1f43685d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdc5b124a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023f4708dd)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1328b4)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x6a0940a805)) (.fork (leaf 0x1622844888f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf1ddc3b6)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc5d84306)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11e635270)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x12a23442883) (leaf 0x1458da))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe65c5250)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x11c808)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13583a)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e25c49817) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfc5f13e0)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xd2d9e33a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12a64d498)) (leaf 0x1e23b458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 2 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x142854))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb45612c0)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10c611420)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16e25c1b817)) (.fork (leaf 0x13a25449885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf75e73cc)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xccd92242)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x124e42482)) (leaf 0x1fa3c4768cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x73)) (.fork (leaf 0x19222442809) (leaf 0x148860))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xec5d1254)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xbf57723a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x11762726c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1722d44c895)) (.fork (leaf 0x13a26c4981b) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12fe584ae)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 1 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 8 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023f47d8f5)) (.fork (leaf 0xfa1d43683d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a2334648c5)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x106e0640a)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3205404805)) (.fork (leaf 0x15a2344280d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf0dda256)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc3d802fe)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1388c0)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x12621c42883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1288a0)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb8d6a2d2)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x110619268)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x820fc1e83b)) (.fork (leaf 0x1aa2d44a885) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfb5ef25c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd1d9c336)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12964b494)) (leaf 0x1fe3bc5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 2 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x133836)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x420740c815)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12d82a)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcb58f240)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13a844)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x43)) (.fork (leaf 0x3185309611021c41006) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x107147) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11d80a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x13683c)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13a25446885)) (.fork (leaf 0x1b226444819) (leaf 0x2b7))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1015fb260)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd65a5246)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13d84a)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 10 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0xfe1dc3785f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdd5b324a)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x119882)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x10960b264)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x11e22c0780b)) (.fork (leaf 0x1a625449883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf3de0258)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xc7d8830e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x11fe3846e)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x2023f4788c1)) (.fork (leaf 0x3105209411822042804) (leaf 0x14685c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe7dc8250)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbb56f2dc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11361f43c)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e25c43817) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xfddf425e)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xd45a1246)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12c651278)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 31 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 3 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 35 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1021fc3c871) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10613f) (leaf 0x12789e)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xb65652c8)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x10d613424)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x820f41081d)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf85e93d0)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xced96242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x126e46274)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15623c45883) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeddd4254)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xc157b2f4)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13783e)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec4e89b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x104e02262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd8daa352)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x130e5a4b2)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 1 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 11 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x110a1f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc5a8b3)) (leaf 0x10f19b)) (.fork (.fork (leaf 0x10915d) (leaf 0x106605408)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1201c02803)) (.fork (leaf 0x19a27446885) (leaf 0x14b866))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf05d9256)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xc357f2fc)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x11be3026e)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1021f438841) (leaf 0x144858))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xe45c124e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb8569236)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x10f617268)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13a25442815) (leaf 0x153876))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd159b244)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x10a175) (leaf 0x128e4a492)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xdedb636a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb2d5e2ba)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x10ae0e264)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3205c0a813)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf55e3258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xca58d240)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x122e3e272)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x5b036)) (.fork (leaf 0x18e23c43883) (leaf 0x1478de))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe9dcc252)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xbd5732e4)) (leaf 0x1171a5)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x11562326a)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1021fc3886f)) (.fork (leaf 0x1b22644a819) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x130830)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd5da4246)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278)) (leaf 0x1181f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 13 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xdcdb224a)) (leaf 0x1141b9))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2023fc7e8fb)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb21240c809)) (.fork (leaf 0x1a625c4a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12c8a8)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xc6d8630a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x11f637270)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x2023fc708c1)) (.fork (leaf 0x18a25442883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe75c7250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xbad6e238)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x112e1e26a)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16e27c4b817) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12f82e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x123896)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x13c8c8)) (leaf 0x2023c458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 6 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1021fc3e879) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xb55632c4)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10ce12422)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a25449885) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf7de83ce)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xcdd94242)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x125e44274)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7c078)) (.fork (leaf 0x13623c4688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xecdd23a2)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xc057923a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x10716d) (leaf 0x11862926c)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1822e450899)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xd85a9350)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1306594b0)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 1 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 8 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x2023f47d87d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c2374688cd)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x10760740c)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x11221404805)) (.fork (leaf 0x15a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf15db256)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xc4581300)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x11de34270)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x14624c42883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe5dc4250)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xb9d6c2d6)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1d21c434829) (leaf 0x11161b268)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xa213424845)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfbdf03de)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd259d338)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x129e4c496)) (leaf 0x1e23bc58871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 2 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb3d60234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10be10266)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x13225449885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf6de625a)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x121812)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x124641274)) (leaf 0x1fa3c4768e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x64048)) (.fork (leaf 0x19226444887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12a824)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbe57523a)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x11662526c)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1025fd260)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x124898)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12f65727a)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 29 2 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12681c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x109e0c264)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12223c0880f)) (.fork (leaf 0x1a626c4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf45e1258)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x120810)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x120e3a272)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x2023c4708c1)) (.fork (leaf 0x3105209411021441004) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x129822)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xbbd702de)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11462126a)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce38c33863)) (.fork (leaf 0x1422644b895) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xfedf625e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd4da2246)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x12ce52278)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1021fc38841) (leaf 0x1438d6))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11b806)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10de14426)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1c628c31823)) (.fork (leaf 0x1aa2644a885) (leaf 0x152874))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x122814)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13b8c6)) (leaf 0x1fa3b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1962ac4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xeedd63aa)) (leaf 0x1822f45c841))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11e88c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x119e2c26e)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x202384608a1)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x105603404)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd95ab354)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x13165b4b4)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 30 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 11 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1fa1f43d875) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b45e8ad)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0x10315d) (leaf 0x106605262)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15a27446885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xefdd8256)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc2d7e23c)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11b62f26e)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1021f43c841) (leaf 0x146685286))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xb7d68236)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x134838)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1021c420831)) (.fork (leaf 0x1aa2744a885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfa5ed25c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd0d9a244)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x108175) (leaf 0x128e4a276)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 21 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023f47687d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xdedb624c)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xda19431845) (leaf 0x10a60d418)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x19e23c2780f)) (.fork (leaf 0x1a626c49883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf4de23c2)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xc9d8c240)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12263d272)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x5a034)) (.fork (leaf 0x12e23c44887) (leaf 0x14785e))) (.fork (.fork (leaf 0xca13422805) (leaf 0xe95cb252)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xbcd722e2)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1021f43886d)) (.fork (leaf 0x1422644a819) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1005f925e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xd55a3344)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12d6534a4)) (leaf 0x3e83e07a8f21c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 19 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 3 5 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 35 6 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1fa1f43683d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdc5b1360)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023fc708df)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x108609264)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11e21c07807)) (.fork (leaf 0x340580a012223044010) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf25dd3b8)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xc6585308)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x11ee36270)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023fc788e1)) (.fork (leaf 0x14a25442883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xe6dc6250)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11c888)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1358ba)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe21b42884d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfcdf225c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x123816)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13c848)) (leaf 0x1e23a458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 12 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 6 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb4d622c2)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10ce12266)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x14226410819)) (.fork (leaf 0x16a2744a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf7de825a)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xcd593242)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x125643274)) (leaf 0x1fa3c4768ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xf3)) (.fork (leaf 0x19226448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xecdd2254)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xbfd7823a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x117e2826c)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x103e00260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13065927a)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 1 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xdb5af35c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2364688c9)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x107607262)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5209404805)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf0dda3b2)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xc458123c)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x11d633270)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x12622c42883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xe55c3250)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xb956b2d4)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x110e1a268)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x16e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd259d244)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x129e4c276)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 12 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 5 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 15 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 2 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 9 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 34 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11a884)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1338b6)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1322540c815)) (.fork (leaf 0x13a2644a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12d8aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcbd90240)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13a8c4)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc3)) (.fork (leaf 0x19222443885) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x11d88a)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1368bc)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15a29446885)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x2b9))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x101dfc260)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd65a5348)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13d8ca)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023f47a8ed)) (.fork (leaf 0xfe1dc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb0559232)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x10960b414)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xba1340e80d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf3de03be)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x139842)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x2023f4708c1)) (.fork (leaf 0x3105209411821441004) (leaf 0x1468dc))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xe7dc838e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbbd70238)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x113e2026a)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xfe5f525e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xd45a1340)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x10a177) (leaf 0x12c6514a0)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 0 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 10 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1021fc3c841) (leaf 0x143856))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0xe1dbc24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xb6d662ca)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10de14266)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1422741081d)) (.fork (leaf 0x16a2644a885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf8dea25a)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xcf597242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13b846)) (leaf 0x1fa3b46686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15626c4788b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xee5d5254)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x11e80c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1378be)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23745089d)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x105603262)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd95ab248)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13165b27a)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 14 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 1 7 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1141fb)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xdadae24a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3ec5e8bb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x106e06262)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10a20c02803)) (.fork (leaf 0x19a2b446885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf05d93b0)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc3d8023c)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x11c63126e)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1021e438841) (leaf 0x1448d8))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x128820)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xb85692d0)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x10fe18268)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xfadee3da)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12964b276)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 12 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 2 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xdf5b724c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea19431845) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1a624c29813)) (.fork (leaf 0x1a62cc49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf5de4258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xcad8e240)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12363f272)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x5d03a)) (.fork (leaf 0x14e25c47887) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0xea5cd252)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xbdd742e6)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x115623444)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231444885)) (.fork (leaf 0x1722844c819) (leaf 0x2b5))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1308b0)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xd5da4346)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12de544a6)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x1fa3ec7687d)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xdcdb2362)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x119802)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x108e0a412)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1322240c809)) (.fork (leaf 0x1a626c4a893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf35df258)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x11fe38270)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2023f4788e1)) (.fork (leaf 0x18a25446885) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xe75c738c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xbb56f238)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11361f26a)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12f8ae)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd3da0246)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x105177) (leaf 0x12be50278)) (leaf 0x1e234458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1021fc3e841) (leaf 0x14267d284))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x12781e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb5d642c6)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10d613266)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a2644a885) (leaf 0x151872))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf85e925a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xce595242)) (leaf 0x1131b1)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x126645274)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x7f07e)) (.fork (leaf 0x15623c4688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xed5d3254)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc0d7a2f2)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x118e2a26c)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c236450899)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1318b2)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x130e5a27a)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 1 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6e8db)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x10415f) (leaf 0x132834)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x9a11406805)) (.fork (leaf 0x12223c46889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf15db3b4)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc4d82302)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x11de34466)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x14621441803) (leaf 0x14585a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe5dc4386)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xba56d2d8)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x111e1c268)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19231c24847)) (.fork (leaf 0x16e27c4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfc5f125c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd2d9e244)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276)) (leaf 0x1e23b468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 15 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 9 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xb4561234)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10c611266)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x13225c0c817)) (.fork (leaf 0x16a2644a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf75e725a)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x121892)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x124e42274)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x6604c)) (.fork (leaf 0x19226444885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbed7623a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x116e2626c)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1422744c895)) (.fork (leaf 0x1762744d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x102dfe260)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd75a7248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12fe5827a)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023f47a87d)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x140850))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x12689c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x109e0c416)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf45e13c0)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x120890)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x12163b272)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x42004)) (.fork (leaf 0x3105208c11021441004) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1298a2)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xbc571238)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x114621440)) (leaf 0x1c23746c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d638c35863)) (.fork (leaf 0x1b22644b895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xff5f725e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd4da2342)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x12ce524a2)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 10 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043f871) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x11b886)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x10e615266)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x16e29c1b827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf95eb3d4)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x122894)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x128649276)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15a23445885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x12b826)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xc1d7c23c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x11a62d26e)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec568ab)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x105e04262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x13e84c)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [19, 27, 83, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 5 1 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33f44d24e3d9c7238f44ca4e399ca638e44c14e5392f625f4726ce4d091a2182726c0550912217a723ce4b1c8e29aa725ca5d1c2e297a723ce471c8a390452c8a471ca2392c4fd89e513ce274c4e380a71379392e7218e471c7238f467e8e411c6e29647288a5b1486393c5178a151c96260c4ca8e4d134a26d44e44e519492291c45989ec9c9f29245238a1d1176287a726ce391c7a33f471b8a49148e285450b8a03140a27dc4f18e4b130626544d289b5138a26f44df80e70a0e2182725ca0514062924523897b12fa03a428488609c8f390c7238a449c8728dc7078a389c8f391c7208e45146628d450e8a1f1c86271c4f38cfb142a392650188b7140933ee67d89fa9c87287c50e89bd115a26fa722ce411c8a2732720ce411c6e26da720ce4119fa269a720ce3d1c82265a723ce391c8d38f671c8e3d130938e671c8e0b12e138e671c8e3f1c6a256c4ae895112a6250c4978929111a24aa723ce471c7a39047228e3719fa286c67d89fb143228145018985132e269c4db89cd13ce271c4e489bd137e26d44d28995130625ec4be80eb0a16218267dce451c72382c71e8e4119fa38dc6bc8cfb1c76272c4ad89e512e227f44c289e1132e271c4d389b69c8b391471b89b89c8b391467e89a89c8b390472289989c8338f472089889c7b38f470589729c7b38e471e89609c7338fc71c89449c7f24f4704893e9c7738ec4f64e479c8e38dc67e8e451c82382c71e89ff140227b46bc89e519f6272c4dc89a9133226244b9895f1c77254444b895299f727b44de88ab137d35e64f689d3115e2752723ce471c82391471b8cfd1c1638e44f489eb13a627546bc8973131226644d489b9139627344de89b7134e265c4c2897119f625144ad80a912a133ee49e8cfb127d35e671e8e3912be25844a989451af224fa723ce471c6e33f47228e411c1638f471c8e35139e27444de89b9135226644c3898912f625cc4af896112a2251c00a8929125d39067058e4112e9382e4b48e0b12d5391e71b8e47137538de4d68e15135d391e67e8e47135533f64ce8e0d133d391e7228e47133539167228e41131626344bd897512d233f44b54e479c8e39144c74e479c8e38dc4bc4e479c8e38ec4b34e479c8e38fc4a74e479c8e390c49d4e4799e233bc4934e459c6e39044bb4e379c7638dc4b24e3b9c7e38ec4a64e3f9c8638fc49c4e4399de33b44924e419c6e38f44b14e379c7638dc4a54e3b9c7e38ec49b4e3f99da33ac4914e3d9c6e38e44a44e379c7638dc49a4e3b99d633a44904e399c6e38d44994e3799d2339c48f4e3599ce339448e4e319c6232ea719ccb91c6321c465b4e259c4a2e9a717ce25174938b67128ba29c5738945d04e299c4a2e7a713cb9d1c4b21a45cd4e238012237c0054e21801223740054e1f8012236c0054e1d800a23640034e1b800a235c0034e19800a23540034e17801222f40054e15800a229c0034e138002228c0014e11800222840014e0f8002227c0014e0d800222740014e0b800222640014e098002224c0014e0790e621ac4414e0590e221a44404e0390d621cc43f4e0190d221c443e4dff8f4e002a6fec7a5001537ee3d0800a9bf31e7c0054df78f2e002a6fac793001537ce3c8800a9be31e3c0054def8f1a002a6f6c78b001537ae3c4800a9bd31e1c0054de78f0a002a6f2c7810015378e005877d00113786005877b0011377e00587790011377600587770011376e00587750011376638e80069baf1c6c0034dd58e32001a6e9c717000d374638a80069b9f1c440034dcd8e1e001a6e5c701000d372637f80069b8f1bf40034dc58df6001a6e1c6f9000d370637b80069b7f1bd40034dbd8de6001a6ddc6ef000d36e637680069b6f1bac0034db5800e1b9c0024db3800e1b940024db1800e1b8c0024daf800e1b840024dad800e1b7c0024dab800e1b740024da98b4a000a6d3c5a3000536962d080029b47167c0014da18a9e002a6cfc54b001536762a4800a9b37151c0054d998a56000a6cbc4a7000d365625280069b27128c0034d918942001a6c7c49d000d363624d80069b1712640034d89892e001a6c3c495000d361624880029b07123c0014d8188fa000a6bfc47b000535f623b80029af711d40014d7988c6000a6bbc35f001135d61ae80089ae70d6c0044d7186b200226b7c357001135b61aa80089ad70d4c0044d6986a200226b3c3370011359619a80089ac70cc40044d61865e00226afc3290011357619380089ab70c940044d59864200226abc31d00113556004831b0015354e00483190015354600483170015353e00483150015353600483130015352e17380049a930b940024d4785be00126a2c2dd0009350e16380049a830b0c0024d3f8582001269ec2bf000934ee15e80049a730aec0024d37856e001269ac2b5000934ce15980049a630abc0024d2f855a0012696c0050552001a695c005054e001a694c0050546001a693c2970001349614980009a47063c0004d218316000268fc1890001347609b80089a3704d40044d198266002268bc1310011345609680089a2704540004d1182260002687c1090001343603480049a17019c0024d0980c60012683c00100b6000a682c00100b2000a681c04900013406023800099ff01140004cfd8086000267dc02b000133e6014800099ef009c0004cf5804a) (q (ReplayFast.packedGroup 6 0x25447218a55148e3a4405689d29c9f393c7208e4314aa39444f94e4f9c86295c74e8a551c9e28aa71dce3b1af23a444fa4e3b9c7638fc4ab8e0b1ca638e467e8e371cb235e44ec4e3f9c7e38d47408919122e3a0c49488871255390e7218e451d2628145018e95143a22dc50f500795ca065c5735005a00a219c5b4864716d540165b4820d16d5400e801886716f608845bc5003a00621dc5bd866d16f1400e5bd822b16f140066188e1918653ffe7ff886f0e62316a7ffcfff10c2316c17d8c589fff316c39f8c589ffb31f470f8c7e9ff7323c7e48c8c9ff332547118c969feb334c66a8ff51fef1ff44334ff599aa3e346694ff3997a21d477f8cbe9faf33146638fd71f133e2443b4fd79fae21d27f8c19b03893fbe78b8ec09fdb058c0ad88789fd72ea434a8baa9fd32eec5de86b50d5221ea7f3c03502e13f9604a809b10f13f8e01a8fae9fc33eb40b94fdf8c0621927c7c0351f0635047c74fdd9c3a380a7edc3e907963f0a7ecc5bf035a21927ebccc5079a331a7eac5f510c53f4e66e8cde9fa30f2c1f44fcf8406219a7e6c15502a221e27e5c15702ce38126b0c3a51ac20e827e4c34910e93f1e43786c712121b127e2c45910bd3f0e43b8f891f7d3f067058e529f7f211c43b4fbd97521a7c5d54fbb8d26217a7dcc4cb099a380a7dbc6c710dd3ed642188769f671b543b44fb1838e218a7d7cf8f013a03027d6c15f02a638127c7cf83017e22947c74fab90c6066c0e34fa9812201c40634ec7806a3b1c05f88631cae17ba7d3c7b310593e960718f0b1c013e8e3b68dbd0ed13e8625a85c30bdd3e7e42f846111ce116a7c4cf890fda21927cec86100a603f27cdc28910dd3e6629388609f2f0b4c7004f9590ea02740488e0107620b4c1f34f939e8621927c8c0711f1f020c7004f8d8fee0fec43b4f8b851621ba7c4c3d310e93e1e08288609f0b21947c085c5035a219a7c1c0c1111203127c0c1ed10c93dfe1f388e107c53df61f188749ef708044334f7990ee088c1e58ebc9eef1c1c3818e029eeb218429188e90a413dce07d88609ee301f40378e009edf378c6ed838b1edb3d7c43b4f6b90ca16e433586049ed3088c10d822510ee219c3fa88469ecf0b5416d886d0daa1ae27b2c26b10d93d8e3b4876b0e5e1d1c7014f618a723b327afc7c50f8e381a7aec4ed09e621ea7adc21f049d3d664308f131c0613bc2914f5783263d2a7aac48b1ea71ee42c94f518daa1b641d04f4f8a7209327a6c76912261dc27a5c34702e53d2642f84850d2611627a3c29b07413d16115821f1e2a3d0e2dc88669e833c5c1d44f3f827e052478b4f3d85b221b279dc1e910c93cbe7978c3e9e5b3cb46444f399e5e310279bcf2f18853cd67968c8a9e6721843928f3189ea1482797cc3b1c3630f2796cc851c42321a795c36906de38142ca8e211dd715e47754f2984462194111821f0456219c793c5b90c053c067808c529e4b3c0462a4f239e02315a790cca50716329a78fc1c110c53c764308f131c0613bc28f4f1b8a7214c40634f199c3e0cb278bc37f06ee381278ac62d10cd3c4e25984c71c053c4670c83b105713c3e2c9859d1bf23baa786c8630766070277cc87708563be41bf8e049e1713dc07288669e13218429887350a413c1e36887689e0b14047014d3990ee34e469d842e9e071c8c3968e029e03313c70e8c509dff0ef477ec7e110c53bee11182529df310ac6b8842e9def1cc477ac7b910593bce3a58e029de31ca439c8e029ddf04fc0a981789ddb211443b4eeb8ae6381a774c8630c7e3b9e2dc85f29dcb16e431d85f29dc705c40b98d151dc335947024edf890a1b0a76ec7bb06e221ba76dcd6f1aea0ea276cc7c10f8e0d1c76bc3a911a60e8a76acdc71da7361c7014ed19b8e380a767c7411c053b3612488c9048d3b2e3a087250edd3b262ac85511c0d3b1e01a8081017d3b1643387fb0a0218b2761c03d10d93b0621888769d7f07144314ebd885e21da75dc6d51cce0b244364eb98326093a75bcce319e5396e72d8c1c9d6b396c60d4eb39cb63062758ce5b182d33ee67d8ae29d5f33ec5704ead99f62b7a755ccfb15b93aa667d8ada9d4f33ec56c4e479c8e29f2725ce4b14d13a967258a669d47392c5324ea19c96298a74fce4b14c1390e7218a429d3b390c5204e9b9c8628fa74cce4314793a5e7218a3a9c8b39145184e959c8a28ba720ce4114253a4e7208a109c7b38f44ef4e919c7a277272cce5913853a3e72c89c09c6f38dc4d94e8d9c6e26c267eccfd13453a2e67e89a09c7338e44c94e539ca62602744ce5312fd382e705896e9d0f382c4b64e3f9c7e250a742ce3f128138d671a89309d0738d44974e8199ca246a73fc873100539f643586a09cf721c41ea4e7990e20f0273bc86904cd39d66db87211c0539ce3b4876b1b6e243c7014e7190be006c442801c9cdf008c42f4e6d87962192735c1ef10c939a643384f50ff618a2733c86d0da61b6c4378e6584ae09aa731c7350cb220b2730c6451cbf1fd44184e5d86fa0e147024e5b9826384c60a4cfb95aa384456b4e459c82285c7228cfa9cab027c05088651c02136c70c8e029c8338f47208e549c8b390472289e69c7b396471e89c49c8338f472089c89cb326f44df8e5780fe2184262808510bd39564f189f713f235e44ee4e3d9c7a38dc4da4e3d9c7a) (ReplayFast.packedGroup 6 0x3a4c74e4e419c8240d2753ce9320693f067e089f09c7338e44f84e8592523a12836c92b1d0940ce4949032a0b324ac8194ffd9ffa3282823d04720b141ae8238c6ea0b7411c6345001a002319a82cd00118d538e671c89d89c7b38e471e4fc19c723f027faccd11fe940e66678ff49c6332d47185061996638c2719ccb11c6540fe63b903ea08b30a48224e5b9822396a801cc0f1cb53ad66068eb4a0bf302c75a4eb398123aca825cc071d653ac66028eb0a093300c7585037a06e2f02745ce8b176140de7458bac9c4b2e647124e29972e3892717cb951c5d38b65c98e2c9c572e447154f2f9e5e38a2713cb8d1c513a2e7458e269e5f3a2c5c7504d96ce413279ccb652099413e5b1904e9e6f2d84827505196be4142802cb5d20a1418e5ad90629e033c04802505d96ae4012745ce8b20b93c067458b58a0a72d048294f25967e414a82acb3d20a93c8e59d9054a0af2ce482b4fff966e415a833cb3520cd41a65999066a087410c8345065965e41a2745ce8b20c9410e5988e8b9d162c4a820cb171d173a2c57c4f2d9d162bf267dcad319f53abe5688eae9e6b2b3c7574ead959a3ab2754cacb1d593aae5648eaa9ff73fec7545007958a3aa2745ce8b200d3fee5638e8b9d162ab281ecab11d173a2c54b4ff995363a2e7458a82a0772a1c745ce8b14e13a867458a749d4b294c7524ea394a23a8a7f9cff31d413a7e5268ea09d173a2c74f4ff39d16293a74eca2d1d3940d65158e9c9d3728a474d4e99944e3a6a7ebcfd71d313a5e5118e989d173a2c74b4fd7944a3a2e7458a069c773a2c5054e3d9c7a38ea748ce911c753a2e4f78e8b13ad3f0674589da9c7f38fc7e0506fa0de3f0275bcce11d6d3a1648b8e84a06724647424e319c6240ca719ce331fad38c671890349c6738cc7f9503fa07e40ea7fecffd1ff140fe81f903c9ffb3ff47fd503fa07e3cd27fecffd1e5940fe63d903e9ffb31e47fe5045a08a4102823d047208540068008ffea08b41147915047a08e3c92800d0011e0141168228c4ca08f411c6255001a0023122822d0451e6d411e8238f38a00340047975045985e4112823cc2d208d400661590009c4f2e2c713504da09a40da827d04f20914146828904aa0c7418c82f5005a00a400a82ed05d16aa4182832cb2d20c933ee67d90389d5f3abc82c4ead9d5a416a755ceab20d53aa6754906ca00f401c5618ea69d3f292c74f4e9794423a5a71cce391cb13a2e7458e8e9c7338e471b4e8b9d163a3271cce3919f93a2e74589911d1225547434e859d0a3a044964ff79f1a3fda869c70b10d94346169886520fa0b34700819f07be3e027b1c20d0c8e219a7edcfdb10e9405e80b88609e570d94795502b8aba40aa765cecb1ec540461039010a04b12e48124fa19f42218a772cee510c5399e36a8e669ca339444304f7f9efe21d2867ce2306c543361028866a19707ec43350c98c62219a708ce110b4d431e3158866a18b20fc43b50c38a462182860c01d10bd42fe2ff8864a17b18bc43350bb8bfa219285cc60710c942de3028864a16b180443250b38be6218a858c5f110c542be28f88609cf740b473d50ad9c3a1c7a855ce15095139560498e54a15338843cc50a7885a21da852c43310ed428e35e886ca143387c3c1509f8386218a84ece0d00c1426e1f48874a133148443050978a3a218284ac52510c1424e2f78862a12317b4431508f82022182846c10310c1386670c82b8a1170a3c43750898042217a843c01b10bd421635d886c9b3f1ae44364dfb9bf6367a841c1a10b9221926d4cda90f8621ea840c6c310dd41fe36a87d8a0fb024404e8e00a0f738643784e6590da0b5414d80371cc941e610d822310ce1fd443b50778436088c4338e6110ed3e2643a843b079640826cfcdf31b3d40b68168f88a0eb0d1c0b8507390ae398a838c5b91f0938fe71f8958a0df38fc4ab5007a00e2ba2836d00715d541ae8038aeca0d32d0c5a3506796862d22832cb43168940168028b6ea0c740145b85061a00a2db2801d00316fd417e8018b80a0bb400c5be5001a00230d27ffcfff18b93ff67fe8c809ff73fec6484ff99ff232627f9cff319813f5e7eb8cc8a0b7401c5775059a00e2bc282bcb43169541565a18b4ca0a72d0c5a75051a00a2dca827d00516e941368028b76a097400c5c15049a0062e12823d001186d41168008c38a0873ffc62f50419ffe318281fcffd190540f67fd8c92a0773fe464d5039a00e2bca81bd003170d3fd67fa8cd69c97392c53d50359fe6330a819cfd71995391e7238a92a06315f42ba8e06a05f04f40a28e049a87350c69d80c4a05b0f3443a502b8d321ebc3c15029807a00fc35b5027818e073c0bc50259cae130405f9023806a217a6dfc12b12161cd47bb900d909e40326dec8771b7a36fc422502187ce21d280fc079017d40761f08874a037088c43b5019810e380280bc76d202b14742908dd31e25404e0b881451dc5404610d824e9b3f367c703500f89ea3c52806c7410ed9402e3828f02a013363c6c88f149e1b3c3468b8ebe9d2b16e42fa4e4589de13d47014e83844a19bc4324e3590ea0d3c1f04d798e62213c4184e519a8a35240814e43824e14e44304e0b8ae6166a729c539048d393e0708e009c7738ec4f94e479c8e392e7258e4f1c7a396471b8cfd1c72394c7058e3f12ae))) (q (q (ReplayFast.packedGroup 6 0x466442f8035028641d28d6d19d0e8e21dc21d821f1d71464e4368447232546ae8b78874a34f359c81751a390c21964418882d22ba1fec3fc88770876091c127812b20ee08ac43291a310da46748d38863232a1f7c3ee85b910be3d6401a8dc71b8a46a685d911d1ead469e8ae887710c2196441887fb105a3bfc898913d1e3e1f7c2ee8f591b8e46966e28f28a27b44f443051a3a2ba21dc21d9192a2cb0d0c8b24dbfa2ea218443a819322e219643dc87b3088e1ef4095886f049e44ec1a3873510da0ea48ce8f510ed23e8c16d9197233240747be85911dfe106c419911710ee1fcc4328dbf233e46864318f130b7a424a8cfd13910bd46763b6890b0edd466e84b8d892131466643084831eea425c6e99122a32f425c84c8d891ba63dda8cac8610906130484b519390c2398c77f90fd85aa0d1480e4f47868a3d1a744cbcd17c22fdc82f9003184e3a2467e903f176631d4715905b20c63094834904b16322fcc57f8bdd1d562f1c5598bbd17761acc87e519198421b6460f4e6590da0d147324ffb9ff639728c7cbbd119e2eea8c6cba904ca2eaa8c5ce45215d4626111824ca30f086c126518595ea420c57b4f0ba1c6281450184f91e15460e50284f71405443e8318ab320d2443c58c51819f9240728bfcc6318ca45f618583091c0145ee4e9809f13a945e634890809e1727b47488f0b13a545de5f588d117d13956767876c9e1727b474890e313aa280c7858e54a2eb45cc43a4da19f3e36842ca5173824245c60c9916f888e091a8b6c86f090e34928b5cba90d362eaa8b4c79d0d32428272fc63f1cbd459e5f58be904f609cc43c5165867a38128a8c03d22a1458e4829092a2c345847da4e3b9c76219a8b0cdef1dd9457e6f78f6aa2bb190c72f515b97862f6272ac4d11ca94566819844f1d09455e6ba8e04a2ab3e1c44d908ea2a71344701515185aa02fa8a7c2ef05ea38028a6c7f90fe244528a5c21f10ed45265f5827917d1451e83e80c4a28b274c26889d4a28313e48a0513d828e050c42f8483227a3dd28a1c7f50c7e20ca692c86f0da23492885c193221545067d284f1227f386c701513d8c4e1652815ce1f205544ee1a58f46a273050c7f3507b8d2e41ea89bc29d0076427289ac6430fea20d2899d079043620d43218866a263218472b8081212e44be241885ea25b3b3c776512b9f4a3dea894c25111860932893c7ab0f6e381a741ce8310ed3f767ee8e00a23b15bc88e511fa1c63a647518a77223d44965f5827717d1448e25884c31c0544865408fcb14fd3a9e6e98ea6a23f2a2474f8a811d2e17e44ea906ea23b15a47034d258d264202681cf8b1f36340c6928878a23719143fa8832a23321847018e4509623e6288bd079043620cc3228866a22b21dc10f8866a227121484a511189f213c4701510f9d562bfa886cba904b22eaa885c43d049d44263a98eeca20f374c701510589722182881cecf1d1d44064308483096e425a87fcecf0edd43f65559031155143ee436829b1ec93f8644581491fc143e63698e72a1ef254401f8952a1df2bd47ec8af69c6f2a040b08a7e9d9f1d1c7674ffb9c2e3d7a879c59b1c1643ca796ca0501be280a747c76f121a1daa6cecd9d1b3642f2753cd8f1da13c0668d8ee09c77381c2e08573217938fe7508e3f1d323a8c53b8e3b1d3e2a747808eab1d4e3a9453c8a8d1546392c7238a91154a33ec55d8f351d1e3cb455b8ea916122c147fd8b21163a2c6479c905520ae419c7148f37200a418c71b8e2f1c5a38ac5db8bb517662f2c5e38bc317c22f745ec900317f22fd48774fed84c63c627e6cfcd1fda381287ac6b10d4e21ea879c5791c0d43c65f586bf17d133f65e68bc919fa2f845ee8bf717e643be82f904b184e3094744905b18ea40fa876cd191c0a0cec6b283a8a1d73eb40bb50e987a24082873c03d21cb0d2c0b84e39888a091a739c76b1b8a39ca835c2d710e93f5e7a88ff3854221b281dcbd717e140f65eb8beca0832ebc5df4e8b9d162f12713cbaf1789417682e8e26a0cf2c548335065962a4192803d00715f53fee7fd8b009ff33fe4557504395322aba780ca9915693cbe5398a849d3f29cc5454e979d2e3a7a81bd0371d173a2c7978f0120864104796cf2d1ff73fec81e8ff99ff23a86750903aa02f3e8c80b4ea19d4238ee71d8ff2a0571e748154e3b9c763f5a71fce3f20d541be8378e389d2341bc7484e3da0de38f2871d06f20d540de83790369d1741bc7454f2fa0de3cba780d06f1e01410e8379042a08341bc8204f2da0de3cb27fdd06f1ff540f6837903c9ff341bc7fc503ba0de40ea750d06f1d413fce8378ff29faf41bc7eb4fc1a0de3f0271dd06f1c7543863e586a2a1bf1f2c2c050dd8f9616da86dc8050a0943661888304a1af0e4413450d5872205aa740c39106e93a1e1ec83d69c830ff41814e3d9c7a3902835ce3d14193a46748906a9f833f045044e399c722822835ce39141d38ee71c8e3a9feb3fd466d5039a072336a718ccad1c6141866559060a07f40fc6515045a08a41aa744d04518d9396e5fe8e5aa0072ff48014cfd97f6400a746cbd117c938de5e78be4a09b2f445f34e259c4a2ee2714ce291771414e829904c9e73414c79c4f259e4a3ce2747cb0d164939665858b24a06b2c345934e9d96162c9a67dcabf19f5391e7238aa69d27) (ReplayFast.packedGroup 6 0x437689c885f0f7a1ecc1d490dd248f106c84d50dd8906219c3de87b30752240c43b87f52136184c7e186151ede1f2486e85b51e1d48e690e87b910de0a6c436923910c2491c92691752491493691c91ed10c1492674187b910de0a7c3b488150e5a1dac9148865243a0a6c0c989030f6e1eac431924924973c0c7678dc71b8a370c43b821f1e5238ec48290bb223a37b40b9803f1b3d49263dc886f053e1da440a8825120648ac1049172a48f1ef43d98193075248dc81692071d06106c9239109902a4422923d2370f7a1ecc0c983a9024245d43859215240e106c74188630f6e4904922c867248708248b8524190ee3bfc3fa91431f860ebc7fd52398f7a1ecc90e819307521ee4437829b10da0a7c48187350ed246747d1870b246e485477f923910ee106c8f6923fa33248f642f923b9e7e47da8f6c193240d48e63dc886f053621b414f87350ed21c1c7d1919d2452219490e81931206403476791a122ea48964318f130b7a424c2ad855723ee217a8d0d1972332164442f9139234148a690e87b30f7221bc14d886d053e064c3de890310ea111c1d4922910c21cd4912923910ee47b47acc769233a3e8c8068707246e46647bb885f23ee44e401a8fe110c605cc76d8d711eb23c4c0ec81d1219613c486151ed8f66064c3dc886f053e0a6c436921d10ea111c9148861244a48e443b87350f7a0ea448187b70f56390c7298f6110ce09243fa91ed24763f6c84d8f6f1ff6076471d8177028a218a91dc40f1dfe20ca91cc7350796088c91b87691c86092291bc70b1ef948963d9922910c21cd43de921d032621d422383a91206213c43b8223244a09244318e43232a406e42f8fe79e7e3f9a914c875088e064c914884f2036481a914c7bd0f6648740c98875088e0ea43dc886f053621b414f89030f6e1eac914880f104a3bfc8ba88632136485481683cb0e1621dc3b48e432466219c8f69235a4623efa919c209240948a643a92290326111c90452319ede38ea914d175032621d422389030f6e1eac9148209042e22e4419872d245a0922917d0bd0b0e42ca915c8672456218a916c86710c63a0c1118e3b10ee45868b08ecf2457170c8dc8f150b0e36248495229824245d4913c8630f7a1ecc90e819310ea111c1d487b910de0a6c436829f12061edc3d5920504a63bec74188771c763b646f38fdb1f7e3f0c6fa8f7d0e16367c851803f11ce41d442f8fe100a609946b98f8b0e6e10348e3522587520f2c81e8377213640bc1dc90eaa1df2bd457b90ef0b8a219a911caab155248862bd818710cd487e5248e43148d48761a38874a3bb064c22391dca4371b4467d52198446485e4278876a42b0d1c80e521398e63ff2908c7df1f71483e6578f2120c148365de86af1775482e43285b92171482683c92069b4f36946d3859aa40f093c45c8248a40b086c1294ec590ce16e47625203905e161c85e4ea5a3f20ecc4164cfb86da21ba88fd083213d33f6109820710c2476c43351d987460e841b58f169e173bc484c51e39a323b8288ccf3310c2448c88c872f23c543de87b8f0aa3af475c8ec8cfc9d1347648eb8e88a3ab475487b911e9c7f47548ec90f723ae38fa823d1d9208d40de8ea90f7206d3a868ea90f71d41391e7238cfaa0df43dc8374e91a1ee3a427e0d0f71f813a7e8ea8e9e9c7b38f475250e3a1ee438a745d1d521ee3a2a822d1d920893cbe8ea8f2ea07f475c81f4ffda3ae3ff282dd1d920b540068ec90009ff343dc8ea8ff8a403475453b51ffa3aa29e2725ce4b152147f60198878a3f711c483a4d2590de12146924f078e623c1a8fcc3bd10e947de01a9074a3eb074c06251f390ca0f3c6b28e6aa3e306642cd51ef8972183485851ed8cda09228f5c8611c8a430a8f4c6d10ee1439601c90e4a3cf15dc2b8887aa3cb014c17c8f729dc335d477051e390c2425447c9096a3c345b442f503d86fe0cec1d44eb1a0923ac48bb903ca3bf110c1b6819323bb0d1c1d05105842a085c8828862a3b71cac749c7fb10613926430873521863a9c3b75083834a420c4334e479c962a547234e3da1ee38f450f8a1d1c923a4a8bbcbff22ee30028eccc4523b221b48358c46a3b331143858c46a3af327c76e8c9c9c97392c8ead1d510be29bc0a58a6ca3ab29bc2af8a6c9d27438c749516b950215a453f510da21a45ac4364de79bd2379c7b451d385aa3df28e8c2d307763e228e7c0e109fa380470d8f029a07026c04a907d1a6a340a6cec58f1b3947367e1909aa3972ea412e8baaa393053478c51c7920620ca8e2c2d52039470e86d85029fdf3fbc43b51578fea219a6b0cd6122ae0e928e0d1af074146fe3868709203a0d1443651bd8f823efa8ddca0509fa280a8dcd0c71b2a42f28dbcd931b2e3c528dac41b1f8546ce8d48866a36321d46a182cd1ef946a677590bc9b1f447485b4f0f8f6e3c3c2a991269d0708ac7415175842645d28d6c1d702e546be7eb8768a2df05040ce909e9b7f064c6df51ab85aa38d28d1c4830aae164a6dfd17510c21cd48ba88610cb236fc43a882d10623bfc8d188672356218c3ef87dd22de04ac8ca885f006a46bc8ce91ad1ba23c4c70190c31b1e36544308347088e3ae484d9077229a088481691a910c946be436834f05aa464e223901ca35721d48ba8dbf2346219c4308659235604ac8c9919d235a)) (q (ReplayFast.packedGroup 6 0x3fac43752699fee20d2933c8610a62425a77ed1f91df94996437873122d9498e57a908315ed498605f8d3d018d42e616983bb1c313b4e6e58ed32171497e1e58ec0a4bb222c844504197a6463c820525b97ea3ad475991909ce3217c7389087218200cc67f8878a323483c8c88c25208949663dc92578e4e20c292ac0d51c9d494e77590c721921fe42e38e06a4a33ad48228c251d67412c759917717dd493e3938e929edb219c3fa90bc9dbf21bc3498ede9b3b485443a52499a1238028e9d1d310e943f687e8874a23f19548b88ef6a48f446c2ca4dcba16e372c85c4e338e6a20c28fdd01d1a76426a8b8ceff2135461639a876e9f4b281450191831f4a219a71fce0506720f1c84d52019ffa32a2751cea32401472619f83b923914436090812b2131472613191c8a2e70cfc1dc909aa3a70d148e9503f955615ec5545045984e411482d903ea407480c5de510190c214c4880523d9ba6380c6e28dc32151480e3598bbaa4531ecc3de92292487477443a52399d0609228c5c8612246462a914d229243f111c43a52298f561edc914886524262ca43d987b910de487c90e8c7105362f4c436829f18420a740c98c010f7a240c1d492391036213c4118821101621d443b92432406218491e8fc190c6155c26090dd120a4242901c86321de2c3c1bb887519b22e240c98a95231a481c741841b043e3d1484d886716a249342dc922f2406183484989ed1582143c0178a1f1f81490e43a9243042645ca8c6d18d221a217a921c7b303261ef490e83a90f7221bc91c884f10ee0ddc3db8903180248a443287ab242620844118cd9199a3adc7e99039241e0a6c43692431c7e106c8098f7d143a02f43d987b910de48e442788770f6e240c3de8c01243a48a44328b290f56484c410882319b2333475b8fd32072483c14d886d03260ea49218e3f043e219c8c28b5110ea106c7be909b06ee404c81e902f02ee33d45c4921f18e22f4c14f8c21053a2a544f680b7006a45c442f81bb221a2b045888fc09c7f064c43b8b89243e31c414d8bd3053e30849038eb90492390c71f8770a03701dc7005047a08a411c81fcc75207d38fe430820710ce460c5608b51143a064c43a903d07520ddc817817720262a5405b80b9203a00d40568f7d13da0ee40dd885f13a6106478b90ed162244348cc8c631a3a2aa46e18e85177a38fa921c37710ea064c38587030eca48dc90a841b249a00d49038eb910be21848ca848310c6446481ac20710cd48e643a87bd0f6648740c983a90f7221bc14d886d2472390c81a8759246e40b49218e8308363bb443b87f510ce23248b85243a472390c922c193049140d691c8e43032640d41244f61a05a3f7a81ac7b30f7221bc91c8e430f7a48740c983a90f561edc914886524262ca490f8c7105362f4c436829f18420a7460089031d0640d44318b0f21de3d844308a1f248a3bfc921886716a22e248b882171582336480d860d13da47ec43b87f5228648ac3968e32a3f7064c54a8377249a00d442f910d005e3f02926d0751abe3b8a909ca81223a29fa719c86710ee3fd43fa87e91c753f0671e91ff1c962a947238e591e4a38a45468aa1157a3cd45838b211e463cdc7178bb71d1a333475b841b1efa02c44e98e911d323a8c9008a89153a2ae47e08ea9176a2c0c7168b1d1ffe40127fac8770fea44b27e0cd23084e08a42118fd322ce318c81c8e89241d406e4328863236b3ba488dc55b0aae408c0b85243a06a3d8443092391c86490a80fc035203d491681a8f6110c248e4721921d248a218c74187bd0f66064c1d487b910de240c3db87ab2236473684d902d083621dc3fa8fc31dda3dbc3aa8e3b043e08240fc887722860be420a511b90c63a0c72187bd0f66064c1d489030f6e1eac407909b08363f0c7b792431c753d864318e8324721ef43d9921d03260ea4914886512061edc3d587351ca63d8443385b9223647344078e3b21363dbc8da51cd90c616e486e885f006a41d479f8149027e21dc72e87f52399446e77f840f223621dc80d90dd90c6155c2609092a06b1ef43d9921d03260ea46918e830f7221bc91c8eb7152a487c71e91ff1c962a949148b2910ca31c414d8bd310da0a7c610829d180232bc3db87ab22ea218450e87351ca614c47b08773042a27b487b886716a22e2466c8ac122723a648c191851c8e217c751910d24022a3c5508abd1e6a2c1c81a8f251c52437477f83b9037606cc88d8b1102e205dc43b8fd3164200bc88e8f2106ee08a42118f171e46459c54090ed18c6347479b8a8915523a147178a9d156e2acc7e08bb71d523aac74b8e8d16062bfc7978b1d1632410c7ff9069200e401483190651c5a38ac82e8bb517662f347448bc91c4e2f848308bdd17b22fdc7fa8bf317de417c719904b2092309c6548c251846416c8008c752425437643085312272219c29987350f7a1ecc1d489030f6e1eac86e924d23f6446c9238876a3f71ef43d983a9101e47ec0a2813d1e2e39748e651fb901e218442f848310ce1ef43d983a910ca240c3db87ab02ee47ec88e911f0a0e492434b909b1f8a106c7e18d9d1ed9447e8578f151cae447a924cea71c8a371485f524d90c2217c2418865036a16e42ab84c102ee47ec7e290af0bee44746dc8ea72415437643387350f7a1ecc1d490dd0bba450c84d841b10ed) (ReplayFast.packedGroup 6 0x12fc25788670f7212ec42f88f109c6493c70187050e62397c43b88311fee4b54747886d1de63954853837706fe064c7444e5991e2195490f87311cb2137490488770f7220b42e983470e6220b482092951ec2447a904ce59025612bc25f88f10caa487c39887b9106220b42e981932412092c741910e9cb3195490f873125aa21b43dc882d1dfa43f2744d2f521c941061e59170a21f21943f9910ea5b31fec393882ea40321947dc87ef1fbd46f643b91b30fce46f2790ce2717be3fac5f98eb317de4bec824905b260e31d48008c731ffb3ff47909200a5db4bb410b86d325da3d8c47884bf095e1ec442b873125b24bbc416883110ee17942e992f110ea082445c84e10876219c3b9924f1de639547bc90410c3a47c4124510f9c063ee488752ed90ae4bb2883cea30ee243e611188651ba643e2751ce031caa1c143b84e55844621947018fb923494bb697688f1097e12bc72a8e831d46087c111910710ce219409585b923fe4102751c6d3097e12bc43b873125dd43e66e88f44a20f087c433822310ca16e411586d311e212fc25791071cea1c1426690f8a20f088c43292f10eda3e8c8838f44a083219436987b10e62493c7018fb90e0a3f7c6e287729cab1b4c97688f1097e12bc2e7863b10ce3a0c10d821f10ca21dc9778e551cea1374887c7eb1fbd43e687c8fdea1df43bc8874feb9fd641028e5d1cb1d454b3e87792cf1d1147568e591d4a06f43bc8e58feb206d3a868e58ea09d2f472c74b4e259fd63892745d0ef23963a2a713cfeb1c4d3fe68e58ff89c533fac7145007a1de401a723ce4721de396274ed0ef1c8e3a72985d0ef15fd4c267f58bb2a60f4b3c6114e4b9c962aea71ece3d151d4c167258abca60743bc5815301a1de2c1a97fcfeb17694bf67f58bb6a5f74b3c61252f9a59e309a97bce3d15194bd609f81491c094bce16792f2a5b31cc496c515ba41a456a96ccff70f6220c42f088369e5b281479692d8a5e7096c7884e558da6395473a870522054bc63b68fa31ba2380a976d2ed0e621b4c25f84af10ae4bbc43b843b10e94bbe7678e5509c21dca976c12104994bae77990a69cab214c72a52c785f23e7296ec85f1d9e440c3b5886f1cce3aec12b82cf25b940660399018a3af15742a98e06a08b4b3c5e68bc917c62fdc82f8e5b208a475c612929f258d4ba61a38193088e0ea2973c4471d714b961e58e6aa5c7345470252e193a622c44ea4fbd97862f649284eb188724a9a928d2cf24a140ee81d8eb0a4a32fd4928518d90c2196424590aea3b719148ed52638f66215c719c6591c65391e7258ac11c8d392e71e8a951c9543be877926310c53fae7f5886d231a3ef443752df82e23bbc8b24e3d9c7a472e524812b148d3ef67de91cb10bd4b768448d0d1c0147be43185b90c7a47ba92dcbdd17862fe45ec8e5b24b5483e9079038a31f1eac8c8c7f91061418696792d717ee417c8018bc91e4232bc830919123ae412c5e98bf3231e2f0c5ef52db98c63bcc63252d98a02219a96bcbcd17c22f8c5e9918f178d4b563848f06a22b1fec3f99114a2d31f742b09168a5a70d941b48e04a5a31cec3ed882ca59f30847f98c1ea59b085c7d352cb8da221b2964cff323b94b1e5e1904b17be2fca79ec70b1e7946b605891aca58b085c9148834a5871cdc28d908ca58348a4731510f90ce2d4481f910ea57f218439992a8a57b00fc01a915310be155c7a452bb9a123dea95cc8771aaa4ade1f68feea56b37f48645249891621ba6a0cd491a824922959d21b1ea14ac601a80bea2a713048114dc9813e37248a98864a55f4a5c6c752ad82ea073c06352ab806a00f48f052a98916425a8f0d1e110d93fce36c8ff29a27107c6898e7b046e3a1c11c52a7a3b23c5c46983a8a54b215c95252a3a54621da952c7351f654a8e8d987c11f854a863b4921b2381363e6c788649aef43346bb8f7aa53f2f548c78bd29e3b487c78e812b253b064c123529ba1fa21b278ecf1d2533084c430529790ce37843fc91b29e3b3c7410392969e3b3c7494bc1931ca54a560958e8304993d7640988091b7d3c762f181b51e3a21d491491a32527217c6d2c035251b064c83a4f1d8fbe3c740cc81b5025647e494682489e3b066409582491d06084c4328d850372219c2f585d50bba178c8fc87dd201e14c447d90fd10da4a4478e8dcb1b82136c6e48dc709ae3694063803f25263d743678d9f0ee637b440491b2a52743242c190ae9e3b219c7228f1d0b064322948ce8310ea3f7c816928f868e426a807c8670ff6403a946c875068e426c0ec8176a037023480d528b9a860b3481052899d4e3bb26fccdf91bfe3f1a943c035250b3eec8145283842a47fa940d1410436433293fceeb0b2947fe0c98e38a31310dc8c44e31818e49849244e899fd63a227fecffd1c61392e7258aa49c7b38f48ff527d8e8a1d2443d527b8abe217c0a7855b10c5473e06a91cea4ef49dc431525fa4be21da936d26d10c145ce8b9887499fb085467e51e5a3ca21828f7d1ef10c545be8b78862a26f065489b513180f644c28d5d1ab10e942e604390b8a3930dac8e45279a2aa21828acd15910bd49de31e8e94a0832f645ed904117a949d61e592739dfa408292fc22f24bd49c61e58feea4df2f1c5e18bdd17b22fe492d4ef38e863bca936c4c124d7121484b4feba31a)))) (q (q (ReplayFast.packedGroup 6 0x3a648e58e3d15422adc7549303163a3ffc8028e2d25fe2f345f0906f1d2e3a7c54e8ab31d564c2c58c906920c638ac9848bc917ba2fe47458e471e4a3894746900322b245ac81b51bb940646ec991513fa27e4c2272dcf03269d41ee383907aa007400c72d917717ed4d1e4378c01268d45168a28e031d67274c26d89d4a28f014489b507b8e5a41ea82cd1d721e54d269a4886c9b17362c25a90589a5334a48a352c39c9a4b0a965cf3d05aa4b2c3b94e8ba0be3ad48bb8bf2a06f4be481b8e8b17b62fd4759903b25f64c1c8235147859a451a796d1bb1e594d3e32187f5107145265f58be9229209ec1398fcca69b3a648e5534b88a611442ca53498daa41fc6f890a3a146239c6cf5347a24a41129a2cd891b1a43229a1cd5102d14d0643787b924c93cbe4368b5125ee2a849828867207e2adc757930116423c8c79b8e2f25fa3a4474c91cb15122a745598ead26062c747ff90051c5a4bfc96b8e471e4a38a45e98e8d21de38ac9848bc9264a2f7482e8bf920ca396c80390431e5e3a5c8378a05140613fc27d8fbca6274c4c797533fa0c62a748348ab3262a2c62749c7231d25473e10b8246a5e73b3c8ce4ebb8412455c962525d90da4b7401e82551dc54ac6958803505a638c296ec86d007a43ea782d17f1c2a4b6a95ccd4f25714cd69698f409d37472c74c8e9b143e460c8375285a5624a1405f504ba0964bea997c34726214cf674b8f2ea5db21d425784b925da12ec99e84bf265e4cd4782910510ee4b7492e4f05895e12e497684bb267a12fc782887724ba4cd496ece5710de217c844812b25de1cdc80592dca5df3b3c97790ff233a0d1c386886d0072399a844c85f00a6395c7b992790e6e4bbc36a834710da095c01c90891d7634348a74f05a65e088c432821f10ce395c25c92ed10de12ec42f933d24ba4cd474188f1097e12bc78282f923ca4b1c0958e559d8a380c72a87050ede1dac40c86d51e8a21b497991ce9e0b10ec72b84b925da21bc25d885f00a64cf492e9335265e4cee99d87b3255d4cf692e9335265e3a0c25d885f25da21bc02984b9097e12bc72b8f63042e232411e88670f664cf48dec8770fea44d472f85d30fba1cdc78a91bd1e0a423299ec4af097e23c499793351ec608fc10b88c9042649743d98867044621942dc8e83255e1c8c7819201229a4b1499cc7dd236545368a688111d9242ca957c22310ca23c425f882d106244547dc8f29068e40b48b8525d8caa4cd425d885f25da12e425f84af1cae497443b92af1d9e4ce443791e50256477e99591dea67312bc92e8877097e395c25c92ed10de12ec42f92af266a014c223819326724cce999933b8e6e4cda99cc12b048d4abe92e8877265e232443387f5265e232411d8447266a12ec42f88f1258a0d1c2e98e5922e20764957525da4ba111c84ec1930242091a92ed32f045212ec42f92ed10de014c25c84af1cae08ec11e925d23fb1cdc781908d1c36111c42f80531a0e47f414e909ca4bb085c9978223043e497299ad32f266a485c882c21f0c7e219a99ac4bb10be4bb443780530972395c99a82f9220a4cde0908f72a66b4cbc427891110ee087c111925d0242111c94e525da4520d1c109932f0476219c43285b9088e3a0c25d885f11e212fc957910f9cb23b944178559222a4534887509d80664272788c2611e21341e42f80531a0a341c06c8cff01a23804130925d1ce139be1b38ee2a3fb0d1c0c9885f1cb247f48ee92e9053239ba999d0ff0e0a46fc7018efd26631fcc419532f888e47b296ececf10be21bc029812b211722e43b58f9d1fe61b541a3886d04ae00e48458d4b25b94cb684d8d311ef939be737885ea6573fcc14d93290ed539be1c48f3f1cde21e28fec36711a60dac8ec83a31dc605440aa838723f94ca6384886c9c73098c84352ed8326048497682171c714c9e43b884f1fe941b642f905920da003c0098878a64b389c5ef8feb24a32fe4928513fa1de38aa928ce5b24a13cb650193171e5a44fa991cf2d1c0541268249306a643106c1d152af90ea1f740c991711cb240b49038e83255d4c7e3f99258a41f483c7e9531da00a4c6c9674e89a0ce3a2298dce2d25fd3ef64368bd31fd23ef298cd04110e9496e4368bd3241a496a98bca0524aa280a7decbdd1f793a3e7158e8e9d472aac55481851d4539be737885ea62b3aac9855313a0de3a5a988c3cb1ef94c3e7f783c71c093a26831930d9c564c22751c17d10f139be016817919ee39ba72cc17711163d2a976c65525da487c72c92291d46082410991ed10ce213c43b88750e6223c411d822310ca16e41a3930d1d123bf426e92909d13219c4278877044621942dc8e8310ea1cc447884bf095e4c3477e87dd101246fc8d98e89220d4c3643285b91d0623c425f882f1dca4b648a6927b0ab205dc887d11d1da53a8e2718875068e21d475192e69d1f4c248224ea3895e12fc47892ed0caa487c72c8875109e21dc75188090fba174c77e87311d06087c94b8e3b03263a3c744cff30da221b471084bb10be0e841d18d691d11447e83c821f1f253a8e25784bf11e2195490f8e5924521cc44178ea310da213c43b887525ce23c425f9079222a21947dc8f29205a474a751c84f10ee21d439886d11d464b9a904cf2d14053a3e8df91069d4744547514e5990ea195490f8e590412) (q (ReplayFast.packedGroup 6 0x30047f383770846217c9268c631f8200bc50f916723aa40ea6f5c84f22694a1e4368347270a1b4477b884f10ee3f9c1bb885f249a121c349803f250e491c8428deb1dd54b3e5c48b51165221d422381930242091c1098b0f10ca456443385b9273a4e14560903f152a481c741938f24264bdc55b8ea9163a3ffc802931b18e24bfc7ee90931cae45445e9886d068e46c485989ed239e33649148ccd10de2ffc9a0873125b23bdc42f92ab109e3b1c72c80c7251a21dc90782d31a2a348488e8cf902923d0498b92cf1cf20f0c74090d526864b7a967cb511652219c81f8e4b16423c8c79b8e2f1d3a3c947148e8d10ca16e484d8e3f205a107c6b690bb18c62fa426d92cf1e262a7450f91d49fbb45644328867273a4e1443a844703260484123821325fe16e49038e83271e48a41a38efd0fba1f7c983917121fa47ec169902d10da48c476b886f26821cc442f92ab00f23964063911d2176136c26880931fb948c69c28867083621dc3fa884f24614bfe97692fea73b45640c9939ba6a621d26f0ca7f02ae2a026edcddb1bc2484a9bbcbc926ed457e433866922bd39fe36a886ca01312cc8044eaf9d5e21d29b1d38526c548266d692089f1b219c7c68e7e9cfb217c436825d1cf94e669c2882ea72f4e144165395a70a20c276fced71dbd40266d79008a66b10d499a5393909e396a724d3851c914d9e9c29366a7234c2443b5257a70a495a888cf63222149ae9c2926a9e634e147984fed86823fb2694cf63208d34ae6958d28a71f4e146ee500fa70a403a8afd3851ed93a6e9c28f549e134e147844e69a70a39a2748ce911d3548266d892089bd3471443a4ded9bda37a47b54df39be6457a9c6ca951d3d4e2e741824ea22349ec0da9090a59b4e149665209a412444443052ed89724bb443053898f521eb47035387a43e091a9c2c6590caa4db29c1c48323ae165295ad2b51e294aee68592ba9d8711041a38ff325663b0c9be538190be480e7f392e8a67f2f4c7238f251c523a7c9828b211e463cdc7178e8d156e3aa458e8fff200a4c6c96b90031c0e484c99f9202a6ff218c9a99090a6fb3a2c0b84edf87460ea47f98edd1dbd4dee8129090a4ff190493f51178e6a445a888ca052222280a813c863010200d40a19027213d4de643a8347087238aa9bbcbdf17ba4a7c5e1537590023c529b9cd1b213d42ae1768414a1d321d416690e8a5034a04433500990ce46dc8048e4521554dc61b69248a6df2184701872523d5480e4368bd3240649ba989d0e3269a3a7c55b8ea915122a745599315163e3ffc82b8b291636401c8bd93129e1721847228f0aa6db4564430526b90c21cf493551f5a3ea427a9b5c69110d93cc6430872b1e614b96432907925c94da6261907aa25744ac433532f90c236bc6d984ab23d5484e9098e3710c94bee871934d25f64c145908ab7151241bc99e8a9f15663ab458e90551e6e38bc72390531c524c5458c9057200a4c6c5e6904d25ae3fe4803906720c64c345e4932520ba41949978b289e8310e47a0536790ce391470187fb218d4b5e5e692d6a5cb4b944324da190be154c6d0536590ea0d3c8e253639dfa3ef2851c86d0daa428a708c5ab1c2142ae2e190aaa6c33fcc36a83a0a6bf21dc9aec3471fa148c643b8fc30f8a48c2989d313208538e642f81491c714d6e21c9356a6b340b42e185b91cda4c9a87dc86d0072095c87d4e8b87420e8c6ad8e8aa6af21d49aac34726313fb60a4836b1fd946ee8718e911d6646ea9a9d27b0aae408c83a5351999a483a99fd30d15124cfa814cf71017d4a1680f885f00fa4a1405f886f20520bd434d8e18a08f101c93453079dfa4072851d0a310d93ade11788769f7b1cdc206882c9d1f43bc7474d63a03a358c8105251a61a4942797cb5125ee4be45908f231e6e38bc7238f251c52219c81f8ab71d522c747ff900526362f348268e911d362a2454e90ef261a2f245f1900317a63cbc5ee8a1f17f213b47de520fa41e3ada7e9cfd31d6d494e433864324a53ade90f8eb6a60b2adc98252fb951238f271fce3f10e940ee54e92cea2ef190c3fd882ea64741ac980528ba51621d299ac3c726693fc67f88862a06f190c87952ad8b2623fc2cc5027a04e2304956516b9e4240e26f2c5930b2e3794775505990da4d248159058a69321b43cd9348a2b304844318213243e4a72907d20f10ed38961ce909a9d1735a47714e6f868e3b5c7a3803d1cdd497676b886d05aa3d1c1b3925ca60700bc05f53019fe61da2835d06b21a546468c88e06a68f38048bf93469e6b3e5c1f54eaf85a60eec8105305a60a3aba725ce4b1e694be69828f349c7b38f45514e9f9c7a2a8297bd2f715413a5e74b8e9e9d6b3ad497c4eaf9d5e4c0279acf3526013ab675693029d533aa498152a19f664a82984c439261d410621d90409d773d8c75d4d139a7e344a962cf6325893f8e0958fe2a5ff4bfc4314e2ba62221d26eecddd252d47468e88874a6171cdc1804eab825615028b2c73705fd4b7e76e8372a28f047c8a351698f5a45a267ecf6319f939e677e8e78a5af2f8496b8bd4a5fb336481c52578fe6495a82fd05f25f138be71792fca4a32f245e18bcb17c62f745ec92509ddf3bbc96f91651fc14bfe3068e949c5b35dc70251cb88fe15dc2ca4e999c963cd49808b211e463cdc71792fd21c6) (ReplayFast.packedGroup 6 0x219c2dc8b0f1c4e424c72b915110da1b540c98249048e473c91c8d29259a4b1475d8cd920e63bdc74993631b6e21dc7e98227045240e497f85b30b5646ec6f5859521924d149618d7b1eee380c92a80db01c213ec95882d32052217c981803f0076115c43c90851c261ab443d51bb9c360b34701901f1f42217a97fcb8916a22ca45878fdd22b2219497f8ac110ce40fc8ba89ed0b724e749c28e272126215c3d988751cae064c12392cd1b6e46ec8e79073143e4d349c68ab71d522c747ff9005263633646668ebb1fa640e4749914510ee48e469493631dee4b1454a8c71068e164c2cd91b10ae2189c6f58a050902475442f8a9d227e3c92694d15910ca219c2dc8fdd271e4e749c28b0f1c4e424c72b9175251621d48a8886d0daa1ecc42b8ccd048e473c96692c51d7633648398ef71d261cdc6db88771fa640e469485b30b5637ac2ca90c9268a4b0c7bb925505a646049424deb97122d445948b0f1fba456443292ff1582219c81f917513da46ec50f934d271a2adc7548b1d1ffe401498d91450b724e3c43a939d270a389c8498e5722a221b454a8c710ae615dc3138a0523aa2a74877930d1e4a217c8b48fa11c0e3ddc6f54f259802392c5908f231e6e38bc96b937717f2417c5e4886f143e3a747928e291cae45445e98e8d10da27b48ac8ec7006a014c16980c7211a3c1468492b1268e44945f98f212096417482d906518ea401c7fe904318e63a848008d8b2092380c8ad8bee9a532c3c7ee915910ca219c8ba85b9273a4e14713909310ae091c96687b3239e3aec77b886f10ee34a412488751cae45441a385930b36407484d92c30af641ac1e3841b20b2217c01a92b102e2352c97a8367219d389e7ee915910ca219c3d9917510ae21d49c2939d0b723bf43ee936510da1b540c992391c4e3fac83591b3068e164c2cd90371bda426c6be879b10be40b43ec80351bf637c406390bb1b3e136426a8d831b5146ce43a917522b2219443385b9273a3f745608efd26ca215c3ee87b3032648e48e78cd9152a4e3c3ef93851d26389c7f582d320d64a2c8d9885f006a031c79685951dd64d94436879b10ea21943e683471e96426c88e902d2152372485d4f2d9fba16ac2d989ed10ca45643ef914510ce3cb48378b8916a22ca481f8e4b16423c8c79b8e2f0fba16e49c7921325ee2adc7548b1d1ffe401498d92d71d222a2454e90ef261a4ddc5fc8bc917a621b442b8c71199a4e14726858322be42f486488771fa620446bd851124aa3c1481c8fb3143e42347978d991d564cf47f4854320862f0c86d900717b2140c8328bf51c2a417475a914f1c022ffc6a38be91e4146ce7ee85ab0b66456443288670b724e3c43687df0fba1ecc42b9385273a4d048e58deb1dd646cc92985952706204492a8e4d1f6642346cc8eab229e150c70a91c29fd73bf46ce4e27a2b21f744338fdd273a215c3d991751dfa4d940c992390fbe4e148e78e9319b2091c54a89ed00f203dc076885f143e280c6f685b30b5636745c48b5116522b04433903f1c962c847918f371c5e456443285b9271e484c97b8ab71d522c747ff900526364b5c8a28e9115122a74877930d26ee2fe4837933d2086401c832905d1c4e3fac5fa8eb51fba1ecc9ce938500f2217c8e5886d268201f40378bc917a631c4666887520d60b347b891251bd63bac703859522be3a6424388771fa630048bf916a9bd721b4432879b21461aac6fa86a71bee1ac470190bb099e21ea6f6c7b310ae21d41a39037203a41ac9a452ffa70a4e748ac886510ce16e492292ff21654916109929ca5ff4bfc7419244a5ff45643ef87dd1dfa3f7442b9385273a219443385b9253a085c1098fd50f664e3c7498ed3223a369c9b2886d0daa064c12492ff0b6637b47758e072366494c2ca93450ace20446bd8e031eee49f43b94ded90ea37b46fb8d9d1e9600fc7b352ff8f6640dc6f68df30fb145d69c2939d22b22194433917525fd4a8e9c28867109a1fd421092a29fbb048443a915910ca219c9ce9385088e064c123821325fe16e47ee90931cae454443691cf2452481c1a38deb10ee4b3c169932d1d8e106c42f8ed726814b3e9678e1f10ea111c0c98121239e3364666886710ca45642dc939d270a48a47ee8deb1fa640e4907887718e22e245a88b29158240fc725824704262c3c5908f231e6e38bc74e8f251c524bfc8498e5722a22f4c746886d068e46c485989ed240e2a5498b90e31bc221bc5ff93410d221cc4368885f21024aac9cc8ec71fce393424580c7251a3fdc1d48a1f027e47549a68e3d153a2adc8778ea9261a2c747ff9005263639e484d8e3f083e35b46318be920c139e61ee8e79214a0f146a08e5121b24c2c8464de196a22ca4433903f1c962c3c5908f231e6e38bc74e8f251c522f4c7468875068e2a544328ed7254e3f9c20d8377070e108c1bf8de110be426c9268c631f8239e40178a1f0786475498990d7153a401473b90ef26362eec92852cf90ea111c0c9920710ce21948ac85b9273a4e149148121239e3f746f5887704523364666920f18e22e245a88b29158240fc725824704262c3c5908f231e6e38bc74e8f251c524bfc8498e5722a22f4c746886d068e46c485989ed1d064e3c54a921325ee2adc7548b1d1ffe401498d92cf1dae451c691923121364cb491b9317250e))) (q (q (ReplayFast.packedGroup 6 0x46461059190a007392c5908e4721c64d349c68ab71d522c7482a90531c523cdc717904d25ae400c54492cd15664c5458c8eb3241a3fe493790071d1147c65888f1d161d473e9149398a1534e148af90a9227d3c9e91492a2a3df2194306886723de3c9a967c84f259d484678e85f6a3df219c2dc91ef201e4842818ce5725da02fa6b1c1991d994aee95d929fa3c607ca746d11d02c22192826d04d1d1a4a7c5e54d4da2263c92940c207230d45168a2917b10c94d8e9b6915f1e154cbe9b6932ea4e7457c97b913ea70f04ac9c352a39dfa4e1475289152731431643b8fbf12264312944c12b230d45de6e49176a25736646ec9122a283395c75f51758daa21b401b834722e9349643792f71a493786437915f21521ee48404f11813a41f47c882d305e63c426dbc2d51b6d4a6e942918125353c7678e8874a6eb219c94293749e3b3c742f185eb1bc247ae8dd90c29bc346ec6f04e79a03a426c05b91a69bc33c749a2885f0bc617ac8b5886f088e17746f085d50bd23bf43ef87dd1cf2204c10a91eb10ce45048958e83043e21dc944902d254649cc87f82cd273a38549b18e00a25739e410a92e6a283219c413821522d621bc77e821b03364e74874914122564a047108d4d1aa6358c202903120d64c8c8e791f11ac145064339131273a072c8a0814d028238b28f5ce79104e3c742f18de1042a204c3ef84470bd617a477e91eb1c9221949c5887721b2088c7c4904107de43429c5d181271643fc8358f891b79392678e85e30fbe17ac8f591811cf2204c72488770cd237063f591ec9c9339e410a8e4904464b9a724cf1d1bc2178c3ef85eb23d639e441385dd042a111c2ea85e91c924a8c6e08fdf1e52186c98b4e499c9245fc6e28f2925cd39e63ee87df1e3a4d1442f85e30bd6445c22385dd1bc2175477e8e79040e06d443391eb231e41840cc858d259e397c7fb861f21b221946e580352589436643b8f791f121d2c835876ea0c3178c6f088670bd248a496786270b3539e66f08dbea5134a247ef4de190ea3c7440e934510be050c6d25317a3e2093a9c5d38b0c3647c2889cda910bd4a761038d4710c53d6e1038f5aa47348e494e4e619cc24a728acd159222549fe93f929ca7074e0c94e4edf9dbe4a7295ed2bd25394bee9b8929ca6d34da494e532fa2b24cba935d15924d5427684e92faa013402494e4f0ba2b23c2a798d1591e6144ae895929ca62742749895367a6ce4a729b7d15926dd4a06940929ca67b427499e4e97a13a3a5a9a6d09d26994b46968929ca4c7498c94e52cf9c664a728edd1db253947be8f7929ca31b45648c6516ba2b24afa960d2c12539454e8a9929ca4cf4564933526da2b249b2807d00f253949de93b929ca54b4a9494e517fa30a4a7274cd0dd253944068ac9100a3873f0494e4fa59f4a4a728c5d159231544668ac9118a3d745648f54e49a2b23922692cd25253943de87b929ca307460c94e5253a2b2466a8a0d1412539351e8d1929ca27b456489e4eb5a2b246528ead09d23a9448e891929c9ff342747fc50dba0e64a7283bd07725393fa68ac90169d57409494e4e459c8a4a72729ce53253936668ac8f749e9f3d3c94e4e9b9d364a72799d1591e653c268ac8f089e373c6c94e4f139e264a72861d159218539a6734929c9de33bc494e50afa2b242ba797c5332539457e245929c9d231c9494e52f78e664a726e4c72b253942a639e929c9e5b121494e4da989064a726c1c4c7253935f6476929c9bdb18f494e51b38a5a4a7282cc8fb2539456e298929ca09323bc94e4d8b89664a72800c4b725393a86260929c9ffb23cc94e505b8ca64a728b2d15922c9412e279929ca24b142494e53478a1a4a72763c50725394a1627a929ca30313bc94e4f25a2b23e6289fd1592131445e8ac9096a12b456484a5219a53a486488b5029825609226bdc035068e45d49645345a53a4564733c653232945d68ba8e669fbb3f7494e4d4fa51a064c05b8248a72f4e5c48a8865243e21dc1e58d4f1efe0cfc05b909b1abe4a326a7c86510ee0f2c7fb90791d820ddc79d80af26f140568ac901525394a6e7bb929a9aab35546a78347254d37ae8358efd242946ee39a929ca54741ac77e902d20414ae611192b8a4634a748ac87330da6405a97fd29d1d9e3b2c3b687330e4a21bc7bb8e649fbb214c765509da2b2287294ed15910c136de01b80c29bcb1e6c6f252079cae4bb4062537b90c64564430938522c64dea8acc87522b2213c43b8193240d456690f812122b236dc94e5245868e4d828acd21f22b24914104909ca3db21dc427912ca2b3048494e8feb0412219c10b915910ea1f743ef8efd24524e148f68e831fba08ec83c88771af221bc97f83df24624d649518ed6a5ff4a3c43a520788763f749034db78412491410b9229226647b29b1c3f506da42aa75dc863040e3eac4488ff0a58b44740bc5191843e10dc127525ba4b640e2756cead207e2aca9c4d38527124642889c8610e66444a966ca95153934a683885b91cd948e636887331e993c060cc8248a6db18ec320936c9e773cec7808f809cc3219c9c287f51cc2162486351a782e2469c0b951cfa2ea1da2713c2cd07920faa9cec26105e642e29bdd37b10c545d616a8e7e9fbb088c10f9245a43e04849228fdd22b221943d9917510ae333443a9385273a) (ReplayFast.packedGroup 6 0x45bc13084471b9236b46da8e4d1cc243a443b83cb1df23fbc77990ad10de38fc7c48d6b04f234bc7c550e990c6474443a83bb1d76219c3fd9229259d39861118e831cc221da854c87523a2111c6e48e1d1c0242a442f90e90446086c741887710ce4a1489f8e61909e3982854c86310ea47442238dc9270a36a489f8867040e461c0958d99222e376472b90a9239d43a643a83d123a2372443190e910ce081c0cd8ebb1dfa0ee479391cf1fee3f3c7bd8f7924be4a7e6a0929ea27f4a146e4938510ea43c489f8e570256412469550e9a3a237243fd91cf1dfa43a28e8c86323a2219c9b6928510ea0ecc22182151c3a37247d8819f033a4dd443b92b70796389c79a537590c621d41d991d110ce4a149b6821508864c7c4378dc91f62067c8418e1d26ea4a54778885f273a43a470052b7867e0ce4702844310ee0f2c11192b6a3a321d443183b3088608548e891871fe2217c0958e571b523eac6e79385222d3eae431821510ea110c1d98fab1fe2461c09593851a99430e8618d7d21293ec64318ebf1f62395c4489113215d3bc69b692851d2236626a6ce571122353280ccda921e14d4666c9350a63f4c7c4319019042a457c6d88db51de221d41d9928910ce43c48c49140a5134c7c431901910ea0ecc10a921f1d764a247f8885f1cae4b9c8ac5019a032336492c935190ae213c9a8531f90ea4c7c90f915f1b6236d47788e1d1b5a476c0c99217241e21dc4338ecf26c643c409590292596481a8edd31f109e064c90b8876a41f086c105824ea42f487c6d68db11b6a088c8c89029242d4c7e90f901919b2333498f884f10ae483a98fd05b0f72333443a8cd922be406498f92c123b621dc9078efd079648c47129028a1e34a149b690aea033406410d886726da36c46da8ef12032086c4339285044621dc4008dad1d9e42b487886c122f6487c70e8f0b215e04ac8248e571f2a031c941915310c545ee3dc93852032088c83c917aa3b7476c92b8eb710cd4066878921f20324e146d88db51de23ae4433901110be1ee49368f4f2052066494e526da70a49b493588631cae44ac103939921533bf47f85011a022064c814501183263ae443387b9270a36c46da8ef12022218c8af90a910ea40546ec8d79273221dc93a906b23d2399275cd285270a36c46da8ef11d7240a40cc87b91d364b64734918d0bca218a75ccdb11b6a36b49b15019a43e4064433820b1d71406690f901910ea43c46d88db51de236b470e92851bda3cb442f8f1122be4d8c8578e57006a3c6a80cc8751c3a36b46d88db510c608541d98f4f21d240647f89217a6c6219a7fed13f1ffa425292cd38524b237647345207a40e3e560ee8f949e5b36c46da8ef1250a37b47968ea1215d43c68788dd71bb2457c6d88db51de2485c9c287b9243e3f1c9cc886d1dfa21d41a2909b079645ee6bc8876a42f21d497390f0a3a3218c1d98ebaa5cf4a14433820b04364b9a878d15f15822ffc8788db11b6a3bc463891d110c62c3c82d913f215e04ac824921722f647fa90bc7b9032621d422382490446485c83b517ba2f648244f6906f21c64d3474b8e371c7a4be45908b891c8e36d46d692db088a082c4338b51207e3ce455b8e291d522c7482a8f371c5e413455993151632415c802931b208a4c348778b2b1cae454c0c980c703be092271bca9f1c6e4cf28e8d15f1b6236d47788e69042a474484a90af02564db49278866a31308546d68db11b6a420c0cd886726c64db4095918910ee4dd47419128a3a339a46d68db11b6a47449b1821503264e1a8e8ce691cae08548af8db11b6a3bc4433924f025644fc82d8ff1076621d2927c21b225139a68af8db11b6a3bc485487b9231a3c240958e571cd2493c433821b040e44a2927c7b9270a457c9279177243e213c77e8f1d10ee427c111927b1e024ab2734ce1d2106066c0cf900f1cd2219c30e92cf10ea21dc69591d11c013f7636a8fdca29716e41278e8326da452c9cd8223043621dc6e0c7f51e29452e9b6857922954e6e594824f26da4e6c123812b1b8247ac88a8dab1b662e2481f918321c64d349c69305156e2a5430689ed23aa2a747568b231d3a3c8c8298e29156621d45609315163e3ffc8278e2f209a4db4123812b24e621bc6388ccd049e395c75085db22a6217c5878b1920d2414498d92d70fea46ec43b8fd3227e087c72690ef1c724c345e48e6f1b7e4bc48ba8ec29cdf36cc6d592db10ae20347378cd924b537069b682470256093c7418f4510ee47ac6c58d831b824db49cd8247025647ac1278e8326da3d1443b8247025616e43198d8b0bb23c4c799858927254e6e9cd85b9049e3a0c9b692111d42454c42f919f1be646946e5911d02f2050c7ae8ee49be716e4741936d1e8a18cc43b8eeb1be61fa4862519fa6da4844750885f0fba3b9490e9138a34b4db4908824f222b445478952118b72484493b514b9d0618cc86487ff229543e66c190f91daa46947894de9a6da46ec10a8e5322620ecc6f4919f1e1a4a6a6f4c3b31bd221b294dc3b3253641ac80e529b842a46ec729919f254a4a6a8cfd345233d4a6e95992fb07524db443183b3237608541278e531d0644c475f908303ee4a6c43b8f41083645ca94dc7f51e9a4a6c78a52fba6da3b741b6886f1a4a4bdc42f92fb223644e443152fba5f621bc76e91791e55)) (q (ReplayFast.packedGroup 6 0x33346d4915f224a217c4378c011e8a39647f6829d20be204c8a48f2125f936ce4338877264e1fd46d951efa376219c8f7915b20124cbc99350afa0b6499c8574e79a5ee218c941c447235621b40c99245068e44e442f8d9d20d6426c91491bb26824a0c7a692a510ee4ba46aa841b1cf20922941d38510be36a44368447032649146ce906b068e426c0958f2f2366394c81492831d9a3a0c43392cf10ee106c974885724c633f43b98de52146370c891918b1b4242bc96893892096189c87a8df11bee38426f2c7d31bc94b3e3fa92cea5ef4bdc692c8631dba0d1c223909b1b3a064c8d5913910da217c692836d06d60d9c8d38e79237602d4766886726e621dc427915ca6e7218c1a384472136064c1e38e3f205e4dcc0bb52f7868e111c84d902d1b3a064c82d92f7025609247668e83257a27b48d58c7110da2f4c82c8d471cae176476385d322a6031c95a8f57235a1f746c74d4783264d4c5c491f11c8e111c7668b511582219c81f8e4b16423ce47148a952306438c9a68e9f156e3aa458e90551e6e38bc82682491d06416c76e83471a8e217c01a8e59251a359c0ec8d21027e344c97a886516524b4c63183671ada48447ff886f17fe2fa48ea87dd22be463454e92470c4e4c749a893949a8f416c76e902d088e0d1c0c98d471a4a36a44699247215e460431392670fbe4c848f652bda2b64bde82d8edd068e111c84d902d1b3a41ac0c991ab10da3ad443792f722d64af48af927324721b448f485d91b76174c7ab92471d4e21dc8408df926ba1a4474690b49d6b416c22383470326234c8dd92a51d6a408c9be500988724d726d9cdb3201143e6431821f044643e4433927710c93e4e1248ecd20f23e4a990c19926423c029aed35d10e9499e82d819326a6499c22387b30b261f543eb8de90c42358a6f4d05b03264d4c3d985930fae1f542238de91ac7219c6b1812b23763fa26f4d05b03264d4c3d985930fae1f546f493471d8e3fa26f4c3470326416c9a99267088e189c9318de92302186c3d985930fa61f343eb87d50b6616ac6bf90931dfa37ac7ed886523761f743ef87731dd6391491e856b24f9499e2ca87d10b394bb69769266a69f46ec914934e9b9b373486182231d224a3c77e91d1081e442a8e8c7fb239d4a3e43a90c30796111c94750c39b9a21dc43a90c30256474498f886f1d22406442f8e65109e36b46da8e9125e5430e8e88dcd1d22406442f92852186387401a8faf1f524dbc72b92611c020b4c43a536f9d2237349b787fb2452473c9678efd243e4d7c43a536f9b6237346d691d120b636d49b78e1d250a3a44861901910be00d47d7931f10de21d478882cd1f223c6a80ccea1203137366e68874a1874bb48ad90c29b9b219c6e68193088e483c6ec8dcd0326219c223920f1b92473c427935b10ed37666e492292729373643391d1263e21bc70e8dcd1bb237448b7820b0886461c09593452186217c72b92ed1e2236dc436880d233945be3f98877088e45bc1e5928ea2df219c8b78e1d1fee1fcc43b83cb045e111c7bc83b71aae347c6968d591aba497c6938dd11bb237348e8931f1efe41ac836812b1a1e3ff43b8830d1c9a3fcc1878f9b1c82459268fce011a723df28b7cff70fe621dc2238867045e0f2c8b781a91fdd45be7fb87f310ee111c433925f045e0f2c8b781f302a63c5a8b7d1d110ce37346ec87f310ee111c7fb925f079608bc7bc8d2722de0e24914905b1a22347c97291f323c6432c6a08d331a6234d469b9031218642bc7268da910be3bf48e88fe30166139c88890869fc738747f1503199f23bf46e691d1263e21bc70e8ea110be4e5c818803110f2013467f8d03218235a49714d1f90ce1fcc43b84471fee497c117838903ca29fc68f90cb1fee1fcc2238f791a8234dc69a8d311dfa474482d887710ce497c94f91c31a224b845878d271bb2373473892ed13da026c9048eaa9ce3416c8e190c3215e04ac7268e7124f64dea68fcff70fe6111c7bc8efd23a2416c43b886724be4a7c8e18b0f1a4e37646e68d1f1f1e430c095906d83263b327c7c85f1a224b848e88e1d25da27b483e82d301363e3c904cb8915823bf4960844716a6219c6da8dad25b648240948c7120da3a8c84e9350a2df09347e78f7b1a3e478c68081f302523f9294fc867045e0f2c0dd81b107760ee47e7929f1ef54746431887523a24e146e4844722de42a40cf901b10ce081c10d8ebb1dfa0ee479392bb1fee473a95dc8770796219c7e792bb24bd3aee75d91132501406e431916f2152067c8e88dc9270a4a143fd91cf1dfa34b480d909f1f6204ac6cc93669f63218c8b790a91b9234b47d8901b9c3a395c80d911321e13ec6431916f2152067c8e88dc90ff6473c77e909f1f624d9e0a1885e9f63218c8b790a9033e47446e487fb239e3bf484f927b1b523ec491492ac9f63218c8b790a9033e47446e49385250a1fec8e78efd1f62081c43a84471b5a36c46da8f0104463a0c43b93670b0a4b3a8b7c86322de217c6d493851b9221d422383bb25023cc4433528190c6081c9408ff10256395c88b4f3190c645bc42f8da910ea0eec2238dc921e23cc472b900102560b4c75780bf203a05bc8fa516f90ea218c1dd93851d76219c942916f1e123ccc0959026a2df4c7c437887510c647441dd8ebb10ce1fec8e49285011a) (ReplayFast.packedGroup 6 0x22976c2e900094e461718004a4330b840024dff858a00126c0c2b10009368e00282ab000d3a6e00282a5000d457e14a80009bc306340005351827200227c9c12f00114e5e0888000a387043c0004e99821a0002960c10b00014e660358004a3770194002522980be000297dc05d0001416e000805700054a8e0208000a5ef21d497b8efd088e064c951886320b64bec91491bb27324b0442f8e9923864e5c7c952c1a5f648a497b8efd23764e647fb92c1109e21dc42b935103264a8c431935320b62b042238347152a00d472c8fe7251a4df468a8ed70752357c7f9886f17fe37848af8e9b248e3edc6d18d811bfe375490c886516524e448e192eca723457c43b844727224bd410f8e21078e219c93f91d326d54bb6431905b22be4bb487b934d1d3e27b443b8c71161e391c5c492231ade35b47258be916423c8c8298e29156e3aa458e8fff209e38bc8269029043e447c4338b512166424c8c1900523aa362c6c1931b153a4b6c7475029a2be3fdc82d82492052429c886925322d6189c6c18f8d1de6201c3b890e121be3ddc73e8ddf0afd4866960884f10ee111c90c9270a5f74a8c431844703264bec6e68ea122a6217c777920f10ee0f2c95c520f888e064c97d920f10ce4bdc77e934e9b9b111c0c992fb241e219c6e68f5b02564a8c431935320b64bdc77e8347212645ac2e1886f1a5221dc7ee920324b93f7682d916b10de3f74732885f1b52499c7924fdd9eee3f72694ce2b044602bc6945203a546218c82d8f5b025645ac437836d088e064c97d920f10ce4d4c97b8efd2126170c6e69202a5f7064c951886326a6416c97b8efd10ca4bec8b1937ea5f73d6c09592a310c6416c97b8efd10ca470c42f8d8b1b06064c97d919110ee111c1a38d7b25664bfa6bdd2a310ca218c97b8d8325f60d1c0c9905b1dfa470c42f8e59232221dc6c58035251a34547ad812b088e21b48e98d6725a635ec97fc84f25fd4bee951886510c64bdc1a3819320b63bf48e1885f1cb200d49468d151eb604ac1d7844710ce4bec7be8f2f21f621bc8af927324ce4cd2797d2a310c6416c97b8efd10ca470c42f83470326396401a928d1a2a111c4338d8325f63df46b392d31af64bd46c58f5b02563cbc81f887707da215c0c983472546218c82d92f71dfa470c42f812b1b16360c6bd903f10ee3f9c223928524073ddc90152859b06362c09592851d22452c8ce823d25d540fe42992fe9e5f4a8c431905b25ee3bf48e1885f006a4a341a381931cb2111c43383af25f63df468a9335a66a3cba97dd2a310c64bdc1a3819320b63bf48e1885f1cb200d49468d151eb604ac223906b05aa21b495992fb24053d6e0c992f7088e103c12352a39582111c0c992f7076646ec91492a310ee3d6c433903f152a460c871934d1d3e2adc7548efd22ee2d446668cd91fa640e41a3913910be36a4960938507722e2486d910113da36640958e5320521d740db81bb036631c490c8c6522a22c440bb817110ca2ca44368bd3163a4aac7ff93691aaa3ac4802918b2242347498d8e852005366697b83b323764e141a381932272217c88089ed24523bf486d9399088e4a8c43b8f5b10ce1fe481f918316a2333466c8fd3207236a41dc83bb15822e2454a8d9922324d1488b913d0c4e36ac58890e702ee05c49a593831e0a21b45e992ab2066376c6aa93131f5a4014432931b18e2400a97bd22925ee0d1c22391fb213636745608ccd03262e2454a91ab05a646ec638886d1f4a438c9a692831a4a4d4c8d988771fa64d744328b291d9a219c5a8903f0b723ad4729902908263a0c20f841b19b24b0486d938f18c640e43b38edf1dae378442f886f0d2244e48af927f161e378c99f4eb59d9a219c8d988772506349422391ab10da46ec914938525ee367483583472136064c75a9345254a21bc955885f22be49cc94692471ab604fc3139335239d3b3622391b310ee4d7443292831a4a46ac43691bb24524e1497b8d9d20d6064c7668f5b2322087c09591c32732353c75a885f1fee3cfc43790a722be47a43a59014a367111c8d5886d23764bdc6ce906b068e064c9a7884f10ce4b04766812b25414a0e22391ab10da4bdc6ce906b03264a0c431920302563b3443391b31e5f21dc9a7c84f269d46ce0c984471b3a41ac8d5886d2506218c901812b1d9a219c8148e8323663cbc9a9924523764e1497b8347213640b49ae841b10ca4ba48e185b910ae217c849900f0ee639646c18ed51e263b1c85d8745219215b48f35203888e064c92291bb068e4d147a692a510be480c43b52f7888e3674835819325ee3c740958e7910ee46ac8dd886d248a3d3273ccf1d025639e497b84471b3a41ac1a38193235646ec4369345254a4e0278ece790fbe3c7482d92f7068e111c84d902d1b3a41ac0c982491d9a3a0c8dd91ab26a621b49228db308364ba442b877323e243e42ec90aea3e32e240c984471d9a2d448f88ac110ce40fc54a918321c64d3473c87dd04923a0c3ef834721364d649c7921315122a7455993151632403c8a2902d1e3a47bc4f6906f267a410c803906720c64c3474f8ab71d522c7482b900526362f246388d9d05a6416c6d98f051c962c8482a8f371c5e4b5c7238f391c5241349ae8b2920ca417499291ab10da41ac97b841b25d24a941d684211fa62194114937717f2))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc2bb8eeb1ebe3da46fa8d9f08e611b443d504b90ea01ec90f910104261ee439b886f0e6a423c7b992a300a2064c3dc886f1dba094c74c83471bb600bc0638cf91e954e2632e868ca5a3067c968510183264402819d03310cd4a8e7b992a3211d4b460488f809b4306044334d0b8cb61a3269ec0bf018e34f46858e00a353022478f4e879a123e02876c85f04ae421a70bcf8b119a4d72880c7b322013f3629d8768a203487c88087bd0f7221bc7898875068e343629d91c09e2721d43848f4710d933d667a88789a033b3c77591b89cf721dc6c8912ca59f1d1c77651018f6637941b7910110ea0d1c1d4821304a60ecc84d841b10ee3a0c03d88170f6e1ee47e1886f1ff64b3c0a281cd039544062228de5920601ec1098875088e094c3d987bd0f6e1ee4437834707420ea414f8299053a348c6f292cf22020eec1dc91b11cf608a41bb837f08363c5c8178f7d05b634948aa8d011e263dcc8a781a701a234347e68e169e27013c8038fcd1e25340668090ed10f23c4e017817a9cf746c412988770fea1fcc433821d21c6350c69291549a87219443a915110da0b6c7bb80c5017e3df470a84d1005e350c87b8e7b01463c4c1ed52cf90ea0d1c12983a91a463a0c967909b203a42ec29a90f7083639ec16991551d0e438c74c8239046d37961298e8310ea3bec10d907910ee219c41991011fb6379476c91a8a2470b3470052cf90ea0d1c80e92cf0741428e81790f71cd537960d085d51d7d33f617c886ea4c70bc417b907ca59f0b6c8d7532f879e39aa804cdd1107620f4768515b9ad24c5297ec3c71ef93c863ab8d4f229340b47be50e190c6050c78f51e9a3d22334870505f9d9e3ddc3b94f4581c23dc2892c3d11f0136663f38d98a6ef453c8718ecca5af393439b92d6a64b39cc433505d8bbe17a44165065a1c6455279cd0430b264b5e28d8f729e6f3dcc45b8106a0ab3e1c7b99399229d415e4168907106d4c362ab885ea0c7051c0a1912f0b253e3601e8f8d017d419e6c98ecea00f013c0288878a2a700bc8a98cf9018d410e7268592a67b0c1c952506f889a3e7a8f7c38106f2381285bc0c5112a031a6c8d0bf1b2242da6bdd11f1af6219a739c86121c6423a7e3c65d2072219c1188e6a9d970a7c7654dd79bae3f1a80ac877045640527ebcfd71ce5451620083ff07514c5687b8e04a427154c2ae92029d3712f474d50af9cba3ed287cc339067e38127a9c4871ea547c63dc8838a41f121c9074db387a23df29a5c65b0cc24d2a73cc3ed07e63c7643b865d10cd4d1601c885e9d3f21b423590851d3e4d1285dc8751a863b7e1668ede9d8f19c43f24f138622029293fd27f02f13e9e3278fa69b1714fc6c54e4f9c9e2182807ce1d05d54ba670a806ca48b07fc4334e179c2e04ea80ac42b10ed47a6136886c9a9f210443b51cf8d9221ba704ce0908d14a967078116a67f07f44334de3885221da76fc3e510e94e3e230885e9d6b117c42f4ecd81fe21829aec28d10dd38367068492a36714d42914d258e6a14d43b4528390c20be497f4d9590de0a2c144829d223138a628e8f991c52373c6ca4fa58b5e16c41d0531390c636342f684c91c05376e1d083a90532348c43c5033a1c60802782c86105e2037408053838ac215547034d8d90c617cc6c685ec9b2b3654701534b90ee0fc44334dab9b1a3c5289ec121222f01ec05f534588ba217a9c2c86f05de4e1488cc27104ea21e2727d21925da040a81fc861207e393c080518b9c0a3c5c19d83a29d3712b47014d2d8042004400688789b4721846d18d2d1d36083c8c54e8590ce196c74250038d5a1a949a74e858b723c5268ec5b925d544860cd9182a31721848718e0100ea04026aac8611ee603fc04590e2a6d30fe47004e5380a602247b94d99909221da81fc86100ea03540805285a50a40fa880c3bd076620ca86dc85d1f654e16437828d111e0a4281cc65d0cc2219c0cd88649fa70db41b792490b2545de346812704a5438e06980dd1c014bae432865b0c1618128a5c86703fe4e641014e9187960f8a942c2310cbe219a81fc66310c93e9e42c8fa6a66b199c330886502a606a473e527382b2057443c4f2f9abe0d0c0ba52ff90c203f445480fe9af721940d681eea3230ec41f051638a6a21827bdc5b90b7e3dea792c86f04c20a22933ce4d00a6483c4374da990ee1fd432e8851108d480e3e087bf1c0d3f761d983b50bd934a60f588649eb7395c04085f4a69f16a42d6887aa573395c0de855b0be9483e3da85af0b25454e0c9834d02e53a862bc8594a4ff05cc93f833b1c09373600f885ea4e3218439985350a39377e4328223079607a273ec1f110c9437e1d588c107494386137886c9f1b0b441658e00a2d7156c0df85eca4a70d3c01e81709da3219430285ff0b7a3b42886c8650b7615a43024e8f9cae156c0de85eca5b70bf417c87690da221ba98dc07b0381360e16d876a9b1714d4430805300f203ea8eac4bb0bd9401643987e2a30707244314e6d8b7239b488fc5b90b8a39aa814c09d00f60b34062504d90c601ec0e24e2f8f46002a827c79500153ffe3bf800a9d531c4c0034e298dd2001a829c6cd00053c8e2a6800a9c9715140054d6d893e001a911c4790005391e23380029d3f1194001534d86c2002287bc33300114dae1958008a3a70c8c004527f863e) (q (ReplayFast.packedGroup 6 0x3dcc7c382f721c53e8e81681d521693c96259853521fd4e1604d809d01220254437914f270a014c792907ca39f218409091cea1471cd44304ee18e6a425a97ec33925f9414e82991e6a487099442f521d8f661ef490e92429aeb04f40a28d751dc2428a913c86506ee489a902c207240946a643181432351489e78b8fad033a39aa90ed21f10b621d43de87b3243a064c1d492270f7221bc14d886d0f6e3e8c7b4870b0eb248dc90a902d1dfe3a0c20d88771a9e3d7c7fd83b91abe218c0bb868522193bfe3dc886f053621b47b4870b242a3bfc7d187610e12390c9138865243a064c1298535081e21846f282091a753da63d987b910de3e8c721922710ca487414f819312063da41298d250d0a14ec33c886122a6082443188670b7246d440788251dfe1f7c742877321363a9c7b04f699f4648740c9922710ca3da48e68eff221234ee43391b590c61a148da5109a39a3bfc7b4910910c2218c74187b30f7221bc7d18e430f7a48740c983a91206087c10486850a7634ec7be8d31059a438c8aa80b51d1e41d269dc8771dfe1ee4437829f12061edc1ee8d3b102a1fcc3b987472626407c42f531390c6155c9894d3ba05a21dc7e18eed1ff61d541d791c6a39b3da4884886110c63a0c3dc886f1f46390c9138865243a0a7c0c989030f6e1eac8e68867043e082484d9215205a34ec34282d321c6455405a907502e63a3c88e880f0fbe39ea8e6c8631d061ef43d9819307521ee443789030f6e1eac2dc91cd10c63a0c3de87b303260ea448187b70f56203c41287df0ee6426c20d8fc310ee3dbc7678ec91dd618cc6c486851fa9442629a8fa29ed31ecc7d18e431ed2458a7d1c7b3243a489c3dc886f053621b414f8fa310c244248d09099249546863d987b910de0a7c14d886d243a489c7d1886122121da4412819310ca240c84c81212341492e74187b910de0a7c3b488150e5a1dac9138865243a0a6c0c989030f6e1eac431924b10c61ee4437829f0ed220949138865243a064c48185bd0c1638ea884c7bd0f66064c1d4886512061c2c3849237024248548a9902d1dfe4684741841b221248dc3de87b303260ea4481886502421c248a9870b242a3bfc8d0841b10ee3a0c43187070f6e46748068ecf0b7a4904433821d1a86182c72b90b0a343218c129860b0412219c772865b0b161a327d1c7bd0f6648740c983a9244e21943dc886f053621b414f89030e6a1da48ce8fa30e161c2491b92151dfe468443b841b247e1c2c0c9812122a6094c431860b041240947a190b0a3431ecc3dc886f053621b414f87350ed21c1c3848fa3233a489c432921d0326240c8068ecf234204848a99224a44f48743d987b910de0a6c436829f03261ef44818875088e0ea491388610e6a216c91a88771eb2489c8b15235879648dc692522790b61ef43d9921d032621d422383a90f7221bc14d886d053e240c3db87ab244e203c4128eff1bea218c84d9215205a0f2c38588770ed2390c91988670cba48d2913c7b3243a21d43dc886f05360a7c4819227102a426483c8193088e3fdc43688630242094c10488670fea21dc7bc83cb1efa426c3858d311a721da43b98fcd0d0a0c247b8907d20e2031c85980352619489e6fa88630f7a1ecc90e819310ea111c1d489030f6e1eac9138209042e219c419872d245a45841e583771efa426c87a86751c2238ee431911b216543d63d987b910de37d491382091206085c4198875088e22e40c987ab0f6e1cb491687bd243a0ea48b0838b21ea0f2c84d8f7d1a620a6c436870b07120ddc39a886710c60a7c14c8e3b24563c0c3558df70ed6371c3a587450e923de470890bd245e161c2c485850c22182c8498e57234e377c0638161007e00d48428e0d10be115470491e6a34f026c04a907d200e393a708c3cb1cda41c47d68d5f016205c26fbc3cb10ce218c0c98685245e39b48388fad0162357c83a50f58e5a219c43189030f6e1eac32e8e3b24563c0c76787e710954586433886310ee19748b08e3aa44f04849138df58f6642660908f689baf375c84c4f898cb6197443b8f8910c935b64338d9f8cb61974432904b879621da680c36b067e0e827dfd1d906720cfc7028f1706ce0e9274dcedd07413aa67548772a35346a44314de7a166188c2cd50d385ae434a691c8611ce6438c39b915510de1ee48b653159ae24c52696c85f05320a041428d2ca39f084c03d908e9e8b21847668f451e6d33f6726848719fa3dca754cea9239d44ee7c98e049ed3084c90f8f691fff064c1294f698426440476e921f0f7221bc40a87371206454c7b48fff1f923a0c0c983a107523c4c89d8299053e348c4368d250e461cb429d876b1bce21943078fb900f6423c7b98e9900a6401c42f846f09d600bc74d90131b8a0ddc1be8fbe9bcf3a0c111821b1bce21dc6808866a2a701ec7b48fc91dba440410987b90e6e21bc90f8735211e3dcc95180510326094c74c91531bb53da60c98f690f7221bc88087371206084c90f904b10ea3b741298f131d060d1c89d83a110da1b6469287230a761a3403d876b0b1a162c7b9805310be11bc6cf8dc31e063a6c2758d6d271d3da6880904b243e084c0c987b910de20543db890310ea3b741298f1311ea19d43078347227621941d083a910da3bec10d86d910ee219c3b5872d0e9a1d3c76791b90ae2) (ReplayFast.packedGroup 6 0x441a872c4bb10be3fcc36883a321ca21b28fbd2d5088a085c129510389c64b5410b88672422111477482531d0639d643b84450976217c25f84af068e39d48818ff30e1a46fc8fb83a31e420ebc09f8e5c9dd3087c129529783563802987c87706d20d94987520b8e1a3df2881c855220539d629d88551d9e440c73a876ca6a3219c871903326a2491268ccd191a363f3a7f0cfe121d5413e7ef904f24154bae43a87dd032645c472c902d10ca219c975865b252e4472725c8651c9615647744e4b90ca392c32d85b9252d382639890529c9721946a18ee90b72392c70388650cb64802925cd4925da492a852c8cb21494b5642d8875242214ec96a886d068a12bc25f84bb10be192c90f87311c1221dc3dc883125e23fcc0c983a321cb3cfc8724e098e6238243dc88309c131fcc7049102a63b18648594f2991e21c2438684df10da3dac8168f28a31b3bf41d990b29ceb1c1473a4d138f3621b2908c7312422217429d86d3097e12bc6898fcd25e21c24386886d1c6a1ec432588389c6b3bf471a521190ba14ec36984bf095e4bc49084e8590ce18d474252118f62192c6ac4f398b623ce2689c44310e934867c98d171f9d46b693d8143212623c48594e179fee385a7abc299200d4ad614c829d24e5351e0cd886300f6460a826c19b209941667738862a57b14d442e868ca6e739342438d5510dd47a68f4886c9c131c147014e0d819638026efc8630cae12e48484dc190ce19a46e051a787923af2921c69b24854aa6430873d255139e673c81871f9d48be74d882ca0af3bf41d990569a1718dc685505da4f6417478f50bd8cb244c27adcf5b0bc61a326fbc86301024382829c85b1059479e2d786490d193b9e3058ee6a00b085c763d21d106943b690e8e62a68b4d14876526590ca39f44638d289b3712d42fb4eff846208ac432866f10ed47568ea88629e1f014c42f8e4d1e1e3bfc77585969c47388c7e551d3a05e43aa6acc85b0e6220c28f0c36b10de1cc41a091e11ab20dac43791d306d2051470f8edd1b363934243848b10be218404490e7806a421a6cdc85b1b3616c48734d9b8c9e165c2c9864f105a17a46cd8875203a21bc16a886d24ca1b442b190810aca1a3c7639004a39b0e1c8e651e186d60d040a28edd07324782709c8c5213d4786437873121cf439c89c91e09ed721d41a78f7c9a7f00f40614fef9e2e3fbc69f90a6a523193c70bc7b310694d364378d6f269a385a897c5af0f661a342cd861d10613d2677e90909c47388c88e51f98b6241d290ad2151eb617ac2f485e323f21f7c7a4912f1e92064c83a803510be120c1098ee09e93050c09e885f09060b54436870b1f3e3d2439a885b0ed214a47838193068e1b646c9929110dd44be0c98347225d3d2639a90daa25f494c436912f0e1605dc0b880351e9202d47cf886f03961cd442d8d1b0a521da486d8d930db24a4687f887708724762897d075006a44ba89bd02d07be367c1e58d8f02ed48568fc8447242941c683888669eb7487c7ad4e1185de0bd470852998b5e410a938c7230fe620c27adc5e30bd245847ad886f0a6a49c494c91f90bba17543448861208621d429d852f0a7a01ec93c8f7305de0bd4718859b068e47ec017909b203a44dc6aa914f1c2240b46c088670196034443b8fff032648b494882271ed6391c43c8e1323cd3a7e430807b05a644227b6c86710ee36a47b687c71dd549c629a886122c2209440d91009b0b01ec8324d8190c20354070914f1c0236047b94d5590c235548a782f500ea41927b5c8671d063dac83c8f149eb73d6c94cc53525313d6e8b088750bd617a42f191f9243e1cc47ad885f1ea61ee42438d850b2a14d429d88fd0a5e0d1c938807b22a2434c8fd901d10da0b4c36886931a461b2c3b98e9f20a6219a708d0e31c02219c06a90718fea197478a4f5b8bc617742ea85e91eb61ee443a91610a6a14ec8388f871c223dca697c65d1fe948ae2d8922aa0e341c49154e11a72200d47088d2f017d48ae1a39138a07f442481f8dc110cd384601a8e309f7700f47dd886c9e3b0fbc1fa8f1c9f7700fc01a8fbb1f8933f62418cfc9e731cdc79c4f218ec63c8287ac1ad0336424a8b0c1230a6e2182696c29d1a593c962638f24a6ef4ddc4304cfd99fa21828cbc753232d3f1e3308fc69d3f3a7c42f4e299c5221827a4c0351e914c3603d930ca6374c6c43152fd88724bf2916c43b1df5471e8e38836a0e316c48214f599fb23f3a91ac8751e960d1c0f18f7ca44b05cc0f183ea9e8719749254f49807e00f47a4886c9a87219432d8d42a47f429c46390a49a8716e46e552418e66405a884d10910c149a677e840324d140367fb924b07ba21d271dc60f0d19492e43b822b1d79468677b886e9d93193c781882c9cf705141df825f1e314196430820f20c9378e43b8ebd11ca378a986c8631cae01e49869090a2ab08b46ed4de59bca218269ccd3921c5437e0a2813d1e2e462c1b390dea213083c73951cd871221e2743d3991d0d36ae0298de49b1336246d54f619ae235cc80751b586ee404a8a9c143028e3d4c42f4d3b8ff2381a6f2d08d116a3dca9a7c44b08924d3a6aac861041e35528eac55723a9394e7298860a24f449c70387f11069434e43a90d320393b8643085350ca23b82721c85122693bfe72680530b26157442f4f6990c2))) (q (q (ReplayFast.packedGroup 6 0x456e8e0915b074535de1e790e31aee44ec8664fef9e0e21b2922c867248a3fbc8714d8b8e6e1cc46c5886ea207397478b8fb49c3747bc43c83831c353f3643787311f9948467028d3986ce3d1a683c86124aa423a957c735255d422684488609edb193c7b64d758cc235d29a2c85d268949c64279270a61f238c98751579ec6455a792c8511e49416e82d8d069fdf3fbc43b4f0f8c863c3a74fc2cd1d3d40368068862a243448443151df90b2477a9b9c48326e53d6e2ee8f5a9dcf18d47734e17a42a21d28cbc759232d45ae77e916aa47f48fc43b52fda5fa21d26a3cd4710c53d963918fb909d5364e6c985289c370dec7024e11a4f238447b953458c9e16bc9a252718c9e4d1629d860f26894cbe4328fad265e381273fc0e71aed37fe43682cb1bfe03229a2c6610d1946b6044814322414e262d79388a24b02748924fc79202218c30891d52122217c93d803523f135d60a2813d207221949428d751f9e4c547e3500d827a068c8c150678e6a120c8ce852920ce3e7a8dbc74d0d9e1daa8dcd1b9236e160c9c7529790ce035c0c190cc9f3b3cf43b4534fa69e3e7a837d06f10bd44861079120a17710fc42888769faf01ec1078fd71d4a46a41a3885f21764dca7ebce4d0e6e146c6f250e7a4f633f42c95213a426217a725c4831f893fd68db8f9e9e3b219c10892851c023c748194f138b2e23ac2cd512f8a6a1cd42418528a09b218c107904c9ae74abc416510f9ca2393c6f1518ba66e378c9769219211d4cde6a28d49211d4b469688864a3bf1cc43698fcca6671c247d9533990ce4ce443b52eb8f3641fa7e3cfc71ae23eb299cd21d22694536243861d0b2947a63d88e08a25b21dc6c4912c9bff37fc8f44f6984223da2900c2091ce54abe39b90431bc9395639b8811211a49547424fb590ee3b3c7da52c79fe64bc28f2c1811c0939f67a580ad1cf94cee01a8e592117078c0614dc39d9e3c0c8ce50038e6e453c70a90fe9dbf0f4476f5223805e05740b952f38a2a4bca842c7b91ab13ad675a90852446400a7dac8771f6a353c3f987eb1c053aa63498ea9210a370c701519190ea3a0c8c890e2a5e712cc263851925e54e1601a9385018d40167b98e731e1e219a8f8c73123e1455e10491572009402e81c92ef9fb242ca8fec02f018633e40b95089a00e21e406b92fea20b0e341c790069eaf3b5c1d581911ead3a0e16682d321c54d7676b83a910de3b7470453319e064cc470151bd87120e1c8034f258e6a3c9296ac875095e12e496a84bb237a12fc9ae885b1d06441443b908923f93a0e25784b925aa12ec8de84bf1d0621dc8fe885b2113395c437885f2112458497787372016422a741d35d0446219410f88671cae12e496a886f0976217c8de91fd10b63a0c47884bf095e4cec17c91e5258e458472a533b8876395c25c92d510de12ec42f8053237a47f442d933b26b946f68fe885b26ba3a0c25d885f25aa21bc02984b9097e12bc72b8f63042e232411e88670f6646f425784bf11e24d7442d8f63047e085c464821323fa1ecc433822310ca16e474192af0e463c0c900914d267240128fec65510b612ec42f92d5097212fc2578e5723fa21dc9758ecf266621bc8f2916123bd4cce25791fd10ee12fc72b84b925aa21bc25d885f25d6216c02984470a764cca975d1fd10ee4d7446488670fea4d74464823b088e216c25d885f200a0d1c2e98e5922e2076497551fd8976217c96a886f00a612e472b91fd266e4b544378e570976064c8c551fda6ba08a425d885f25aa21bc02984b9095e395c11d823d23fa085c9ae8223043e48741a3821326ba08ec43388650b72111c74184bb10be23c425f92eb221d3d667ac8866a6bb192c25d885f25aa21bc02984b91cae4d7417c8217266d469e43b83f1234d4d76223812126ba216c6b9912f0976217c96a886f00a6395c25c8de510ce23c42d7853b1a1544be9ae87b310b623c439b882d0bca064c12982090a7644bc433535d8242216c6b984bb10be4b544378053097212fc2578e5703260d1c12982090426219c32d935d10ee1fd4789908d1d8a380c3f58ff49e271cdc7898edd10614d76433865b0b720d1c0c984bb10be4b54437805311e212e425f84af1cae14ec72c918b211a3b147018fb90e0a4d749758e4aa6bb21bc9ae90e7117e3f5c304518b868e462a845cecf10be21bc0299161211535ce25d92d510de23c425c84bf095e395c6b9844710b614ec432885f00a63e742d787b323ce0d1c94b93891b3e45c484d8f7d241620d430c900d235a3bcc9a28e7f0ed54c466a48e871c014a5e3d9886704124a5a7cec86523ba0d1c9958ecf1de621dc90e8f79079649a484d529790b60d1c29d8867252e3e749888ecf24e2380c70d870521c61dac7f986d510da00e47b2531190ee0f2c98c9311265a385c69c52978e6e0bbc17a8fa710623bf47fb91fb252d35ce43292d510de12ec42f836706d6064c1a38fe09ecb21b413082cf1ec94e2629d9388a6bb21bc873935d074e3e6c6b982631fc1439e1b3836b1fc1462e39b885b10be014c21c8f1306ce234c1b58287231604fc8734f139e26343296ad2d510e94a5e433929720654b560c992d4a71321549c452d582424b549088445042e440c1298e830a7639d2881d2d5220648448fb863b088a0d1c398853b11e212fc25790e51e52) (ReplayFast.packedGroup 6 0x64c8ad5315a62a439a94bd0e110c639d443a83b3243e0d1c80e80bb1cea218c43a83b304321ecc8d4885f252e439e32790e6a1c3218c73a821910ea0ecc88b921f00f64384786931b0b6216bc94c834710de4a2e398915aa63704844318e7510ea0ecc10c931b24f601ec78690e12352217c88b921f2516454467e886d1a7a0d1c869909b203a4b6c169931521ce4ab43269324a62b3b7420a931510564c041d54d3d90ea218c03d915110da39d410c83b32352217c67e921f25164c6c93d91170f66439c1a392ad0c9a434c80e886725b60b4c7395117a2c2218c73a88750766086490f91a910be445c29d853500f6438498d91511e1a33f493d886d268249e494c85af1a794a6643a83472356426c98a8ed69a7b21d43d98347255a47ec8c88866a22f14ec4318e75043221d41d991a910be458403d931b22a23afc0b6886d222e0b4c69e93411cea0bc4431821910ea0ecc8b0921f235614d4976908ea3570be41b68414a1cf439c78f4d0b8b5e342a6a0cfad24fd3e6e1cf839b1f3538c60638e311a82393c91f5057846a46f26fad00f1c0139d673a8df510c539d6431821310ea39d431c921f0326415c8d4885f00f646ac09092052636438475f886d210607dc9a08347213647ec80e9299039a0b4c43b88650fea45746e08e330e6e341a94cc863027a49ec75f921f23f64a9c2d792992242415282bc19310c6084c43a8e750c72487c77e83b90776415c9348e431c12398c39b887710de3bec03d8121240a473c96b8f730452089c02891010b5e4a641a385971e1e49ec8d892c30af638848c181711c0a4e64017837706ce380488c90cea203218c1a392c322013bee77e887510c639d472188770c72382443783b90326048429d8863042639d431c921f1df6094c43292851c7616bc1a38eb100f64b0a938c53b1c754b0e431813d2306346c0bb5311a6224b0a73ac8751cea064c3d992710b5e218c4338865041e351c4318145027a219c43291ad10be066c107821b1f9e4cbc73f8ff0a4e30d1c938860f10c6219c1078e750f663f5c98d807b243e19f40908ea523621cd48064fd790c649ec2d7864f2242164c0908fd6a4e339d43d9886324e2219473a8867041e01ec8268d470c9e3bf493d90530b5e04849574fcf90ce193c9348f131f9e06040c3932ea4e339d43d98e750b5e21d44338863041e487c938864f0d1a048477f8ffea4e3219c431927100f6193c73a8d7722c24544436907f041e487c33c819322ee3be443b8d8b1dfa46a498d885f24f64abc9054d8b8c9e14d48b08fa71ae6362c90952719cea1ecc73a85af24e221d4431921f20d61c24436834f203a0eec1dc8f6b1aee39d4433820f1dfa21d4384886d069e23dc433864f268a3e9c71d91e924d221dc3af8eff10de0f240c987d926a20e2c14d9245261235bc1d652719cea16bc73a87b310ea39d49388efd0a760d1c9a288770c9e218c433820f2352217c8ef886f00f63ce498d52719cea16bc43a8347252e49c26bbce750b5e35dc77e8fc91cea218c433820f243e46a442f915300f64c6c93d87b30c9e04842c991b126e5454e431807b1cea4d1443b864f0f66218c7e48d771dfa14ec433820f2352217c78f915310de3ce693d859310c6083c0908ef91e724dcc0b693331bfd35de73a886310ce35dc03d820f0f66193c7d3929120e647a4090873710de35cc96b908f1ca6368c2cb80dd10be37f47c68d1323ad35de43a886300f635da94bc07b10c535de7e4927190ce49c4431820f1cea1ecc90f81210c9e3e9c8768d730e6e49ec74f8f1f1efa0f248065271a4e221da890c65920c5481609082529ceb218c03d8e749cff219c431819b041e487c10d8e7f240939d643a88671cea2194431820f1fe2064c3279121243e219c4318865240a046c092821b1dfa051409e819b041e0d1c1dd932f26ba35dc1bc929724e534c605f9261211e34c48714d7790ca35dc7354e759cea21d277cc863041e487c0908ee8a14b21dc78b90a51df142669a0886c9ceb219c73a9098a3df47bc70d8d052111456e869915aa1c3218c0a283b92635456e84d930122b5403677e83bb1dee4194437509990c60d1c90f812121324544436900d21c24334869500d8326487c431820f0242094c10e900d068e1cdc39a87312546379474f91cf10de014489e81f51dae00bc75f83b91c354386431921f041e064c0908ee904a64264870885f2416218c107921f21c2217c43b9285201a0d1c327916d1d4a3b5c75f931b20ba07d40a292791cba120c6d78fb50962364c7cf4daf9b5e3b2c8ad909aa417218c10785350cfe3a9475f81f524f245b2880cefd07723c5c9ae4e7590c6219c107900d068e487c0c98e750e6e1cd439187310e5a21bc76b91010e1246fc905886d077243dc908510190c6064c90f83471dae3ee4307820f0a7640340908ee9239e094c72981f5250a217c69c8ebf09d60ee42568e5d1f6939d6433921f1cea46fc09088632202433273ac12110c6487c88090e110be39d4237886d0c9e3a948d54e7590c6083c90f81930a76094c10f88772202438442f8e750c1e13ac26684cb21fe218c880921f041e438442f83471d923bf46dc91fb20ba4dcc7e24e75895a12f487f50e190c6083c87090cd8c9e3a9269cc3471dae00fc23790131a7221b289dd36b1f1535de43383d11aed)) (q (ReplayFast.packedGroup 6 0x33c99e534b9fee4d2c419522987420ea491491cca24746f476b5263813a0244931914f23414e3e6f28e7505a60b349688f6905de4682968c86520fa38047c292d121653fbe83582d51fdd3dbe7c28f6f1f01365e42f84b50bee365c9c7504b80f2412a7d2cd9f22e14b1e9638fa4a49748cc6b69170a40b08249024d2fa46a0302715ce2b1efa21dc8168d2e9d0f4a1443a8d9f0cba3df49968e872496448a871d0e326ed3a3e8a88e8f24a541ee264907aa1c701f417a8de4a6ef4ddc871806f1f0d4cde39b914f0ee63854767508b9fee0fc441a51bba37621d27b7c1b1216546ee90f91ba9d2b182c74a5319a05a4c9a892d12510c946ee73a91bb0c22182c4328347263249ec2ab885f006a01e40ba8f6f21163df27b7d1bb263249ec73a88590f660d1c308855710be00d40ba85cb0bae182c4328f6f20d60b4c16a82cd10da4a5c09080791cea192c7d480c71c02078c0eb9337213649a47de8ebd1a62341c8385319824239d48dd88590f660d1c30588650c223dbc2d7864b2632499c72b806f00f201f403d885f269240747be8e2b24d23ef481683d110ee3dc48b48f4510da00f406081d303ba40cc7d090e10e8e396a7a2cf7d07a239d4325907b2682410c7a28ecd26ee4c528b4d1a31ce94d269338e571cea192c98c807b212601e442f807d00de3dbc3d985af10b241ac16a82cd269221b47b8934122d24a5c17790431e8a3b349bb8d4925da219c7a18eeb0b8234ec86352679cea46ec42c87b3068e182c43286110b5e192c8a8886d0daa499c80f80c510be4d048b48e0aa4cf39d48dd861122a221b442c87b3068e46c498c8f6f0b5e192c83582d3252e499c42f934926824e2480253199cea46ec3d983470c1621943088f6f0b5e192c77e85cd260e4c6476f906b05a60b5443b886d252e499c42f9341208638447b8806f05de4ddc7a290709c2339d43258e10a37704848dd8feb1ede1ecc2d78e750c96479c80f930d10be45442ab886d2682410c9c48f731e6e409489753898e6e0be47d351bb9cea46ec9c482d51e7a21b494b929310da3dbc3d985af10b239d4325926710be45a49a49036a71346ec7b788591cea192c29d93891a1621dc4328193245946ee7f58f6f0f6616bc73a864b10ce41ac8f382d305aa0b349868e8310da1b5494b8e731f0e49e469187371c9a21bc9558fa70b26420406382f124f61a5470091bb1b99479e7b788591cea14ec8f392851ffd3fae0908feb1cea37c4949d27b0aae4a4a6f8ce751be221643d983471dfa426c8168d9f2722192c2d7868d05aa21b429d8f5b257a47ec83587dd1ede4a64933885f26824d248218eeb1faa432472b8d811f0d4e463ef85b90b8621948209326a4cf499c03c8f871ee64e449584df19cea37c42ab885f24f636926f8c8671be24a662d78e750c961ecc2c98e4d1ede048416a8f3d059a3a0c43692971d9a3e1c7b8807905de412e9a0885e9be30d1c9834f6fa43e21d473a8f6f1be24bac82592991e7a0b544369297059a0b4c45c87b30b5e216473a864b0b2643cc7268e1f20561e74850885f20fe1a4403c886f24864a443058865068e00d47d490871c02453c09f8e4f1ca242347cd8e5d247e352c7f08e4306ca3e2a948c85f00f216bc73a864b0f66164c7268035210e06d46f38217252137c673a87dd21e63dbe93d855710be0d1c01a824102e143ce975904b25323cf416a886d252e0b4c45c87b30b5e216473a864b0b26166c8798e4d0f364d2483f885f1ede1f046f88dfb1bde01e47b3803f018e3474718907d211a351490c923e9a3b347443252999cea1ecc42c864b25321ecc42c8e751dfa1f743ef92eb1c6a15442e88e0726aa21dc3fa865d2405381e73a86110c96219432d821704123774703904f1f721fec7428dcf106138d69758e750c224b543d985af10b2192c2cd82131faa185c29d868ca407480c1a38fdaa09721d490f904b10da0d3c45c87b30b5e216473a864b1c6a454401e807901da03cc07a93070182217c986860b1efa407443281dd03a60f2c1e79269081e078c43b8f13241e3cbc721886721964d348f24e35a5d6412c436834f1c6a445a975c20910cd483e2ab920ea097487c82592eaa22f39d430892d50f66192c10b8213222e42c443b85b91c562192825ce7510b21ecc1a3864b260e4a6673a861125aa14ec10b82090426479c41a929910cd4bae2d78e750c9622e480f885f0aae3d4c43787b30b2639342cd91a322d2216436a8347260e4bac9869151018a382c432904b10ce08446b9504b84263b92705c5931c9a39d48d1809d0122453c6f288671c1643cc3cd93490fb248dc901904aa5d74c1c3d985af10b2192c305901d1efa21947de81bb081e0f2c43b8e4310ce379472b90931e46449c90192eaa2b71fec74253159a92219c7a191bf90ce192c7be8e2b205a21dc99385c320e14a5e42c86d51a493d0e6cf8f42a3533f64433528b9a4a3dca94cc6192161445e4269134a523216494851b5872a0e5c8da50e18fea19747764f0da3c23c6267ac17702e2378467a4e7590b6218c03d88631cea21d41d982191e3e051478690e10b62445c90f85af068e4a64437887507664a2a870c86300f621d44318e750766438490f8347203a02ec4318e7510ea0ecc10c8f1f028a3c3488b91a910be438494b921f237e0d1c84d93150e6e) (ReplayFast.packedGroup 6 0x446609088651e7e39d48dd935325d6192c9868865068e0ea41d0915f1fe6216c89d812122321fd48f8886f24ba447c83d8d0322863cdc91b902d26b244b42fb523790b639d432587f523e221bc8a1930d024248dc8ab928aa28739d439b82f92285455e42d91569a0739d48dd834710b6192c97591190fea47c4437925d02420ea41d0915f10ca4c349a98ff3207a10741bb8389084e48dc6928d03205e404c8e983b91e1a0fac14080b11ee606bc7c04d0390b6349473a864b0fea47c44379147261a219409090b31f0a498c7f2908d01b2340c84d511fa28e0d1c73a885f1cb244e401a815921224b549798fa9018e49848a78fe520b6423288cc865024221dc916821310ee21941118e7523760d1c1d488771fce217c97593530c96424426090b310ca0f2c1bb930d07423fcc0909119223e3e1488783eb1f5a0edc83e513ba5d646ec1a3885b1cea192c942913b1dba4c349a98fbd244e196c330886710ee422c9878ef726ba398c43783931ad20e241c38de5228e0dac8ec81191dc600bc8448879116a083c0bf90b30b7e432a987c34708264c3c68c8d2102ed489e73a864b25d644ec7de91bb26a64a1442d8865244e219c92f8d691fb2217c99790f7079621dc8058f371cfa054c7d692d306d646827decedd0e6e1044829532fa5d6219473a91bb2276192c9a9922724be3f6442f8d6910ce3b74942834710b64cbc1f58f6f249a3ef40568f36a65f35a473a864b26a60d1c16a82d3059a21b4968934105de0dac79b80b71dc5497e4338865250a0d1c325935d08260da41b2840521d6497c690900b265d489e4328e752376192c9a98edd250a0d1c42d8d9f0cba21dc7608fd910be489c437914d23e1489e76e836d06d620d4913931c9d834d742028ec0a27704848dd8347075244ec33088771fce217c73a864b25d6196c4339353250a216c7c38f370e6e4d2c7be83c9265203e426080ef1ef617da994d2eb2376219c43b8347075239d432593531fce217c79b8737261a3da49c7d21d20a53e1e73a864b23760d1c975913b0cb6219c98683a11fe6216c8358e831a4a08247c3513ba3760d1c1d083a91fe64bac73a88651fb2217c9a9913b10ce4e3c09093289a7f219c98692531a7e47541078d74a65339d4325930d10b646ec79b873724c603140648d0d007a4ca279bce750c964c346f285350e6a120c26085292122083c79b538f9cea4d4c325930d10ca216c83582d5059a3a0c692886d20f64d049c783cb10ee4cdc6f292ff22c2083c6c18d8d1d9d4e3e42d906b1a4a39d49a9864b261a4a1488c938f201602bc7c0513ba3764bac1a383a910ca3f6442f83a11fe64a146cf865d1efa446643b8377071239d49a9864b261a0d1c432922310b641ac16a82d3059a349443692d12682443c177914722c2046405b91191fde05c489d8ee29fb34a148dd83471cea192c89c80351dde3b6c1bb8d7126a621dc859865d1eb2219c45a900b21954bae8dd834710b639d43258efd0fba1f7c983917123f60b54169886d26a64bac0908fd91dba4ae47e6885f26820db476b836b06ce3b8c05a8fdb221a219c741935110ee3fec7da8e150b7a12d48a78fd5242a42329a8c86721ee381420d841726a1443673a935305aa21b481687df10b6192c9ac8d1d221a472c7498fdf1b4e1b5c3678e4710f6134c2678e029fb743dc702902d068e216c1e581e103aa43ac43b8f931ff636a47ed88671fee3a0c8654fcd9dba216c73a864b024240b483591bb068e396401a8fcd1ace05c47458d5b25ea234c711836510de1cc49658d591ba23b4295cc2d510da40b483591bb068e21941e588771f9a217c9a08ed706d63fec6d48f3e9f9b46ec1a3885b00f2396401a8eef03c605c47458367018e3fcc7e64fd990b64bac09091bb068e4c1c77e91fb05aa21b4835917107523d446928fd92476217c9a0910d2572219a886ce750fba1f7c88682d510da4d0442d906b1a4a43dc0909353205a4d646aa8fdf06ee44dc95cc20921c544de73a87df26b2216c8358d250c9604849a982d30fba377489b92b9205e3a5472a87731d4e456c76a4e559caa39d2886c2d510da4d0442d906b1a4a39d40909353068e0f2c0f388771aaa05cc43380b5266e379291dd1bb1cea0d1c1d4885b024245c481687df0fba396401a923b1ad644340b888771ebe05247da8e231b213f6642d8e7523760d1c983906b1dfa0b544368f511a4a0ea4975812126a647ec8b887df0fba21941e58d6b10be4d046aa8f3fa466219a6aad02d0c964d649938f6d096a35547ea4d6ba3760d1c1d4930720d63bf48b8885b00f2396401a8eef03c60df40638fdb10223432975ce7523764d4c1a3930705aa21b477e82d323f645c43ef87dd10b6192c9428fa510ce3a0c9758d6b10ca198443b8f3f10be4d0476b836b082e3ac49a8c20926a13cfe43b83c710ce0d1c72c9139006a05c47458d5b25ea3cfc4698e231db60fdc853886f21961cc49658fd91f463bcc6c38fd49ad7219c94282d510da0d1c1e583cf10ee35ac42f93411dae0dac1b38ee31c0a02c499a4d6b868e396401a8eef03a23b6c6b590caa5d746ec1a393071f4a219c74182d510da41ac77e91fb10b60e847a88d2525d64bfc39b91af22c2438c8258f86a5d70d1c7d292ea9d53447476850b790de42dc062886d20d64b2c83d8ea8a67b)))) (q (q (ReplayFast.packedGroup 6 0x40fc7b78877246a4974027907b265602547f29105256a33d41c1837b205e36348598ecf1a9e40b46ed8d7aa657217c83d885b0c960324062803f0a764cac6cb87471b8548d643787310f724aac91a80c89edf0d1c432922306ee0f2c7b783eb046a4264926503f9cea192c8dd92eb24960d1c1d092fb0752457c986935310ca216c7ec8121267a217c9118ff320d60b54692886d20ae21dc9a0804f24e640fc6ed8e9922ae49e281fd2eb05aa21b442f9341113639d4925907b10ee0b34169864b024221949a9930d207e3cfc816932726b2366a837c85f20f621dc42d864b20de219c8848d8d21663b3c7918f5f1a9d49ce058809524e63d2a81fcf851f0242cc0d7903ea67b0d1c73a8e592272012c01a815921223f9496a80c6a0af0b5443682cd05a60d1c43292231cea4d4c7f3885f2682415c99e4fd9a3760d1c43292231cea4d4c1d483a122be4bac97d8ff32496216c32592851fb2217c8db8f6f10ee1974433900b224a348c436925d007a34fc4378091244a3bdc1d88f1c9a4739d48dd93530c964bac925834707524a144328fd910be0e847f992fb22be488c8db8f6f10ee1974433900b2682013c691811924e639f2691d2eb249621947ec885f1cea4d4c3259285068e488c8db8f6f10ee197479f4f6f868e21949118e7526a60ddc1e583eb1ede493404a9099807a46f484c51b790be4a149258e750c964c349758e4d10b641ac16a82d3059a3494436907b26824cf443b91b70cba0484821859d10ce1edc6919065042236348598ecf26623c8c3b991271ebe20546cc533d809e219473a8389237a0f2c7f28119267a4b42925c19325d639d48dd8347260e0b54436924b22e240b41698efd23f61f7c3ee8e4d10b64d4c7cb8fa510ee19847e6885f2682226c76b836b04fe41bc7fd88671f6a3f0c6a78e831c2a3fdc3a88df49f4b3e5c9758e7523760d1c98382d510da492c1698efd23f645c43ef87dd1f4a04847e6885f26823b5c1b583670832106c771802f016238348de4fa59cea46ec1a393071dba192c72693530b2645c442d92851f4a19dc4338fef1d0621bc76b836b06ce1064771802f016e02c495291bc9f2f39d41a39307249645c43ee81212571492e0c98e75068e4c1c16a886d22e240b4169906b1dfa47ec3ef92eb1c9a216c3258f5126a634949258f97024248ec42f93411136013c9ab88671d063a7c90088771a3a3b3c2de84b51fa9347677688110ee548068dd83a104fa226c09083a9082e10648078f7124014d5e73a91bb26a60d1c1d4930705aa21b48b8902d05a63bf48fd87df0fba192c83793570836106468e91c11e9644743d58ea0a38300bc05892291c1b4a940678e0c9f2f492c73a91bb068e0ea41d0930705aa21b47a89171205a0b4c8358efd23f64bac42d92851f4a198443388771d064d5c20b84191fce217c9a0889b04fa403c7b88e011c2a3e5c8b0811901e202dc3b591c1237a3dec7a58f0302ca371c85a4f979f4a0b4c42d906b05aa21b47a88d25269f4804433524ba3760d1c73a930705aa21b49a983a922e240b43ef87dd25d639344329357249604846b58f3f20df217c43b93271b5212d48378f5ea49721941a38121249546de42f86650cee1dac8db8ecf096a4d3a975c19325d53ea601a8fa91f2e407a975c3471cea192c975913b024244647de930d26a639b476288671e6e379442f9139006a08246ef80bf1d06041a762c8651cea192c9a9930d1f7a04841a385b91dca17dc89c92d510be3a3c79b84c1099221b46ee8f73211a4d040da8ec506ce05dc7868ed29cdb39d48dd864b25d644649a9930d1f7a0484777885f1e6e219c3258edd10b639b476087f51c8647c467d4ec1a3c20d1c43b83cb1d8235a41bf91d29d8321dc1118ec09cdb3b7432593531dde217c7de90b3212247542608e8f1ee621b420993411c860dac1b388771f5a088c7364eef868e396401a815f02a63bbc9698d6926b9446642d8e750c96048497591bb068e0e847f9911926a6463c433938f10ee359489c885f1e6e1cdc8e2925d05f241ec8e387f320be16f46cd51c590b639d4325834710de4d0477b886d081a47126b2d38f10ee463c4338e7523760d1c975911926a6192c98683a11fe60ea442d8121216642446c685bf25aa3a3c4368d651e6e13249a0873705f2417c6d893309acb39d496a8867068e217c72c8035203e35946f08171018e49849798e8325ea3da46f28edb1ae23bdc865886f272e34b48a7538fa31e219c8dd834725d60ea40908fe7271e083c774538f9cea192c090935310be3cdc39b91d51d1e21b49a082f9271d463e73a91bb068e4bac89d911926a60e847f9864b024216e477285f722724b5442f8e8f096a1324436918f10ee4c6491b518fa3760d1c975913b223239d49a98ee52272217c325885b024216e42fb92d51d1e21b49a084c9096a130498683a11fe60ea481e8377071640bc0bb918f1e6e42347b98ec52052380c3fa8ecf0fd6212a8c7ce750b721cdc17c91c7231e1fec7868f771c061dcc6e28ed50c1140a61a3817706ee39d49a98ee52272217c325885b024216e42fb92d51d1e21b49a09147099212d4260930d041e06ec10c8ddd20523c346a18ed31e061fec8e34f0d9f96387c88e5029868e05dc1bb915f079643ac81481db1e1a39ec88782811c02423406880cb19e9) (q (ReplayFast.packedGroup 6 0x21dc21c860b10ca48cc43391bb1cea492c43a887708720d1c30588651d224214325935d06ee3f4492680b522360b341e5932d10b61a0c90e922d2266411c41692ad2622378a842c1931cea492c43a8efd23760d1c8428441203a0b5443682d320d6426c8168829104e182c432935b10ee3b7c2e685d70fbe1f7442d864b25664a84692877322c21a043398ecf2572164c70a83a91ad639347008f6d10be03741089283268142160c98efd1cea492c43a91bb068e487c80e864b0c161f743ef85cd10ca4d6c84d902d1dbe0b4c8428e8320d621dc42d922325f6458408c80b71fde3d2c83a886f02b23a2c76b90031fe6234c8af876b200e3b3c3a88e151c0236547b0936b1f594bee73a864b2376492c3058875068e1f742e6886526b63bf490f909b205a48cc842c87710ce1fd432e90851eda21bc0c98ed6a0cf217c42d853520cd492e43a921f0326492c73a864b23764bec9868fbd1dba4bac726834710b64d4c7778ef724ba014c1b68ed706d60d9c42f8e631dc641ec01f802f1b2e491c43b866102424ce47da9105019a08248475247a4964bec76e91bb1cea192c9758e4d068e491c9a98eef1dee0db442d805306d60d9c76b8ee3007e365c764802f106a37f47fb8e6311a64c347de92a7224604647ec8ee510ce08cc0c080cd211e432c10792ee9fb302547ec4ee59dca350c86f8f0d02ed3f667d690eb079608d468b81f29def3b741a3885b10de3bdc398840b255605c47a58d1525a6359c84d4eef9cea46ec325924b25f63b74975885b10ca3bbc42f81211fb221dc82b836d226a3cfa82bcedd10de3bdc398836906ca4aac7d68f4a9fb321941a383cb1fb2014476b838720ae3dba7ecc86f26823bdc436840b05aa0faa97dc19324964bac72691bb068e216c73a864b07420ea47f992fb22be4c349a98fd919ee0484963925d1136013c0298f47050609f442f907b23aa21dc96a8e0f2606031405f9149007e365c7da8ecf264e0e3c3e2837d220a3bb47f293970132023c9608d11012e3fdc7ef90bf201e16fc7868e01219605dc70c83b71f26440a707c87725d6014c42f889b23760d1c92e885b1cea192c090935324964c3483582d3059a349470781711e9637840638cf9200e023c9608d111c0249e470e900f036a4c4c7fb87eb259d4b5673a91bb068e4b1c92e924b25d6014c42f907b19ee3f6442d864b25aa49c47e38d391ec9383e42d8d2510ee39d4029885f20f6226c3258121261a393401f802f1b2e3ed476791050ee6383c78187eb1dda2054821859520de1a6475a51d5a3760d1c1d491d526d210747be5369a3760d1c97592c7009e39d4325924b07420ea4986805310be216c09091d526d200bc9148fd924ba41ec01f8f65018a025c68892c1011e4e5c72693531b2e09f4141889b1fe63f0485c8e011c3a403c7bb84171a4a0fac0dd918a9ecb216c8dd8e7525aa14ec3848f651a193f0642f930d1f823b9497451d5a3760d1c1d48377258e4bac027812105a60b348ea8427083a10948e0924d2135475642d91bb068e0e847f992c720d6349416682d31fb239d49a983a924964bac8ea80b11e9646d467c8ee5237a219c9cb808f25823444700920107f2378a8ead2eb258e014c42f8e750c960484925930d23760d1c1d483a123aa470c97592c710b646ec1a383a11fe641ac6928e7524ba492c029885f20f63f641d48377207a226c3258cf702424d4c726803f1b2e4d3c74f902f10ce05dc2dc85f71bba3c346e58ed31e061fec3b98dd31d094d3e16982cd261a4d3a8e1d2eb258e014c42f804f1cea192c090924b261a46ec1a383a90742457c97d9273238647568da91d5018d470e8dd834707524b1c9759223237a08d41d0804f10b63fcc8358d25059a0b4c1bb903d0506226c73a864b02423f649a9924b261a47048e1927923a64d3e772934ea3a740bc8e981bb1e314b1e42d8e750c9604849a9924b261a0d1c4378ef70e621ee495592c7017e4b547ee901ca58f216c9258e750c9621bc77b91f123760d1c1d083a919ee048496388770fea219c10887311fe64bac72687b91f6e375471792ab1e9642047ec930d20d60b5416982cd25963494686886d1ce620ec06386910d1e498c75452c790de1cc43dc92ab068e3f9c8da885f23aa4d04747886c99ef3f6473a91bb26a6492c325930d068e0ea41d0915f25d64bec726866110ee40f41bb8fe710be33dc963804f1ef604648de8cf523fa40bc8ea4f7ba3760d1c1d092eb1cea192c726924b26a63f643308877258e0ea47f3885f24ba0a0c027889b261a196c67b8f7b26d200fc01792291b2e023c04b933d1eee4ba470e8fc12172380299ece750c9646ec925834707420ea49868fd90cc221dc7f3885f25d6196c9a98cf726d23934963804f1fe6216c69292e8a6d346d48ea80bea5d30d1c433802f2452033410492789ef739d432580c9018a00fc96a853b0e1213ac2fd85f6a58f0d1c1d48fe710be0e847f9885b10de47c439887b91ea6420495586770d3a46d46c692c699ef0d1c33088771fce217c32d8867250a39d49a9924b0c964c347f992eb10b641ac16a82d3059a3a0c692886d2682226c9a7811901e202dc05791bd1e9646d467b90b30b7e3dec97493689fb339d48dd93532496192c986834707520e848af92eb25f6393442d886524463f64090933d10be) (ReplayFast.packedGroup 6 0x120c7148fd49ceb407c7a4935310c5494e27284e91e7a1a242d890250e1221d4436834724a649ec73a8861257e21bc87d92dd10be09647254e7590ea39d48b584471b3942960b981711a2a357c852523390c604f49195053a04a428c8298efd10b620c48dd886110ea4c041a3928d10be120c8ca8f751dc2466c72b8dbb1efa4bc47f985af0b62218c43a84472592426c1d191e11ad243dc8178e052467427c68d92329efb218c812868d1efa187c81a528d90ea0d1c81290a320a63bf494688631bee090489c528d90ea409485190531dfa4a34436844726c94a3681290a320a61f7c42d8875068e3bf441891bb0326418c437928d088e40747a88f9ca51b00d4980887506ce0dac0c9928d24fe35048ce8e051f9640246b388770872426a946c13f251946663a3875b2331421e1308083210d418e43087330da2122c80b4d25a37634944305301a60221d284bc8611cae020484b5301a60239d443088630d0a1a0c343901f20c609141208215040e219c851921d068e44848ae90d310ee34947f9817102ee00f485e92ab10da427c86d8d1b23b1418e90e930110c639d4430867d0d06418c342930110c6428c73a901f1e3e42f44304f7d9cea218443190bd22423c7a980c875068e21d43428687260209141208f7d1e7a0b54436930721464a827bed3010482090c12286110c16219443a867d0d0a1a0c80e8f7d210a3bf480f803d006a21b442f9307042e082c43088670aae13042418f9921b94c06308860b10ca19f434286830d0e4c0490f90a3203a21d47be91dd081610348dd83b11b664654911885f023a02547c152238326488c43091952236217c01a933b1cb24a347aa801700e200640ac8d951c01477677e90a3243a20b2980c875088e21d430588650cfa1a143439301214746ec851530185aa21b479e90db26021da48ee86d103264acc76e886f10620d9c83c8d5b016e094a983c60b10ca46ec430867d0d0a1a1c1228241260e3cf48c88d251e0e4a5c7f9886f245e34041b385d70bb241043ef8fe120ce21da983c2452376218498390eca10b42140b94f4d8e6e3d343b687071d9e385470082f105da21849249016a32346ec4309297259234927ccc59d0c423e628f8c2f31c014cb67e888749a5f46ec3288860a4bb0ddc1b283a89c27384c78f52f38cba214434650258c9a192473a8860a10b078c060501f90b6407a84bc85f0906425a917c735264648ba80fcefd076646ec87688609d8f1ee424585969b4315ec6d052338b620d1c0bb50bba376218485d87350a6a3b848cd919d09863b3c21c88769b6721d41668db29ab705c40b98d5b1f59492e0a1817aa37704848dd533b868e4cea8ddc1931cea192c8dd924b0c22182c432887524661104763901f10be0d1c842902510de4bcc92e5025a04a121469750859cea492c43a860b10ca46ec1a3923308823b1c7be83d10c224214996901f10be40741d983af23e246442068403081e0ec41e7864b22a2395c97f8e4d0aae424c87a91470b621674312933f244348848f251479cea46ec92586110c162194842932d10ea48cc2208ec7203e217c1a3901d0766102c8f8864b0762103c20691511cae3df41e8919125fe3934697886f0aae43d402791470806488c7489155206534be69785b10aae3d4a697c8751a5e4d4c7dd51f190b6192c43387f523e221bc0c98e9190ea0d1c7be902d1d2236a442d864b1dae3b6492e87c5270641ec7d08e2aa2a321d44328f7d07a24544739908f1a0e21b44338e8720f646fa763ce75249621d49198441068e182c432861110b641ac16a886d1d8e14d439a8d251fde4a84991921b032206549c292f39cea217c2ab92f29d8f39d49258875059a0b4c8dd9233088242141a3860b10ca192c76382112322412c17c836d228e361487192791b56395c7b880ab10be0fd42ab91ab212643d41ee83af1f0a34a4116815d02a647bc7ab504b9cea492c43a861124663b1c16a886d210a182c432885b20960b54436886f0da21cc410882cd05a639d47828f691c0241f47d48e4d1c2a031c42f803f216d3b1e0c98ec710de4cb4433865d0fea39d4925887505aa21b48dd9233088242141a3860b10b6192c76b911b22be395c03d8079016a02ac849885f1e9641d42e185c520f63454767935921363e041d78427215d457e73a924b0c2221d48dd83470c16219491984411d8e21bc88d8ed706da0e848af82d510da4acc17c932d10ce19743fa82cd05a641ac842885b0c96416c821907b0ee642347678e4d00a636247fa50439cea492c308887523760d1c305886524661104763886f22363b5c1b683a122be0b5443692b3228e0be499688670cba1fd416682d320d6216c325872d10564234029804f208649cc34080c70ed600fc7678d892371423643388751cea42347b99255081e3c549ac909aa0b7451c166885f006a014c063908d20b649ca763d32d10ce1fd473a908510b6192c8f85233832648ca9c2c079270948ce73a924b243e182c43292331d8d36ae03c8daaa5e739d442f908520f64cb442d864b25e6419a763d32d210a39d442d864b10ce1fd4763532da37639d4925860b10ea21dc21c834710ca3a447e8932d08160ebc0c98439068e21941d483771e2e43ac7718fad1a2e02c4932532d82424cb29aec439068e4d741bb924ca65b064c73a924b10ea))) (q (q (ReplayFast.packedGroup 5 0x46ec733524b8326492a73cce7910cd41f6432907d1e7542ae20a90ab23e13c7e80f81caa12f218c84b8f1e9a5f34bc91992f29ec74c043464e579cae21dc1e59233042621841038867042a09147b193010d1a4874898927b0bce427c0cf8e331fee18747bc8ec70b2e3c4c4378e4d10be40848c2917d006a421a898c59b0b26187428b921ea35317148d45163a04a01ec8b19130a04341ac81050a790ee429c80a83f11ad946ce8dd88610e6a34bc8d950a39a5e20ca90fcd2f1061425e03d9096a10f421c42f4ec79a5e3b1a7aacd2f1ea94dfe69788389d370d147f987cf1d354aa691990252552216c34652a990ea064c81292a91dfa407c9bf52a9a04a46ec954886f0cf6064c4308347243e428c770848310be00d4732901d1e7a4c8c94b937ca46748cc68a887724a648ac43191bb1e4a2182915cd1510ee215443a92530d124094915885f2376428c69291990edd48ce43a834724a616c4919844126ca4c0443a85b1204a39d268ad30110ea16c48128d151cea3454919887508720d1c92985b126cb4d9443692b31fa148ce3449053237616347704fd190b6349268ac5af10ea10e41a385b11cae3454431901f24563f449b2923310be21b484d8eb12681426e43a8863068e407c84d902d10ca395c98085b1204a387c0a281771c26427c43390830cb637746c74d1590ea10e41a393010b6240949a98d1510ca0f2c9bc932d1dfa407c85991f90162088c7c251f99dfa16bc21c83470b6240948fc8f4b26ba357c92e8fac9a2b21d421c8f4910be00d468a91f91aa2354c97e81491c7d4bf643a85af204a1a2492985b126a63d2442f8d1525fa0b54436834708723f9c76b886f21a60b34169803526fa3fcc72c8d67075244e49808efd228a10248c68d8d1dce16fc433903310c2418c263873310aa1dc477990a4a067219c10f90329e931304969d1bb10c134562d7887508720d1c2d880351cb23f9c8fc8d151dae0ea443792d321a5494e9808f3d0d1216bc2d8902524a63d2401e834b2326218c43a868b088e40749be8efd1fe60a6c747886f024221842459240a1a71a243dc9052a32721d47a4834b1e7a407c8c94f498d1240944368875068e3d24915901f10be434c22090530b1a42ea7a4c5af10da21d41a3870712161c0c9298f3d0d1216c4812886326a61a2c2238d9d1dfa3d246c68f771c3a21dc9bc886520b2219c10f92051c524dc476e93809c3b387472b8efd10ea3b3c99883b11bae21840908217236203147008d091e9a423a6ebc72523394dc6344902520a6428c2c690169c53218443184c11c513b764308edd26e20db443787291bad38a643088630aae) (ReplayFast.packedGroup 4 0x3f4c220919d1d9e3bcc43b90a706fe3bf4433820b234d3bf61bb92851dfa11046cf865b1e863e248b883ef05a60cfc83e51a790ee3bf42208867234e0fc4855914b1fda4882954d301255142ce42d84412466064c84f8863260240949a990b31eaa42446c685930b363f4c8d4886f226249ec8f88e6526fe3d8c7fb8de7250a219c1058e791eb2368497890f926c1427e980844710b64bcc812909f24663d8a84fc193213e458c80f92f3204a08541038d2f10ce196c90f88651cae46ca8b1d025203e4bcc84f91631cce425c75f8d17207238cc4378fb321fa21b27d9c87725e6407c84f8fb320d636727d9c7691f663fcc7df4e33a04a4bcc84f8e3321fa21b48ce86d1232e1da287ed01f21f9399e919902525e6427c9a98e6710de38cc8dd8593202e3a6c4364e67a5e6427c733885f1c2e458c9428e65239246749548347006a050c79d913124963c7c7678ef31a3621dc7588f17214e3e9a697d01f25e6409491991631a5e3d8c4339039040e3afc70b8e6721463bd442f883d10de4674732521fa4663d8c30f921d243d46ee8dd90629c2f385c9695197a376465a8d1d1a325a5405e8dd90169fa73f4c9694f559eaa4b4a719c48b25a5427e39a92d2a4f7145c9695131898e4b4a979c53525a547c628992d29e7712cc9694e67a5a6)) (q (ReplayFast.packedGroup 1 0x468c2ab8827212142ce42f921d2466064c84f8863204a42cc9a98f550b3621bc84f8863103e20a43ef8e6525e64aa479d9233204a3d8c942819326a6) (ReplayFast.packedGroup 0 0x487690e92f310ea414c84f9301204a48cc85988631e92))))))
set_option maxRecDepth 65536 in
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 2427, ReplayFast.get4 done.1 2318] = [0x2100000200000001000021000000000000020001000000020100120002000000, 0x2100000200000002000021000000000000020001000000020100120002000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ ([0x2100000200000001000021000000000000020001000000020100120002000000, 0x2100000200000002000021000000000000020001000000020100120002000000] : List Nat), Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 2427
  · exact hg 2318
end TripleACollective

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[6,40,48], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleACollective.s0 := TripleACollective.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000200000001000021000000000000020001000000020100120002000000 := TripleACollective.collect (Q7.OrbitH7.ext p d) hc 0x2100000200000001000021000000000000020001000000020100120002000000 (by decide)
  refine peel_all [25, 41, 44, 56, 65, 96, 113, 168, 173, 192, 225, 248, 253] 0x2100000200000001000021000000000000020001000000020100120002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[6,40,48], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleACollective.s0 := TripleACollective.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000200000002000021000000000000020001000000020100120002000000 := TripleACollective.collect (Q7.OrbitH7.ext p d) hc 0x2100000200000002000021000000000000020001000000020100120002000000 (by decide)
  refine peel_all [25, 41, 44, 56, 65, 96, 113, 168, 173, 193, 225, 248, 253] 0x2100000200000002000021000000000000020001000000020100120002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1)
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
