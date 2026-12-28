import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1b434865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc05792f0)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1b42682d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdcdb2362)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224446889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c63867)) (.fork (leaf 0xd219c32849) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcf597242)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff3fc)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61dc39833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x129822)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc6b8d3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1378be)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee19c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc758730c)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfe1ec3583b) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfe5f525e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc2782f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd65a5348)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20230440841)) (.fork (leaf 0x15a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b414)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf21d439855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x11b806)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x121e3c272)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc3d802fe)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x72064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdfdb824c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3345688d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11161b268)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21a432829) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd2d9e33a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x11e23445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x106605262)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12a8a4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb355f2bc)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11de34270)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcb58f240)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19222424809)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x130830)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1368bc)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12581a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x19a2744680d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10c611266)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc39837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf3de0258)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbc5712e0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x125643484)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1b432845) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11e88c)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x5a034)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12e82c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21bc2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12689c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f44087d)) (.fork (leaf 0x12e25449883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x110619268)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de39c63867)) (.fork (leaf 0x1d21c434865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x19224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1318b2)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1e61ec39833) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb155b2b4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11be3026e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x120890)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x18620c21803)) (.fork (leaf 0xf61cc2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc037e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x114e22442)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3b4758ab)) (.fork (leaf 0xe21b435865) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d418)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21d432855) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb956b236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a844)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11f88e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf225c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x146685286))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe0dba24c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13583a)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd4da2246)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x15623c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x132834)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcd593242)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde13c1780f)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1025fd3f8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61dc39863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe6dc638a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x11018f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5)) (.fork (leaf 0xfe1dc39837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf5de4258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d80a)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1a432825) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc157b2f4)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5602c)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdd5b3364)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1a22c448889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1348b8)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d21a433865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x122894)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf616c1d81b)) (.fork (leaf 0x13224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e003fe)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe95cb252)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738e3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc8589310)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x12620c09803)) (.fork (leaf 0xf61cc3585b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021c437831) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114621440)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44688b) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c416)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1d439855) (leaf 0x148860))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb8569236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc4d82302)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x79072)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe05b924c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2644a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x111e1c268)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d61b435863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x123896)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15623445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x107607262)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4561234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11ee36270)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043f879) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x101dfc260)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe65c5388)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e27c4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdb5af24a)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ce12422)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf4de2258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x126645274)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda19422825) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc357f23c)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x6604c)) (.fork (leaf 0x1021e43b839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfadee25c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1a625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x110e1a268)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21e434865) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd1d9c336)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7e0dc17827)) (.fork (leaf 0x19226444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105e04262)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xeb5cf252)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb255d2b8)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xca58d240)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x1021f42e83d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x128820)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x115623444)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2b44e88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e41a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12c828)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124e42274)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc6d8623e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f82e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1de1bc3382f) (leaf 0x144858))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12781e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc35863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd5da4246)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x108e0a264)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21a433865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xce595242)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb215422815) (leaf 0x102dfe3fa)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc31833) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc8250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x63e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x118e2a26c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xda1942682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xda1ac32863)) (.fork (leaf 0x14224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbf57723a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xea19431825) (leaf 0x128649276)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1a432845) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc0d7a2f2)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4f01e)) (.fork (leaf 0xfe1dc33857) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdd5b324a)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1a228448889) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x134838)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xd219c32829) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x122814)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18628c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e00260)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61cc31853) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1298a2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac738e3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11a62d26e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc7d8830e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021c43786d) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe2dbe37a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2744a815) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11462126a)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61ac3182b) (leaf 0x141852))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba15426845)) (.fork (leaf 0x19a2744688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x109e0c264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1d439865) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb7d68236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12263d272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4581300)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x73066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdfdb836e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x13a2644a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11161b434)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x123816)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13623445883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x106e06262)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xecdd2254)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11a804)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1308b0)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc31833) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x116e2626c)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12589a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12266)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xf21dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf45e1258)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbcd722e2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x125e44274)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1b432825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x144681286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16625449883) (leaf 0x154878))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x110619430)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21a432849) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c244)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x15226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105603262)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xeadce252)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb1d5c2b6)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11c63126e)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12222408809)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc3a873) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe45c124e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11562326a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1b435865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ae0e264)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1d432855) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb9d6c236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13a8c4)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc658523e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfcdf23e2)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x146685508))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe0dba372)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1d61b43582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1328b4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x139842)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba1540e815)) (.fork (leaf 0x14622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x102dfe260)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xe75c738c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722844c889) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11862926c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdc5b124a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x12223c46889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x85)) (.fork (leaf 0xee1cc33857) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d82a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11d88a)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219422825) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11e80c)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5702e)) (.fork (leaf 0xee19c2b837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12681c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023e440879)) (.fork (leaf 0x340580a012223846010) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10fe18268)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21a432829) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd0d9a244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1422741081d)) (.fork (leaf 0x15224444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x131832)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe9dcc252)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11b62f26e)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x120810)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14620c11803)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021c434851) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe3dc024e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e2226a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd7da8248)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10a60d264)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf15db256)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8d6a236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12363f272)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11f80e)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfc5f13e0)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe05b9370)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2744a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x111e1c436)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61b43584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd45a1246)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x13623c45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10760740c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11f637270)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1341680d)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1025fd260)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61d439833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61cc2d853)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10d613266)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c460881)) (.fork (leaf 0xfe1dc39857) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf55e3258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbdd742e6)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126e46274)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea19422825) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x6704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1a625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x110e1a432)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d21a432849) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd259d338)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde19c17827)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x105e04406)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1388c0)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c71863)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcad8e240)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c698b3)) (.fork (leaf 0xf61d439863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1288a0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13683c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac5586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd9dac248)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xa213c2684b)) (.fork (leaf 0x15a2744680d) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x133836)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39857) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c8a8)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643274)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758723e)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3983b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12f8ae)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2444688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10960b264)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb6d66234)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12163b272)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21a433865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xced96242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xee15c1b817)) (.fork (leaf 0x14624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1035ff260)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39863) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe7dc838e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13783e)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdcdb224a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1a224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x87)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x244a181c47f121908460a8821085e7244c13f844105df10e44a7843285170c6414542538f7a094a174c90b0e5e1adc38042e3929a067a170c82d1056038216dc2ef121d0b6659b8b4c845708ac48542d7889a247a163c9070346253c0ce42c589320bc2081cd650206359a161cc9d06de327a160cd2f1a62219443380e4857b0c6426b42b58b6a240a155cc7119090a66672810119cd0a566c38294852f242c2e88700820b04146c84295820a363a149c3c3121d0a4646b88cf124109d613a8910851f235c39888f4851b16fc2c8428b89ce1352144c5d10ff509e61a38967069109de48384910339099669784451a6109866bd84ed1af904166c581051b19097612e890284bf1afc35e80e084b71ee412d425d8c122664305425984b2240212dc7b701c1068e0d1890684b317ac4cc85e8845308a44854255886a25b421b42538f760382126c2f3121d090e082850e8467135448a422d85460a7406f41eb855a07aa10dc137085d086648a86af042f231c45b421581e61914336863e842308cc4ae822c841f0db41b480e2833b0674483420d922a230c467820484171bb434b8738840b22f448a4201906220cc07041ff87a213720fdc5ef120107e619b833901bd07be2f9890083d70a9c06f41e986660cc406f41e786460c7c06f41e5864e0c9406f41e385f20bfc07141e19b5a36f20a3c14717cd077e0a38be483bb051c5f141db828e2f820ecc14717bd03fe07f8af883af03fc57b41d181fe2bd20e4c0ff15e5071e07f8af0821f043c57541c5821e2ba20e1c10f15cd07060878ae4837f043c571411382262b320dcc113159506660898ac8832f044c563419582262b120c9c00b1579064609d8a6c831704ec5354189827629a20c3c13b14cd05d608a8a4a8243048451d4171824228e2094c129145904fe0948a2a8223287409f8111141d05be09f8a0a82cb17743834161865a037a0adc90f0916054e14382ea80eb01d406f414d81e2166c3d4859082972fe45fd81498512243a0a3cbdb00022f720a2cacf0c922b420a1c199120d04f6040807a827320d441b80e082572434165803705a5046e5218a45022f168c4844113958203cc561410f95be2b84086c9070272194c489410b959e252c568410995f62bf40b5890681ff2bb407f8aee81872abc5568a87128e2a22005c00b153a2aaa005c143018604ec537813514c204ac528812114820434085810f0226045c084800b1b7636e44e8400b8016277a084c10913d9045e08b89f68227044c502410f821e2852085c10b1449043608d8a32818704ec09a8115024204a45418a8514e629b452e8a5f14aa293451d8a2d027a04440868a0d141e28244fe80c313f504f650e813d1431050e09d8135022a2a6454d8a871512050453f8a6d14be292c521893d148905065448a8714e2250c539413f827e27e407689fa827f04344fe413d8c06240a09dca6301f2299209ac1150256293a08ac13502760454088810d143e288450c8a0d141e28244fe80c113f504ee0948a2e826b048451e412b825604a408d8a308257048451f4129944e000c5144121946a03c451b411b82160454511410b821e042c509410f8226043c5014113822e044c4fa4117822e046c6dc8db7139d046e00589dc822f04244f5411582160444508410b821e042c500410f8226043c4f94113822604546db8db51399045600589da822704244f44111821604344ff410b821e042c4f8410f821e04446da8db31395044600589d8821f04244f3410d821627bc086810f1b6236bc4e3410f80162752086c10913c5042e085810d1b6636c44e4410d8016275a085c9e5021323f44f0400b91f2274a004c0091316002a083c0091312002a082c009130e002a081c009130a002a080c00912f2002a003c00912c2002a002c0051262001a07fc005125e001a07cc005125a001a001c0051256001a000c0011252000a079c001124e000a078c001124a000a076c0011246000a072c8ff11f62472071c8fd11f2246a070c8fb11fe246206fc8f911fa245a06ec00b11ee002206dc759000d0366333800681af196c00340d58c76000a069c58b000503462c48002819f15ec00340cd8ab2000a064c5570005031e2aa80028187154c00140c18aa2000a05fc0070a92001205ec0070a8e001205dc0070a8a001205cc0030a86000205bc0030a820002059c0030a7e0002055c0030a7a0002053c0030a760002051c0030a720002050c2990009027e14b8004813b0a54002409b8526001204cc2910009025e1478004812b0984000409384b60002048c1490009023e0a28004810f050c002407f8282001203cc13d000901de09d800480eb0454000407382220002038c10b000101be082800080d702840024069813a0012033c09b0009019604c800480c7025c0024061812a001202fc09300090176047800480b701e4000405980ea0002028c0710001013e0378000809301ac002403980ce001201bc065000900d6031800480670174002402f80b60012016c059000900ae0178000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x334414c838d19bd0a6614c8cec89c713842718ccb071a336a271c29919d1138665a84df9942136e64584d998ee135e63384d598a20f1e61d83938296309a0e8cbf703a107265fa81c883872fcc0e1439197de07020a5c1d907220e4c5f6814b17f90e4e1c98c0a87230e4460c4147977a051a0cbcbbb032d061e5dc8186872b2ed40b841d989a607641ca8bb3078e2f0a1cac39517a1134e5ce84d1970e130e5b884bd96ba12e65a584b5966a071e59081bf82122c320cacab3027d04261c58109038e06fc5698ab1032904260848afe87172a7c1bfca751515046e504811a83c3281c08d419183c206441bf8da2832306446d541e183c20e2c1bf8da0871706446d441038206358c1c58d588207040c6b64399873235841c58d568733040c6b5437586ea357c1c58d5486eb040c6b441df83be0e3467141df853233c20eec1dd071a33820eec29919dd076e0ed838d19b9076e14c8cea83a307440ed814b1809076e1c98c1283a30e4461041c9839207440a58c0283a30e4c60841c98722307a0e1c1c30392052c60041c98726303a0e1c391183907060e081c302962ffa0e1c393181907061c88c1a828f051c0e083c7179507061ca8bd8832f077c0cb83c71791065e1ca8bd6830f07740c383c7178d061e1ca8bd482e3076c0b883c7178905c61ca8bd282df05bc0e8812915ae070a0b7c109160504fe09f81c90382065c56a413f82122c0208dc18706ea046c0b8813f02de0e62259c56f009624021dbc91309f60eda1a9c00106a5046607983d5023e0462257c3bf12150a2e48a831909ce0a2c4ae84da89570a2c48a433d81da0cf2254c0f101020c6c03d44a781e6058c0998118851f03c4146400980120a3a252c281121d128e1b0896d06c505362f186ab029908be3fb899f0ffd08ae485822b12aa08ba24fc91509b6257426a449b89b2245224bc4d11229125626d8914885f10bc489449380021d0a247c84d1225122642a8912820f041c29744878bd62402242c5ed1201120e380890a88ff1bf4485447781f216f2131c00104c5104e209891088d703cc08c43cd82020f32234c0f100f5039e073890081d303a448040eb81d62402077c0ef12010b2e165890c806303b4018419f833e241a164c2c912190a6e002829a8837106c48844118822244220bc4171221105620a89108833106448844318862244a21cc439122510de21b89128337066c4834183830624120bec17d120901b6001806c82f305e4482417f82fe24120c0c18112091196079863e84af001c12b42ed85da243a169c2d312190b46168890c859b0b3448644638d12241222fc10711e10bd617a890e85d70bac487445b9172245222cc8bd1229115e00488f4889322d448a44358e06242a219c6cb121110b645f8914885722ec48a4429916e2452210c4d3122908c6118890a881b03c42c8440b8c22240a204c6ff1215066637d890a83130024299404b80962432094c19903122adc55c80c312062a745508a8d0252101653885e114e5062654e818882f705ec482440385620adc06f44019226141c489813702290ffe480870f0b4207ea1fec3dd01bd0e661cc8a1a83130624552426184c236021fdc2611afd046e08d8a4686eb0dd452b43ef912e22021f6c90d008a012416643d79ab6226c6ae4301989a0c0462743cb97061bac5c24097921a0b2c04b82cc87931dcc15987f6878f2f040c58bbe878b2e445c1895f17090b3e167890c8787203448682a105950efe2ee86fa876f0a1c21c43a7921a0b4c49a82ce874b09cc1a1439f862a0e741a541a18342241a1cdc8c511862482191c911119209cc2094311922209cc273841285e312440aa8466832719b433a80e083171cd4481417583aa074c06f414185e2243a09dc6770cf2038209ac4331225045624c8322822703b42ad410f8f521e94070410b86d60d9c48f40ff989a0c4462740b58ff226ec3fa400b82160e6c07f810f02422b74089818b02ea002c08a813502762af455f8141032629cc5388aaf155a290c52280b50bce24020c9ca4b14be064c5398aaf14aa17dc481419394da296c5358a81152a2a74553417582ea29ec0c980c31521062e0c980c303162a54554800b157d0e6e0848b0682172c6c58c839b1612042c585439b82422b640e281d703730424582412183720e6c0c48aa90242062c54b439b9576062454e8aa4831304845498a91028204a60888a76824304440ba8a7c822306241cd839f024204a41cc8110873f046c524439b86ea29621ccc90f120e286402b8a16872b2f340038bce8727301c0028c08872330543b98c16871b335c1498cd8871724446a883031aa50986130891086ff36740838d9e832336940048da6831705d4540819106ea04d452e417583160dfc08d817486ff0dd452d411b9486291408d80851201042657d8109121619ec57e437d825e069c0d0437984a622d21baca53056a29521acc0f901c50d4e14082b104c50a9600082a504d2098a1a7c6d112110cfe69784491a610cf62e085610ab50cee3648908866f022c07141618652058219ac4d712290cb648a88dd105222d2191c287085d04ae30b80e4813f2434169812b1222106c209809f011e038a189c5f112010c3e220844301c50c3605280a901bd0c2e0f182cc8613224c488827305950c16488830507ae21e2182c879105e)) (q (ReplayFast.packedGroup 6 0x71c5bc44d9828a16ec08d84d88a8f07842a3410383c2040a27cc1e109f10e660f0839889d30784274453d87ae14f229dc3d70a75077631d81dc83bf18ec66281de8cbb0f5c67e465b87ae33fa32cc17b006a060232bc16302ce037a32ac90508fa05ec023804d04b102661b9809901c50dee18a820f04f10dce1b9837b123d194e48682ff00860b42327c6b70b151876557861d155917be63a82c30bdd193648581690c97092c11846478236051458f81be8b9f202c2e787f685fb0bec17e891e8aeb078c13e82f48abb15d42ae81128c8730e44878c5b18ba19061808c41184630b231fcc5718b20c0461184c28c7b078469485fd0a8a13e42748639820a13d414a86388c6f1b5c4d486d482231cbc35a81108a171a9c48442eb85260baa005c1450a1618f458e849d0c6e002a31ec16f001512760d78b0887af33cc1f58cf4828b24445678ad107ae051448443d7824a24120f0c3d712261274483411b8c7a046c25981e08c7b241448681e1009a046a31dccc9198e0eca31ccd9b032118de09481208c6b175c2d6840c8c67245446f88290409122e0af848b08cd045608a89128acb069c2b246318a920e8411742c5921e0a1c162462f8b921614071462d856a16cc1af462b91be20a446040db81b61222313c3a1072d189614383bd06c918862eb85db01c1187e07082e10ca20852309c91511c210aa08bc1170b420d22308c9930909183e2468466851f16b4147460d90ea1122305c303122118261358282891f241c02a8907093204dc0b3814285070a0c13143b38766243212ac03f00610226187825480fb022403e40db81b6123a303c6210c3e2482183c30701c516de485824b0b6d180e69485450b5617f669d8d3d04ca346469145f98e8e124a2fbcd231a6d06f659881bd166517ce489812f088609522f8cb1f06fd13ae23c84eb020d17be63e813f9922329a088c5ad0da9030e08880c3027d17b604185528bd7315c2f4cc2d1881179e59886931665174e4828151086d173643a84288b93020c1b68278835f2cc40d78b32886f241407185530082161a09ac913026a25ac21b45c19a1a348a2dfc50909f610aa2decb5b16c516ee5f4827517d516a621f85a8847308fc11c891e8b731b8c2dc45898dca16222dcc6e9124111a664a8caa80fb01f423445b782d208a22dac889111a24822d7cd271a7512766ad849d1ab916ae2a384e9020a13d40dc829503ad16a621e891e8b4b1b9c07244778dce11da2d1c24f123d167e00080e081b3165c20640d781b2035c36e459588de0bc22c9c5af0819164648085a10e3a121a2c7c06900ca03ba2c6c90d08e2011c165458b89f6142422445898c9e1b722b6c4e70ad9161e482817d1292060a2c2c27106d20d2a2c1c66f0cd603822c0c3d507a6037a1f5c839122a0fac41789128aff0b344b282d08afb1c342bdc6710e0d15e62d386e70aef1b7c4d186da8ae713b4273842a836306c40db820e8ae30f3c488456f822e2402171c90705c606722b6c4ed08510ff61ed83fc8ad7237c489456984ce098a2b2c1230301158e486803f0aa1157e13582628ab7069c0d5820e8ab305440ab81988aaf08ec12284828aab04c423543e987d20f9c06f417982f225440bd4553834e06ac0714551921a09cc23e82ca8a9f0f842a6c4e709b90bbe177891289db13b4488454b8ee21fd22a4c3b31219140e406880b121a24042388047059913ce1618caa89c7244c21f84f3087113866848d2489bf342468f41db99f233340ed44db994632da26cc1711925135e63c8c9289ab31e464644d398a631a2268c14b1879130e6148c3c872b30a46214391872a0e4225ecb89173d12e65c48ba4896b071c5b943c796be2dca1c9cb5f16f106fe0df8b4c82130424594438d961e2ca21c5c10916450dfe5878b2283b30dfc0ec84e319f50dfe1c68d0a83b307640ed84e1199d07660e084df197107060e084db194907060b884d9191d05c60b884d718f505c60b884d518d505c60b883c718a905c60a58393187d052e0a58171038207645f8414b829630aa0b8c28d02e2134c5db428d851a13445d0428d8396130c5c541cb838e12f45ba41c7838e12e45b041c7837e12d45a741bf832a071c59c4195821206fc592413d81e2004c0f2813c821306540848b1080f703c40528081039601ea105c717000e082a130c7b90b2e03c435885af051904460888502827f0444550813f07162ad20cac111032a0dfc551410382060982278c4f104c113e608184f88a8f13c427c45459a5a35022a1cd2b1a8115066968d3e8a7f34ac69f453d9a02345a29dcd011a2914e666181de8a6f326c6584535993232c2299cc9b195d14c664c8cae8a5f31c4643452d9892317a290cc4b18c114760e88c34828f2eac0a34517975a051a289cb811729143e5bf8b948a1b2e045cb400b80162d12285c00b1685140e55081948223140c0888a788a0729d454741919b2a06420ebcd93032107166ca8d988373364c6cc412182422cb20b7c1211655002e090800b165d04a60b78b128243140c0dc81d7038a04a40908ada8a0705bc58b44ff82de2c520c8cd97032104166c4810484c335e413044f99aee09821fdcd7507f513d66b983fa8207353c08144f19a9a040a1cccd4b073113a66a4839886eb35141ba438d89c633da0efccd503bd077666981dc8533) (ReplayFast.packedGroup 6 0x106e273841a8e6b09cc16942d580860b52398c4d509b50d8e1b1893f06c91cae091817e832b10144818a9d0c3a065231dc63b080b101448142bd8a020af2394c10f045d1c963048c448e4325fc19a471f8d521aac07046d39216142c369471b8bc20ef437c442f92260fa4143842e8d071a0c10780e3061e0a6a38bc187171a2e8a389c31701bd1c461ad897306b910b621684488e1717bc14c4709823e104a033c34300ce0d2a0c3c629030d0e463148390832f18a40cb45178c52145a0a3c629028d134631484d08e0b23843528448885b26b4216470381c6083c13683488e03141c045835e80f301e403b81808bdb07440f08d051a190d1e1a5834704da17b2272c4e5020d16de48585270b6d1bfe09b843a8dfb0d94030835a8df713ec28484588df30e7418a83968d63311c3214217922a1e9c10b464d8b861c3c38345bd97220b6c1e585bc8b6f242c32689410b6d1a6e598869b16650c1e69c8d0509bd000e6978d3110ce000a07fcc4d189e03fc1834125824a24222c6c5490b19023e047841a8d5f1dc437c43b98d5e1ac407043ad87720eb2232c65108c918ae352862a8437086c48946f98bb61b32229c4a108a6220210dc49904351bce18e84488de313b4273845886070c0c4884629976209145d7412182422c7c593462398ca0c7463140039a5e000c69844a18942243a2ecc9090d5a231c2d081250e1e10ca27ec6230c520392256c4ed095a11620c1c02d0305086e48984fd043517562ea85d901c11bbe0d681a9123d10c644189a710f100e6489811509320a1c4bd8430805f00bc01c819a8ddb05d4364846a8d03043c340445791ca115a374c5df04a61fd22bdc72f0b8615ea373c13b0e5e1b8e2e187068acf02140f7433d81560cf20ddc567090906ce0d981bb041d1b363d9881f0fe90cf60c9833c89470a4c40f820f0945196e02883a48a271cbc0cc450d8a2614345c18b8516f6257c5b7449f8d92139c24f453d8ee221ea29dc915085226c421641df83be14f20e1c1df0a75061e0c381c282df05bc59f412182422d0229ec65b0a79074632d8d12839307242dd81d1186d1a860e48c328c13072461841dd998207722f0c0af0d99128625089068bbf178448142458bbe242439282451201177e4828721121115962ef8902863f0abc18f860887db13b41f643e78aca241209ec00d027902e605c86a0864b0f9c19243e5854e0f9414245938f6a164a001c45100050d4e1ed831704d60d4a114c229121513ae1d784ea8dc31aa4322866b08c915fe2bf890c871b13fc1c646df901617143fd4625862a189236ec7710ede038236dc8dd08591b66463842a8daf1ab421446d3922a149c21046d18c8a10ca367ccbf03b9086648a8837043100c602a80308c2724543d088c70d4a184a345c7a10d151b3605880de8d1704e446386a50d151b2e29485b081df1a8407040e781de250407346c987be0f8406f433b92120cec21946a18166029c350861e87af0f5c29d46c7832a06fc16c81af1639015e02b89068cbb329c14cc65d19760a62362c2a112191b0e39787068d831524405834104e62432359c6b50d66038235fc72f12051af620489af08fd1ae613282c11225136e26d81da8d4f242c3b787710d3a0384359847e8d3b1dbc09d46999a463414686449b922a10844ba849a8d2f1034070876f0fe9175e2eb8a730c750f162e585970d460f1219dc9a9067516a62d480f701fa0c3a04ec09d01c51a565b783cb16ee2e321bec37d120d16c63ff899b0fe910363d887b501c10f163da85b108190c961928267053a0a0a16dcb93078a2dbc5bb4229846225041144141921e05044b482da8d271e9c340c80b0fed0b5e6978d31067e0b5a324c905047605f2166c90d059e258c1664445921a11b418543a58a92202c1d2890c824b0494324890480071114227891301c6219400143ad875a247a1f6c8c70d01025e04b83ed01c51a462a487fa8d1f196c688468d92c60d1a138c2710d0d1a2e47088c08d130d844b4835e8d0f0d2c49d83448d0709c407146818d0209cc488468187620d2a33fc72f0da915be38785a1090d0216042856e8cfb1adc46f88c08cf71ab4484430b921a0a84185442f826610ba001c00301c919ce3a984928cc724341d8858c8a970ec4331425f8fea152c3b7825e8cdf04cc2b546698e1a1c4c0be441d8246110c20e4125824a24422f2c5e504a5175e2f089028b27175c2c9466791be1122031c0e900c603aa313c315015a0ef4313412b8c2a04aa332c2731221198e486827308da0b2a330c90d04da0b4a142c317050a15a2050c0a101c5015e02b890e8b8f24042e381fa82bb00fc0ae817a8c772a740614603868225cc1a145ab920e04bc0d3819e83c324440f086028253051458f8907120a2c2c0d78129164e2cea29cc1e10b5513c60f084f087af18ec29c41db87ae18ec0ed437583c20dd20ecc14507ae18ec08d85bb03b2349214cc63b053113fe0a284fe872316ec1c8414b828a16ec08d814b1885070e2dd81c2839316ec0e4451d8b7614720b7c14502dd197e0a281288213046c0a28108824305140904171823616ec0a281711919134608d81450b76134225ac145023612d20e5c1450236072a1c5c11b028a0e2a146c14502360a320dfc145023606fa0cac14502360652061c1450236030a0e3c1450236))) (q (q (ReplayFast.packedGroup 6 0x13d21bac64912090abe157826281cb2d8c34a40db921e30e4180879481af122406d80d701c906465b78374820b04140c8475d8e1e1d7233ec2010cf91f361e584b88b73065c0e4434f8b720d3a0eecca703b91f2e3508c448ef732a40ee41d787260d920dcc1b903ad1dde34a818689fb2abc27e8aac8ddb030c1bf46e598b61d92325c90b02a2192a2c4c69f0c990dd64848b5907961dda081cd0f1a4634f42748103020a06443bd83751a6e34e41328d0309bd10be64b8caa868f0ec41a340138026003c217457b802e004c37645178e2a15ea051c0a30b11072628b81c8828f051c0e4451d8a2e14720e2c1470a39041608281c4837304140dc452f8dca14ba3e3c6e519051d963728c8082df05bc3b2412182421d920cbcba9032d1d8e59e87628a13142447489128e731ce4486471b853e1c6a390c7211229144e289890a893f127c48a409d813a242a1dfc3bf12151f1604e890a859b0b3448642bd857a245219ec0a306791ea61e7815508de183a2eac5d51215166e3d4859a839f0f840e745bb8b2e16ea229c30308a50c7e1e9831e8f331e64488467f8ca219fa11bc2371a6119fe2d9867e8ebf1d7c697463990ba34c219cc3d7195618e20fcc33903f11f0e34f870683f307e436481ce8f832e3425c456f8ade24023b3c81f0ff51b5e36484208d8f139c24d45398a7e14e216cc2d907250a5640585c50d8d06062748294827f04fc0ee417f830224cc0bf462d848a161a094c1290ec517ae62c87668bab170c397809c8b970fac1e886d682b3241411d81590e990d961e58b8c809301241b243fb850e17aa12ec3650c5a0a4c12e429582060dd408283fb038a0a540c845898166172a080c1010ddd144e34f85128aab053c2aa45138baa144a2bcc5790b1203923dfc8e911be1ee648a832b092d0d666978d310582114422783588b3f167c2f04391808a1d0a0a2ca8712022c2c4828903153a18740a242dd85ba0e420e7c14f039d1ede48a81cd0a52125a3d7c29903a218f631e8d051a190efe39783be848306a412047a383a2349a3cfc04d090d1c8636487208f37073415e4799882e25fc20844d3984a24344878c390602134a3cbc907163e06bc0e54787961624144838b1f035e1e1a3cacc410f111e4e35f8565015a06623a3c905008e1d1a3c8c0fb0b511e3e482847d02b91e365d38196813b1a7c387848280931bf4024809c8f172cec3b1466185f219822cdc59b0d451e2662b87668c93011c324478786fe0b623c2c05f00d61a22340c0471219172e2e586808d471a8c31a429b85f20a6a35ac6b5051d1d7e3af8d308f070b645b2478185b20f1a3bfc20f066d1df61ba877b87f60a523bccc2f18811dde1e384b28eeb315c3b38c7c8b3316643b34361852223020aec15d12090cde1b2836104f60cda0c3cba3030d1db616c8b6516ed1dae1b286fd01411da6486804505fe0b3a25aca871202240c54e861d096918e6367853f0d1e349c69d84e90c710e461c8890c84c70a0413145eb8dfa078a2d7c5eb0ecd0e46169893705a10a3614683908a7316bc29c475f889e1144071474f98fe32441618ca6848309040be41cf839e1552315c8c70c551d06285857d12111cee1808c2289a7130c26946d7922a231c36b46eb97061bac5c24723921619c4356847e8e331b7434945f98e9e17e22bdc6b70af5031606282ca8bd730e4487890d184a0c042f5463f873218e22cccc39121e30bc620863e851f166414746c78dba207c40040f981f20392314c8730851188e3af81fa8bdb1c8c38c8920846308c448544d189a2134a11bc85d10c62482118c237048e08c22ddc6a3051d13d616184da860f34646918306880b13d414a41db8f3a207c36f41c18e8217b20a2c73b080a1b1a08dc623080a1cec31481db0b76046c0a281c1196d07863a081e08c7b1d0431e46478e76101432345398e8214e20ecc6230e76101431481d889a7188c269414b8e761014314814a8a5f188c29742ab8c460aaa084c405021105c631184050e7618a40b844d1880a1cec26844b5880a1cec25a41cb880a1cec0e5438b880a0e2a146c4050e760a320dfc4050e7606fa061c40501850b6639d82d8838f1cec20281c680171cec0058b5516d91366311873b080a18a426c41058e82041214ac74105291d9e3118c6c8ecb1cec5a947638e762d42372c62318dd169637285a48ec317443fb475f87660b2a235c11f08d51d762e887068c731d0427c86388eb70c643794759841e18b23abc73b080a0e2c16c849d037d0a1605280a912221604481821d0aca0a144848745120a047c2538906850b0294054830d121a24442c0890f045a0a123aac04b02251d461e384b98972061a3a6c905008e1d223a5c30310f50d76149881f06b91d26482811f0e8f11f40bd4349863a1e9c1a447458e5e0f0634f857c83130f040c44743921a11f416446d9922a1e9c36c47418e82244c6c188e91b091d066c185091b090b6e5be82da836724544148458836306c40d9810a8e7f139c48a84ed0ada2714215473d82ae241a2aac11f0aa91cee5a3850b16911c8648a84e70642108224bc9150e42125a166c04505fe0b3239cc2730d92009416547378d1e349a25ec9150a0212aa16ac3b105a912ce25e8390888b243407180430889106e488827308350136259804d120901ee046831b00f5) (ReplayFast.packedGroup 6 0xcb63388907120a1cf4237817f0082083c43a88770cf219dc19689030ce224142ee872f0aad0cb613b862f04e21a1c1da83ab086e1a04120817902fa152c20381ad065a10341298915121e156424a87850486146c48f455989de1f72196c631120509de27684e70ab101061968671120e242402086ad120a1cf43248907035609dc0c585570bba240a13bc277121d010633889050082152c48389090bbe1cf432486d31205177e48a84e70632177a369c671120a17743978556865b241c029890e82ff241409181a702fd096e48a825b06591af61a586870a920e743b0890082df05bc59881210cbe2c2c58489591665060e0c1890485070a74141406b80d6241a0dec72f03791a9e3e68908852b1e7414a41c78d6e1b9a0dfc1bf038d00c600880308403029c10046358f4e20122c6c1bf0b19177e352869f0da5162624c86fe88ff1f54485411d801e047221ac7cf12150bc615082f082830504487410382060602214c72f0b110fee48a8459138210a20ccc19912150cce19981d5014a01f21dcc7bd0c690e3e486839d0ac50e1e36d89148033007400c81b4803f008c00f81b48703242c356870f08690d86486829f121d0026410889900110b7618183e881a7083c1b1407587360d82015c095005601d2049c901012624143f583870ee6177c069890b12121c3c3538597121a121c026855112210a0e13382dd0ad105e60bc890481a724041c780b1015e243406982830dba03cc40b890e81a7243c48680d30dba03cc2f0826706510a0e2cb890881a7240c3f886a3121103461c089148127177c3b8876f0126242c33880d081271fc404980d31206243c486838f0ee6242435186dd01e602e42f0828312250bd6485867108fd034e3b787710bbe0bd405880af01a6160448840d3815e02c406987f10772237c48943b987d61dbc3b889110d9211241dc890885eb242c338847f12110abe48783fb050e0bd2069c91501a6242c05880af0d922442069c76f0ee2177c33880d308fe2422069c9030e5e19c4056890312021dbc3b886e30e3e2422049c5df0126242c3b8876f0ce211fc48440d192161af435987150f262402049c0930bc203cc05689010fe2177c36e80d101a60364484424d921e093449c82f4812702bc058838f070e024c05689010b422422049c2af000202143f883eb01260d0c3b889110d9215b43938914855f243c4868267055d1c9e1dc89088507099c141445f8e4e117a39ac90f0ee60bc448647239a6e35bc31f45c387b216522d4c1551209168e029819c81eb16a43c880f5061d122e1e7852b0566122a204c3a101020d0a0c1c55301c6060c0ce42d18b86242a10dc2f905a20b243b982a306060fa410d406b85c6068402985a280c301ac03081f4806706840198142833310244d5819887d3206443e432b921a11b439a427d922a0cac3db421b92260fa413e821a8723243417f83908c6b1aec31a4205922a1a9446f8204813f027c48285271216240c2ee89090e1a1c8a331c9130fde038a2c6c1c7030d027e04f890887931e9c36f43478ab60d1a04fc09f121a09cc488409f8792152448784c70962260c331809f121e0f242c6409f9202202c033890d08e2027a331c2a1121916362c686c48793240c29383c90f76242c35687bd02760efa1e4c52712161ab429288250fee209c412890f0792198a413c90110ee1f3a412c527121617744814823922211bc384c70912211e7e4868343059602143cf430780ce027a0c0cd191a1e348c1838d3d0301206e4b782ec9033270c43d481781be204e133822d04c51ebe3b28c95195614c436781df18fa24446488ca70f5d1ca636e87288423242c11d82109023037c11680318cae00c2346c68d068917c627f8907163e2c9c2f845bd96c62df42de480f9202168440581fa8ecf17143b3434d84e60d32403c3bd06cb0a1c37e41c78c7613fc593878b16ca071c1b289088483090448247cd83961f3211bc2371a5d05fe0bf89048ab324541298428837b1a7c3a28559120906d65988b33120e06f40da4667922a1adc33343818d6e11221a0c345063a0d141a086c107021fda2a5c4610a95201618e83690d0d1ffe10786868a97152c486472b920a083c2ad872a891711bc24547f38bba1f0a3f7c30f04fa10e23f6c07f00ee1e62047c08f0825080610084648fbf062c3ef47e78fce240a3e1c72f0f851f9e48485dd0e891f962ee874486530ca415747e3855614c22d1c12d01c5091e12385a28a0b24543568216831314140c447d1922a1ab446387d08dff141c14386fe8dc71c5437147e182d214ac23341b5836a038a19ccc2d0d62311c3b28521192a14bc29b83388af70cb4489411d823a049c2bd41f783ee0bf217bc0e303c6014c17b45f79226346c13285f68da31aa436847df821a050a2f8c5f1093a1e2a2aec55d01c11f7627b891e81fb03f403647db89ee06223ecc08d0d1111fe386871f08fd0bc623882f08be30e342f887628027244c27d80128faf244c0978443026918e631c8d2e8283014c17f8140872f0ef41cb47d58d5a1c3421a41d796b22d8c0eb89088fa310ac4e28428886b11fc4ce84348f9f1c3c2e8847e8f2b2e340cb469587d621e233fc8e70cfd170e2e187c48367245435b88df0365192600d8019003a10da27acc5b0a5d12d625a848989660f2c484417182e2)) (q (ReplayFast.packedGroup 6 0x316486827305a60cac16e4005844e0874002891509ce126a002c005121d02a627684e707f500164848005120201bc48285650e8901be48683b1008e1542002c9090a2e02a4486806f073a02b413989070e1e00141118565040e241423e876907ce0344042837a80df2434139870f000a159403784290ce21a74482859708fa0314068406b836201aa043c2610db901be054890d04e601bc483870f0d5a001411382230aca081c0b98565121a01d4139882907d20a9433c8677120a09dc129847d0ed208bc1f380c5041e021c06841739226145c337890508fa060a043c0850d8101d6236849108cd01be181870f000a02a411182130aca243413980c501a202142cb807505fe09ac043806f057e06cc1ce82cb02e6145c48241b389ce13b417f870f0d5a19bc0d9886b0616244a15fc0a9121a09cc3878565041e0d043b781c680df09ac1118213034201bc2b280050e1e0c0c054890d04e601d417f80c501a2165c04282070a2e24142c382bf0c0613b4273866f038e06cc00089130bc215ba144c7b30ecd0a0e379820f0d19021e0438077034109ae48682730606088c109826b00fe105a135c90d04d60c0c188426b8aca00143878303121a09cc03a80c501a2165c17f83030646081c483870f0d5a088c10e85650a2e19bc0e381b3120a21ac1968001122609ac00486fb01ad01d616983b300e903460ad862280ff024403f81a0818b24341d880c480eb2434167804d074e1212002c0050a2e2412002c909120e01d405482cd10521ab437880050606088c1098565121a09cc068828304e61ab41d9839d051219343008263063a0ba2141c2d305f20c7c2b4806705060b7c19440d1800a01d405482cd10521ab4378890d04e60344181870881a3178448682730d5a1bc438785650cde19e433b828904a6152406885630c06014434843298aa6067218fc3310de50b3603a80050606243416689090d5a10a4135c0a904e6244c18182230aca081c338886b0ade1bc405880af063e15b203ac07504d60c5c1314075843a241c00480750a12088c109832909320df446f88e1000a0c0c05482230aca081c14382ef0a2e035c20389090e1e1f0c0c1890c8653237c48941838ed215ba06bc65902f6083c01280df00b60164344407580ea1782004c11f094e15aa002c33b0012001406b8906824f10a448440d7843a01d42f0811f015a089c2ca84a71226024c1f440059212241c33886f70dea002419d86150c2e02a4111821d0426081c03a85e10aaa047c2358685024e043448988df105215e406b86f1000a12840c1890d06da0bc6139839e80eb09ac1944009867602a411382230aca081c2c98913121a167c37b82f1121219e433b82531052002430d86190aca0a2440a8075112e220c252869c8b3f1594484870f0f850a2633c867704a60a2411785fb01b21a722c9c90d08fa09cc3b485170ade242438787c28adf11f433c86f70cee241c12983e70616129409c430b920e126433c867704a609cc13b830b094a1a72185c6cd0fea1fdc1498549050e193c388830b00ba180a252c5bb12110cee28b8904854b19c441485e7110a11b4250846683f3165c2c940a992061b6c10e86e70ade02c405489070aaa178448381f9121a129415240a98ade089c36d80a9120208742b289090e1e0cec28487bf0f72244c2ec866f115a1a1433c86770d6a167a19dc0a912021b9c11389090e1e1684111821d040e1c5408f846b021a0444486868512261c9c24d84ed0676202c32a47158db615bc05780b10e291c9e38781c70f5a18aa342c4a7120d195612c86850ca91c564868691121d15be05485651212031e480880b0e1e15bc3e1859b018e1bfe33b87288dcf242434f89050152240448486710e5e1d72368c6d112111b6e2b280a9122a240436d89050bb2202c1118207121a11f40bd804d0ade242236dc9030152240428b8914815302a448489150f4e1f4414289128153240c05480a5121a1b6c2b2874512111b6e48781590d210bc648382f10ce22412089c77102251b4e58f890712022a1c30e87568d87139c3174347921a09cc1c8417d868e05f211fc23f0469199627686650c050e161c28549045d0ce663a82c306711ade483855b03411a4636480df03d209a6134826283ff13ec0ff4681824a19143a341a38d82121201ec0a9007a00c20d0c907034224e40d145e78ce20fa207cc5e701f206d2337c6b70d8513760ba84dc8a7b1eec3de8253032614f2318c51f0fb5183604286028bbf1ecc0f740e5839a24245ac80e4820f08fc083457583a611aa2b6c70901bd152e5b783cb0ea1125615487e0876b17744814185834e048c0c243ab89da12c422c43878c7617c4585864703ad022648983cf01110cb637b83fa861715d407142e9873a1a420f7c8dd070e26b42244179821a04dc36a415b83de03a6026890c8083243415685628043008434f8908804319c44828021120e0cb418e8319122a183418d83170076037c33788750a12243c333803880430cb418a887506320c7418d8317008219c448389050e7a11bc0bf88770756240c2ee822f0fea243c0748021061503a62ee890508de24542b6890702fe083c07180830d8203a4482846f121e0a4c48a815b048a08ec174415b82f2047c06f8403004e056c333891281d303a4122823b05d10eae18e86311205) (q (ReplayFast.packedGroup 6 0x1b74487890d01e60c9406f41a796f62e42012c0250ff61ed436e41a587760d9c1b140f98d3603e2069c31501a5068e002891082f7202c0b9c5a10be9057638781c7028b165c1dc41278362168a08fc0b510161dc408787fa8223083c136829a81af1e9c40587fa81a3142408681f3022102a61408568812b04b40d381a0810f014c0d581a480b707bc48a405990ea10a2028c3c502761d72026c3eb08aa1d2a014c4a10065009e02b84a1028500963fc89bf0fed002640f81f90d2d00162b280050012009448a83df12fe0f842f0830d1202240c40f890d1212009c481847d0e8a2412013c0270ee600a418c865b0ff1009e2b280050012009448a83df07c20c342f089031202076c40f8027121a0f44489804d07660ba43da87f90dba19fc10e8025000a24544bf822705790136486827312fe1ce402d80510685009e0028025122a0f7c1f085e1061a240c480800903b6159440f802706321ec402683b30ff21dc4359404d921a09cc4bf834300a21b24076871f1211009e2b2881f0fea1dbc3b8871f12110096004800507d6159401280a500b602bc028890112061ecc40f87fb074a19ec0544025800a0094058858112261b2400483eb0bbe2422012c90300121ecc0028565103e1b343fd85490d5e097c01280f307aa0f8412d8912804b001400487b30ee6013448683eb04460c3406f8901004e0094139856305962414338805908a61f7c48486e1010d01361ef83d30af50026004869f12110026004804d0cf219dc0588005015e1b2448a858112260fac129866680f31424256404d8012240c0568127120100264818005044e088c10e8207001224541ef897f07c20c34480890d009a0014004891507be0f841868565018e2422026c31904e613ac19a872f09de13dc02c890512121c3c48380450d1a0d2c04283b307520964377804d0b0d016633886e28013088c002800912260a144808517120a0f541f58565040e243423e80590ee600a43498173008a241a02cc9070012244c1038223000a0a144808517121e0a1c2b2849900b201e40048913040e001414289010a2e175c27f812100162a1c30e8a9d0be22da42868c25028a2d9416d851d121a2c2c48283d11ade0f3c6a182651a3632cc644815d070e24245ac85d9032e1bac3cb8d050c1212e419c40798b0203c434e842912110166486890507d61a4c02281730b02009c2b182eb07661fe2014c0950052037a004c223040e0024052890f121a016448485650e890166482874d045a01ba004c2c316b2175c27f812116ce242448085f10b7a2c7c483861d150e002c2868cb3191200141f5890d184a147400483dd07c2350c6b78505121e30e463a83010a5a0aac02c8517120101664828b0b0f0e06bc0eb81970c12311462d87af01b630b454e86a68013175c27f812100162d645b3850d121217c42de8c250a3a24341618cb3191200141f582270446084c1038a9d0da6075c0cb860900120f6c1ef8d430a0a243c61c8c750602311429682ab18b614c43b28c9519561b3c682807880132434139890912021c3c0028223040e03444bf84cb097e243c004890d120e088c10385170089002634482b500b21b2407680090f4e2294129834b0d1a0ecc04284330da2049432a890480132404387856501b2035c480870f10161a4c36f83ff0d3a002206bc34b0d1a1af41d982e9010a1a7400485c681a300141f589090a0a0b0c63a8c2516b2175c27f812116ce17c42de86d303ae065c304800b0a1a14744868cb31912089c1118213040e0344103890d000a0fac4848505058631d46b78c2516b2175c27f812116ce24042f885bd0da6075c0cb86090016143428e8b1f120e18745438cb31912088c1e7897d08c2117468c80d70a2e240206bc90516160f9c0d786a7185a1ac462387650a423254155853719561b3c0ef8d050d1e349c2a2890f0282036c2f782991a1a348c2fe863f1a6e34bc1fb83f30f1e035c1fe850900a20a0a068cd43121e30e41808c450a5a316c15587650a62325465586cf1a0a01e2022c90508fa011203cc90f121a0fac48485051ade24046128b1f0e1e18745438b59196632242b283d70d1e078403c8d0d06da0da414c81b50bde036c61686a70a2e2c2a03cc3eb023e34640b9822d0a7209cc4808d2f1a620fdc1f883f310ca219c03c812b02f603440268085034505ce02d805900a21a34378890f0a121a2208fc423083e10942138143004e160402d805906bd01e64808d2f1a620fcc432886702560344042859d0c061ae41d981ba808b0b3448240098c020592002c903000a24242b28744800b0a944868005121e05cc41487730aca0a7c111821d040e241423e81ff0e920564235804505760ae44808079041e2424349811f08fa1ab4191890700121bc422c8319069507fe486890508fa0a94002890f02e620a43b98565053e1b3414e8223040e08b4186805b00b20144480869304e62424356890707ce0afc1a086890a121bc20b9c0050ee60a94486890f053e088c10e8213040e244c142890102e619c4214890882e724140b9847d045a016c02c89090852241c0ff86770cf20f9c25186e8859b0f9c15fc55b041e01142c342a5843a089c48a831909ce1082135c6c7122907fe48381ab0b0e00b416341b389ce07fa002c0051205060e236860e82e724142358133120d) (ReplayFast.packedGroup 6 0xf1e0ab83c6879309cc273834a878f054421a40d5810a13b439f843301aa094a1a1c27309ce0d0a163c90702a2156c16343838ed20e0c1c843af8f4e2302194c6e50c820ca21a2c34b0d0e0d14480808507661c3c24343a7920a11bc0bf43898ee60a4c1c487f487071dcc2a483830fed0e7e0d38b5b0b790c46616831082e71c3c0b9439b87b201d2070c0e10276119211fc515047d0e4e6178394822f083c08b416d855a05b40c1438f87620b3a1c6c4e709b90e1e18d8712870314943fa437f8a920e743fe437d9132115a154c47105510d9627d836481ff03fc4874035865230e4620402d806a00b40cd40df807a037a1bdc0df07fa208a1bcc2b309221f8207bc0f707990dde48985070402241a16fc2df0ec62c7c109437192120f2c38b435f892e2442035c06b120d0d064818a9d0c3a0e2a19dc78b093a030a19cc1d10c7a2442035c36d06d201aa148c39b0522116217ac781093a0bd219ac55306e20ddc377432d8d7e120a195c41912ca1052050c41b011e0282100c2011225030e0618763163e1bb2049c2ef0f06024c58442cd86160c3428681a70599086e10d890c812b0254483410985960422194cc5d0ec90c8e62e87c6863f316c3e3421d8d42087218bc6a1188d0c4e304821c86231824623416f82de2da2005c16f001504860908b66861b04845b4430b8242002a17cc64707250bd632383c685df191c5b242df8c760e3216ec63b09fd030e061838c80a31a7c02841e783ce243200ac015102501d6150807483070f3c0c142d3845a1a420dfc1bf0d4d09b6159826c85a31e9c315409d813a242a0ffc1ff12150b3e4638664858b19844864269853a09a20d9c31903650aee1f08574807b0a8c01e414f8576245208cc14f0231039e073890082e305c448542bd885a245212fc25f1201089e1d78226803b09ec00e41d7911a205422f411d82c60472085c10b0d11051e0eb8b9b163e05bc54e80c30be20af45b481470f1a2d642de41d783ae1f9448141d7963e05bc09482bd058a16e431d878703ad0b160948b1f02de0b1431d878682a7243c14f8152859b1e340a342cb818613fa162cb6916ca0b6a100c1370071069e5b783cb034d02ce34f80b30cd61914100428f922a1e9c14782190e310afe09082bd80162da4286418588fa061215dc8290ccd0ae631d84ff0242002c5ac8b670a1a14742f885bc81530c5c05442af87fa2442138c90b04cf1cbc16842638dba22120e5c7e70b5106ee09782f6823304cc08c4191839612220c3c88907dd06061b4827082e319c423f410386321ffa072cc890bdd036648a8139042d024e0d7890680bb17ac61c84c280770174485803b12021dcc3b8876f0126178c48482f5120a01bc48840938a160174485869d077e240a02ec03b1202132426784c1099a12dc3b981d5121a017426e803d120d01764868267099e13343b982628077241c01d84cf099a1dcc02e89090ede0574481405d921607540e9890d007a02a406f403b85762a1c31d84ff0242002c54e89030c3a17c45b4850d01b20ae45ac85bd01ca072448481cd07962dbc0e981d5012632cc26484cf0982133425b850b0ee6241c58f86d30ee2061c3b786dd121a309401d85af187209740ae83010a5e1f1c5cd819109a631fc64b8537057a241458581510e6a06bc6a184d9195a1b3c0ef805d121a0a242a489110ac61a4202ecc890e9e05c414c8d0f03a234a42a281030302346c24c865111be050436a818b06fa0abc14983c90376083c02a86890d1a0b1402e81e2857b04e410a861f021a045215dca870c7613fc090800b153a240c2f88b690a1a036415c8b590b7a03940e48909039a024c65984c1099a142c2d989971912241c3698771030e1dbc36e8139007616bc12e815d0a5e1f1c5cd8c95032214dc27984d30d9e1d3c0ef829903a20aec10a861f05790aee15c81cd0126242426684c90ee6241c3b7815d173624341808c39184a1b7458f83cb16b22dbc0ea861d1966133c28589051616054439a81af1a8605c46878d290a8a040c0c08d1b093219440dd82bb121e126446f86d509f60a1c0a08758857b043408a42bb80aa16aa15cc90b0d3a0ae206cc9030b5a1ef448185c50a16036448440cf9202097c067840a85730e0448440938992243404981d30572004438d42b98126074c0ea890d0ee61a4448840938ede1dc448182b9099a133c2648093121a0e8c481890912161dbc25b813b057609cc48842bb8f7a166c30686a2812724343b98093073a0e5a01fc0df007e2042147c6bb051d0ae648586b3077d0aa6154852508cd0a960d18396850b0a840b480748507245428289c50db109b6295862684bf1844189403b987200ea0f3c91108fa09cc384839d071e079c183425d9872243c10e852d0e76182201dc6a1188a190a018c0df080600ec0184153921e0ef40a9425b91be1a9441480b906f1025604a850106321dfa12cc095120d08f63b58438844f08f428a848109c9088e2cd880b0e5108762908c391889084e31d837e813b174404e4197964e1e2a072c78d032e03945cc418792122d640eb81870a9607345cc42079a5e0fd4488411182161a1a04dc7710679008e48980e3041e09fc1a5809b05dd0076011801d022107fe0e6864a83e7097448141ef92161cbc24140139226126400941e1922a13ec1e8828a8377))))) (q (q (q (ReplayFast.packedGroup 6 0x1622008c037122a0c6400a890f0252241448185dd0e5e1a7c01b890f002a03940638557037a166c4868011021e1dbc3b886dd05c2038434089108023243401b891501ca243c00a8905120617740de80c7023e147c0d1872f0d3e155c0088910825308044884011920a011c0e6824b047e140400880490c92161c1998335066d031e2ee89150a02031c13e891081cb240c1338901121e0392087c293077a02d2072c905019a244200ac911002a244c481803701ca24040f085d481cb2414066890e802b24444828015121e033200ac3cb16de24140d78b0b150e0b7c4808b1f04261e0c5bb890f1206043c00a8037025224340c287c1060232cc32f830d034e0c2c287879503920b0c63a861d1a86322461c825d055614c43e586e5192a32ac36781df01ca166454e816e830b24140d78b590f0104a600a890f030a068c0e0890c802b00dc0c28903021e245427383190bba24140a8890f03461454104890d002a09cc022834b068a1a341d480e90e92161c01f81ad0352013c09441c1877a0a7c37c410f920210a433c872f08061c3c2ee869f0b36203c087880b0d3a04ec1708617100217e42d285fb0aed06160c28910814f029c05586790a25061648182671202241448780cc8253156434440178e5e1a7c0b285dd002d0326045836d0d1102de01e83b106320b4c08e86c2810b073c0f44037806e1f9448140378192240c356872f0c9a19e401b80850382053a042c129121e02dc042890c825303242ea8902816f1ab401b882907e2237c3ad80c9120a243c2e883c7030a240c397864d02ba100c33c80b70ede1eec094867d0cce243448883b309da11f413986bd001e01143f681fd0d6d06160e580c8806f03244878185006e20d40ae8902806f24444828913062a072c35683c7077a0a1c24c890302ba1eec2c586250dfa00e41b4812f01c6014c01b82ec839717544814185922203240c2883502ba240a0c2c0c9122617444878287120a1ab40c28905121e03320c2c9030e5e19342ea815d018e100c33c81a300021dbc3dd812904ee16c42c5890d07660a4c01c871104e6180c099804f007d018e48089050476054432481a30f4e018a064c9011222241448780cc809308ec0238184806f0c5414383bd120a1894024820f058e00dc0fe858680171c3c35683e70192002c02b81c1121a243c24c8287029a05743b785b082fb2414023817c82a7243c24c81528383100c12940638d5a24042ee890f0e5e155c4898499118e172c2df85f3121a198c02383b100c50666040834882e731d4161873081cb35c40728299038105be5ac828c82cb17740f7415786320ec4023847d07921924395414d921e0a4c40d82ea819b243402383b104e601bc4b78742802f005c334409587c60252046c08d16ed032606680c90e0d02560aa82a8802f005c04a89048253094c3fb411f849608ec0d181cd046903c648a861b0c320a4206ac0e90b0d034616c837080bb017463e40c1964e0cea04ecd2f040e1d7c1f98066812b05440ab8198811b0bbc24e878280a3072c1cd400b8016014448a85d107ce1f14486890f010b14a41ce8321053e0a92028c5d10016244c1f3870f0d5a1c1c0668051121a1ab4141839d0e1e0a5c2e8870702d6243c14f81a312220c541cb8273041219c4022808480a30f9c00586ad0e1e0a5c48781a3121a0a7c29483bd0df1002e38783e70016245435685d10e0e03340288912810b09e406a834a80a324542018253029d005e3388198801717441f387c50016243c486852702d20e6c488400b92260f9c201800b122a1ab43ae80cd04a6053a007c90d07920d1c107400b802e243448783e70d3e1d742e883c1013a068c4888015120a055c18c800b01e202dc481803f02ba003c15d80d1093d002e6a183e70806023434f875d019a01441e585d1078204a458f816f034e2dbc488890502ae1c3c36e800b1205005e1f384031206174408f880b0bfe18140b9814d01821ca200ac319002e0f7c00a400b8586322463a890d121e0c0461c800b0a1e309428e852d055614c448281af16160c6465984e7012a2434139890508fa1744129822f0fea0e0c35e83a50bfe021204acd7107de2ddc3ca87250dca325465586cf012a077c19c87c1053216bc0724095953a1bb45ac8780810b0214395408d8ba20f9c046824b0f8902361f3890d121e014404689050ba21c3c04a80f10d56120c0d189110023073c1698011007d025648883e7080624344878051011a174438789030f8a2434139890508fa1b740a882250d5a059406682530fea0e0c1498094844b073448281510346139c0e785010632125c119820907be01143ec803e811b140418c84030ba215f43a086710d5a1aac0cc86dd0496068c48884e704e612ac24b83050a3e145411284a100d61a241a2808d01d20dea028c3e7080617441e280510dba1ec43fa881f1205100e35486770eb90ace15985250b850c8e3c4832282b71f5c3314085810a056a1ffc56707490e4613984e700cd079e486829f03cd0286486891108fa139c139839100ce02821fdc0df07ef0ec4040834286531f2c1944035985a00d21fac78305b1056e023815a8403244c283820087e31e9c3154035862e00d21f7cb5916c50f9e397890287b701ec06f437b87be0f84408890e80832444486827300820dea1e6c3e10e11) (ReplayFast.packedGroup 6 0x3ac485800d016e0294364826a816f062c48780eb1216003405b40f580a22d8a075c18b121600dc48640b7863207ac24b83b109ce0c64040813d06aa0d3200dc9110316242c487801b07c20f7c0d1890c80a32a74060401b9222013c02888290632062c48584e70302243c486819907ee02dc1d8827304d2020c00d81850ca60f2432b844508e611e43b9836706d610c412384a10c62040a028c051122101b61a8824c80a3062c48580510a2a147c487831909ce24341fb80b7076209cc02982ff008606141e484730362044407d806c80a3014448840e78e6620841be40518316242c487826b006e2432027c913009e0f44488404f83ba240c2cd8127121e1e9c0c5890b00a214a428f8515098e071c48680e7106e04e448886dd0b9e0ec402740e7824e240c0ee87a70316242c294890d0b36071c26385150a3e243c48984fb022a043435282150dba0e14117880b009e2442028c9111226074c0d9404f801a244c24c83b7050e004c27d84e3087a03d416980a50666014402180eb01ce08e402783bb06b507ce54e8046824f244c0c5890b03c22442081c3190d0e049c08141dd9226062c4858911121e004c0ee890c83a7062c4858911121e243401bc1d503a600da0f7ca9d0595067e0cf82de83db350c27441cb81721b740c981ca830b061448641eb89ce1b5a0eec3250345074602580e6839f1abc09c41cb8c4215720e3c6af0d1506f6485816303a608a2051c0a30b9e03ba0dbc26f059106b60db806c8353182c183417987ae05e20c5c18b120a244448780cc834700340f283fa82df31f429f8c91023207740b741718a7e05c206ec0dd0c0e082a0cfc49d032d0676059810483330ec41a1418b8fca240a0c2c04305fe0b22023c0c3093a011a09acc7d026905e6234817882ff150c0ab817d84ca34620a7cd0d029d04d60a48c9107ae04d40bcc53f0d9e05c608c816f8e6e041469d84e90211059626f8d3882bb07442a0415b83a234a20abc68f0a81053e3478d288293325429a4135992a32b2094c30b0a1d047e185850c823335bc2a3410b9ade13e2084cd6f080903966b88546819735c427c40b39ae21012018c22d0061026604c891280ef2444221832b00ee04d2054c32d1215029e2e2828e802f0b8c00b408984b62452024c151009101f603182f8807b0a74054400d801a00f2037c329121d018e16f82ee80b30f3c24680a680a3244c24c815a808f04243c540418b1e07d201fc2ab0a65005e0cf819d021a062c31b4011879a2442002c005002215c44888913007e005c059800500220f6438683eb0cce1ef43dd85e50b0619bc4814017802e2414023823b122600fc35680410506004400283eb02d2081446f84ed12221d6c4be817d1219011e4808913007e010400283eb0cce1eec0ae89028083001400883d9122100fe0028011122a0f6448840318152037a002c0050fca240a005c911011e18ba002c0631222004400b8169120a002c1d3823b0c92083c002803112261ea44868159007d00c6008801702d2244400583a700c6241411d8649041e014446f890d00de01040ac83b104e606640f540059222011c0088051002e087c0b4800b074e241411d86490d5a0014481872f0062243a01fc3b1055a07ac1c3803e8063244c08c848d06a600c418d84a900fa0ad433180890a1205e2023c011002e05a4488800b074e018c482823b0c92083c02888df121a0104037815907620c740f5803f810209e2005c047122203944898011120201440658017120a05a4104821f023224340228903121e1cbc00883e5002e1ab40028287007e057402c800b06361eec2c581f281cb0394023c911002e004402340e58022014404f89010e1e053c3de87bb038e240a065c01112222414237801706f2243a04bc1750365018e04b87e7002e00441da80510d5a0a0c06587a7118e244431489030d26018a065c9110022005c3f38913120a122c48740a788da125204bc0a70022025c362890e814f1f9c48240978022014404f89110f520fc4489405180a21f944814051802e00444888905122a149c487859505620adc0ba826a808f2434142890e802f014400b8171120500861c7853a802f004402880e51206008402886ad12061cbc0088047121a12bc00b80968133038c13f823c812f1ab446387a70b990256099811480431ab439784af00422442023c04700a21ab4481872f095e2444008802101c9011e02883f1122501061d880470d5a244413985730aa2180c15380810081017e065825680a3014434f89030e1a059200bc9110022123448280950bba0554072805f02ae005c48740519222014400880e512061a7c01083be80bf1a7c397855680a32454481890d0216243c00bc59b0bba0044482815501ca11bc02382410e5e1a7c1d3849100a20a8428d8511014e005c1df81410aae15241e189bb0a0606b404b8877027621d43a3827501320e0424982fb05fa101c20781490ab2090c02f835c8217004448289150566243a053c59b0d3e0efc05386fe81cb24042ea890281c303a4231401180221f944814037807a0b4a00ac1f703c5004600a890f006e2454008890d044a2442008c91101c2243c00a8903120a00dc48a80110bba0c6427381810a02032434f872f037a155c21b817f04b211d423d824904a207b408540e19202099c48140c7861e)) (q (ReplayFast.packedGroup 6 0x6142e48b59010202740da8121055e16040d38d431a321e3461c8b1f06261c940cb82ab0dca2d8c29884690eee070c2d7816e803b24440008915003a002c1f586a5042d00764878201003a32cc0058913079e350c1328d1b07d600040208c890062308c6828b1f1612197c5b783cb0252062c5cd81c5058631d4000802116b20482010c1a70f1a0974155853107ae14fc08c8105021213a469d87370d9e11a45ac80208063000400583eb122a1a9448983d307aa243c0c5890b001a037c01b83b1070e020430185c907f201e401c812f030a1c0a00ec001122a1a9448683150742010c48783bd12260a1c005897b07a60f5424c83eb000224540c5890b053e037c00e803705ee10240978079007100860c58b9b006a03d43bb400b92220084005800105a22452005c021120a243c018800b121900c60008021122a20a446f82bc8017000418e83b1006e00c4150846d007a002a018c001122a0c741d88037105200c4079853d0c160614005403d85fe0b52005c91510521a9446f86f10015008600089150092062c4858913121e0a1c24c85f30d4a008446387a70c26085c2df8219106a045421c81331206166c310890d0dba02d4087800d029a014c1c3876a8043008401e831d0b920ec4486403d921e008448680830002245435289130316242c00683b1071e17242df8095070d0086489890f093217cc0c58001122a01246598d1b08022c2401087b3191200f41618c75187203fc32f83cb16de04a45cd8c23038a14b41558531009e2c2432f8b1f00a1013e18681a70f1a1c9437284690d9e0b0c000891304ca346c0c58b9b1a0a0f5c29f87371a76042c0828109073217dc686865d192231f43c48c41185a1ddc5ac8b62807b03fc61c82c318ea126414382651612197c000818b1736051c0f1852d16b22a7434182ab0242030c0a08531034e2d8c150878d0eee350c03784690d9e077c29f8119020a04242748d3b1a0a1cda010c90d122612642f98287000224540f1802112061a0c41a883700a60504310838905d9008601e8001122a1a94489818b1216162c01081150266037a025cd0d1a7617dc085839902120412024c0491219010648a88e1008101260c5890b00022454025882912260124463890f077a003414f8287093217cc3528613009e000448a86a505e6142436c404f85ee013c40387a70b7d013e489832f02c216fc04a40498002245402588290746010c48783bd053e0122025c9050002243c02589150d4a085a025c29f0316242c1de83a30002010c01b831504da0124102808909da19d43b881a907d101264898287093217cc17b84410039010e18a85c8808324543d982bc8063000448a818b1216243c0188081071e1a943194021922a0204010403784e62442014c9150f6620a402d40278a6205e200dc10902090006488890d121e062c4858001120a054411d80270a2a147c024847d06ea003400d80a5066608442e981e3066a063c0c6827b04de0a6c22586ef07760bb2013c911121a062c4858001120a08ec0ac890f006e003411580a505a5006e0ac82d2800f04bc221843a800324340c58007009e006c168890b039a2444013800100520f8425e4029921e0f6c48540278316001c027801b121607342db80b91206166c36e804312220b440c9804b1206006c0c58007009e02e4310859b01de1b744858529016a01040c981cd0b6e0fa4305890f122200341688501004e1eac01480a5093d00a61d88028804f240c027818b000e02e400d859b0dba064c077890b039a16dc1f4860b0a521884487800d12221404125822f014620340148221014a02ac169808b026207d4013806900ca0744089404b8d2a12f2020c71d013615842ff817a8053243c485800d039a140412580b7026204740b18029004e044c02580bb0116010205dc1e3036e038a05bc90f121601ec16940ab801a092c11080a505a604c408e8029004e038c089826f0096086a021c18b000e013c00d82d112160734280824b045206f40b381e906bd001e00d804f12220b440c5890b121e001c0b4852707362432003c90f009e02e400d818b03de240c5cd890b1a8630e405b85290a3e1454659859b01ce1b74682890d184a0c0402182b9017a02ec05f81cb0a5a13f405587a51056088c3948a89100620240f9830d01ee069c3c6872509ea001c161853307ae03ec68284690d9e055c0728105016613a469d873703c23462021c0431a32062c0f0890a800f34bc6988237089a001c0754043921e0c040c5890b009e006c05b85291206166c05c86dd1a0a039c65985150a3e30e46a181ef1736030405587a510561ca44018809184a010c15c82c3163e14b40cf830d034e1e3439284f501ee14cc1eb853f01ca041405984e91a761cdc36780fb08d103060c5890b121e013c00d80b70a52240c2cd80b90dba34140738cb30a2a147c61c8d4303de2e6c3108193016a0fa440f881d111a3224161804301ba14c41eb853f01ca041405984e91a761cdc3678469163e03dc54e80c081f7322440f85b311ce19cc3a987c90fa503de612830118720c340d3878d0e4a0c7c2d7877716b22d8a06ec301184a0ae429684f50e4a1e340d38b590241010e6978d3105820d6411b886300a60bfc02180070e5a037407e82d681d70bf419f800305ae0eb41b983bb01ed02de486818b121e) (ReplayFast.packedGroup 6 0x24344838b1f121e126420087d700560c041438b6f073e0b343c68c3904ba023438b87cb00fe0f5c29f80c5052605341b28053013103161618c890b8a32cc06b8c75184a009c062408d80720232062c5e900f21dd43678c910e6e197405185c1010634dc04981048187024c04181048183240448182711211004e486800b121e03042948013120d0306481890104e2242205fc3250a5207040588096817b02f448981e1122100fe161803e8027244c19280130e3502f6480890304e2242205dc311064630e42f440a587ae1b3c39b8157014a028c0ce40b7837e0644617814a816b046c68781d8815b34f408540ab9a7a07b2053cd3d0731029669d80ca814734ec0f6409d9a1e348a04dcd0d09c1025661783168127350c3be408b9a860392043cd430231020e6a184f081030aac0a4407f89ea14c2031c06305b501de3c182da80e31e2463f406980e2241202fc0771225016617a8906808f00e458f838b0126241c16c849d00f9010609b8499010d0076023890080330014483401592021874543801880172424005801d122a231c3528014803b2454020800b1212007448083c5039e240a020c909121e002c48a88e10d4a244402c8041120d0166482801d0f660fac2b981e680832404486800b122a240c48982610082026c02b8152808f15842c84039808e241a013cc3900dd002e0058907000a2422005c00b1211006661c84d08017245435289031202002c05389150016231c4898911120e243400c89010016168448a8903120e244c48681530772015c04d80d88033241423e87a7121e16fc01c400b9226244413289011206341454382dd120e2c7c0cf830d023e2e6c61281c5153a00ac30e809305b61e341898d1b18ea0aac0138d430016009c6a18b9b184a31d4682891116b200644838913121a2454034839d122209cc1f589031202243c0a9849900ae014c2f9809b00be0ee409c401996160064487400b9966002c01a87770402243a013c90d1222242c483891300b2009c4874069842e01a4488890f004f346c48982650586322454382dd120e2c7c0cf830d023e2e6c61281c5153a00ac48089030c3a024c16d878d062631d41558531196634141eb853f06ee1ddc01a8c2d00f21b3c39b80270e162d6403f40699736309463a8081161224444838913121a242c02c8d431a0a2d6400c890e80730c541ce8913050e126414f83bd100e00e416281ba8033244c13282c319122a1c16e8907163e067c186811f038a2a7401589011206187404982db0f1a0c4c15585311a360a1c1de8019006a30b403c807f00d1020648682c319122a1c16e8907163e067c186811f173630940e28a9d00562404481861d01260b6c3c6831318ea0aac298890b1a36244c0d7891104ca01646a18d0516b20b641b88035185a01e40e1853f0232041408484e91a761cdc02680db18f901fe483890d060208043c48b6f072a0f2c01e84b280b7169c02d407b863207540ba86c90502157a025c04b121501e664482c308d100f658f89071202240c30e803c80e732240b9401980c61ddc00c858c8083245409c804080e3240412f80e90d720d642ce81ab0c5a07ea034cc7d038601340b84065922a1e9c463882908b5007e0318b768033006400f80d280bf0c5408b405b8b3a185423b4051849e1f6a027c11d041d013664482c3027d012e0028906809304ec2144043858610ba01eca87153a00ac17a403796122a1c480861d00fa241438b8517173500ce0a8829f00aa02c412a40318a4e0f64142402b950e0d04480402792223414132804a801b34ec00640219a1e056a00ec9150f661c1200ac91511c21e8421540019222243c00080cc801b055c391400b99120b0c0134001801a007400583eb0002245446386a511be0eba006c01d120a0004006877101110036005818b1216243c010807b121a003400a83fd122100564888001122a007400583eb002a0c7446f82bc802b00ac584865f121a2d64090818b1216243c006800b004201ec2c08d190062000400e8915120a00a464482c318ea051c1808c390a5a0aac29883eb163e350c00a8cb3076200dc612824b173617240198653013a34141eb853f0232041408484e91a761cdc36784690dca1c943c685bd0d4a237c0cb83ab057a18d40da403387d610c42508915006e00a4116807300e200cc0a182e705ca0d8c35288df0112083c1d5867500fe0134208402b9612197c4868b590242062c485890f001a002c010807b0b02346463a8001028e0c0400e8c390a5a0aac58f8d43002a32cc1d88037005232245cd816b02c600ac02683870ca60b1468285c9013a06d40288a9d0b7a2d8c376878d01a216bc037813480632444010890500160fac21884a10316242c125890f0312007448683b10002245401b807b12061a9446f80b9040a022415e86f30de20fb433a85db0a7a01340c281070c5e01ac0d8812d0056066c18480570ea90056488890f004224341d88043003a241400583eb0316242c1368431094202b448681c10a461464000891506c20c541d8824b11be02e41028089057a0b3c1f686750a7a0dac03581b1018a0c2400a820300be0bf2010c2c3121e31d400e800b07d62c2432f8905000224540c58b9b0d4a237c37984591222341427681810052022464480ed0cea01344868c25028e0c0401b83b1059e))) (q (q (ReplayFast.packedGroup 6 0xc0448580211202240c30e8a9d150e0b7401c830d1616018c08f8b9b0f1a072400a852919660b0c644821d004e31d43f1803b012a1b9403c86cf03be017c32e8c910eea30e43bc40279202240c30e8a9d150e0b7401c830d1616018c08f8b9b0f1a072410e8905120e242c0a8890d121e0c04488802103c2346400a85291966145428f82c31912002c0738c390f9601fc013803b0ef20c8c03c86cf03be14fc04581050166028c6828736804f241448085c5001634bc698863910ca219c431844d0256203c04681010bd9008658589051202240c30e8a9d17362a1c4838b1f035e16344858b9b12220054294890f0076002c168895d07963414644890d060231d461c87790eea324448189010c3a2a7454382dd00720c3458580630f1a009c03c811f039208740408cb30d9e077c269802102fa00fa010ccb31206240430e8a9d150e0b7401c830d1616018c3c68c75004e01e43678c89023e072410e808103be0b0c486830118721de43ba8c910cba05744828907035e2c7c61284d300e6008404280a31a32020c020810516de024c69b8b59016900ee4828907035e2c7c58589011206187454e8a8716b2064200fc2dd00720c3403b849d00c5005648089030c3a2a7454382dd00720c3401d8b0900c6047c5cd878d03920f2c485891109ce00543cd8b6f003e1c5c10e890d121e027c659819506020b0c6448b5900b212cc04a807f1a0a00f200ac901120600ec005801501722444486890f0796242c41482d1028a1b744838431094200dc02684fb1a32013c028404d801620a400a80b91202240c0a286dd086212844868911120e243c030890b009a017468c8097050e03b4151805505d6094c2d8405d921a242c4878911009a00ec1e5803700a1013e03084e7053e1c6c1788141009d00de4818a9d16b200da028c00b002a24044818d0519660b4463a890d121e0c045cd861d153a2a1c16e8039061a00ec58480630f1a30e461287250dca01e43678737023e072412e82c319121f8c1eb8911163e17a43ba8c910cba00fc2e084d3003234dc6978d3110ca113c07c8b590321013614f81c10162028201dcd05120e06bc5438a9d1202240c30e803905ba0c3458f802b00ee047c5cd878d03920f2c485891109ce00ec3cd8b6f0eda1c5c10e890d121e027c6598301058632245ac80590966025403f803d87ae30e43bc832300f21b3c033865d192201c4269403b9206243c488803b1a32243423e890b044e002c00a80b900c2139c139830107962e6c480882905a2051436e843109423414008871b196600f45b785011216241c0288151063207fc125806b02ee1a240f881a0807b31d448381af150e2a7448089030c3a00e416e830d163e00ac03b878d187230941618c89023e072412e87e307ae1db438b85e90eea324401f84d309662d6401e40159202240c30e8a9d150e0b7401c830d1616018c08f8b9b0f1a07244828907035e2c7c2c6821d1216243c48884e7121a0c041618c89079600543cd809f16de32cc25a809500fe34141eb804d064601e436780670cba324403884d2809b241448381af163e2c2c48089030c3a2a745cd8a8716b202da00ac905120e06bc4858151163e240c48789110076346448682271616139c1e58b9b00160b4402e84c10a0213dc277823116de0bf425a8c75121a0c0448089030c3a2a7454382dd00720c3458580630f1a24140d7858d012a1b9403c811f039208741618c890fc630e43bc8775192201340ef806d196602145ac801480bb240c482800b05a231d44878911007634646828c39121a242c4828907014a32cc48089030c3a2a7454382dd00720c345858063023e2e6c3c681c9035e2c7c2c6821d058632243f183d716b20644612877909a6017426b802280db0a7c1de806d05e1029614f8033014301ec043409f853e070405780b100f61c8201dc90d08fa01842738273063224042e2890b001602fc04b828707a206cc0f0841d00760b44483849900aa05343fc8549001d026612381a0808b0914022408780c20c6429481c10a9e1782042cd05007d006e042814f1a3205fc132801a801b346404d8265001900961ce85490049017e02f8910810b1e8c2a18087020a042434c80aa80bf341402f406187be0cc413440418a02241c1258151091e0f4414381370082031c04280610e01017e0a7817f0116017c082406792223414033401b810e028c00d408d9202202c407825f048a0352033c14f02fe022c0dc805f8166028c05582651a321702021c7250bd2004a011c2c30cba1704644806f09aa01e426d877b02ca008a01fc2c30cba17046448c7500e601bc26a816500f21dec011c7370033150c05580c280270c8c3ba803f00860292005c0bd0016004c04f8903122624344808907121209c448883e502da025a009c00b0632244c27d80190182004c05e8901120617144868907121e126419282871222139c13983d1071a15343eb82a300aa00ec0a686930ff215240a080670045006605e800b0976131425884c7003202f40098903120217143668773121e0a242a4881f0d5e076c005890d1222242402f827307920e440a283070142078c34b8303120a15fc322866d0e3a038200cc0131202242400c8b9b0796244c48882651a0a0b0c644800b017a131c26284bb19662a1c16e89030c3a2a7401c830d1a36) (ReplayFast.packedGroup 5 0x240c2d9881f11ce1714485890d00360a54012858507920e444878357002a241c145869702a2154c1f5833d0862015c25080168027207c48085c5121a0c9c18e81e5045a0dfc2b1400f8016001c01483191a0a244448089030c3a2a7454382dd00720c345858063023e2e6c3c681c9120a16cc40f85c5121624344878c3904ba0c0400d81e1002a346465981db184a31d43928907163e05440d7858d0bd2004c6978d3110ca1144433800f0256152406780688037243c00580290632243423e8273044e240c40f89010b8a0b443d982e90792003c1b583670fda048c3cc8907088e02440a88098802b14a404f40078016240c07389010b8a001c48a88290d4a237c0a28911040a112437986f1118a1eec00a871d0112064c2b0818701e2006200ac007122a002c41486a511be244437886f308920b446828b9b1216241c58f890f121a0c0463a82c319122404481861d153a2a1c16e8039061a2c2c031878d023e072448281af0b1a08743f181510b8a309401a80790386005465986cf00361974648877507262d640c8401987fe097a00ac90d120a11f4139839d053e0bc43f480450f3d001e48089030c3a2a741e58b9b150e001c38b8b59008d001e4838903002a242c2948021003231d44868007121e0c0465982c319122a1c16e8a9d1202187401c830d023e2e6c61281c5163e00ac00f878d062602ec3f180790d9e077c02f865d19221dd461c85e88033002c05c89010b8a202c00e8222800f002c01080b91222139c48682731216005429483191202240c1e58829028a243c36e8431112e009c01b890306320054485852912222434010890f1202002c0a2882901721b742188cb305a231d41808c2518722e6c5438a9d0c3a241c58f802b003e1e3439286e500f21b3c68282c319120b7401c830d023e071429687e307ae128425d84c50a2a147c1e585e90eea324432e814f02fe006468c82650146020c08280931a6e026c03984d30966008c1438907000e032412581370b12069418781e3005e00b421e843f123e014c0d6402396de2d6402c4019921600542948cb300160b4463a890d1222243c1808901120600846128c3917362a1c54e861d04e6241c58f802b003e1e3439286e500f21b3c0a28d05058632242f48775192219740a7831909ce20a405c86dd0862225c0138b0905ba00e4186811f038a14b43f183d70046170426980191a6e34bc6988865089e03e45ac8190804f002c05c8901028a1b7426286a505a21c7407385c5121a11f4209808f024a003c2a483850ff2229440e81d7069d008648089030c3a2a741e58b9b150e2c2c010871716b201f2010c90d121e)) (q (ReplayFast.packedGroup 4 0x243c46f890500ca31d464482c3150e0b7454e89030c3a00e41868b590b7a0afc1e58b0b00fa1e540e4825d0fc6341461c8907000a2e6c0ca81af000e01bc03c81c3121a000c150891106a6057c180818300ea34641ee871b19661b3c39b8b1f03221de43ba8c910cba004c03984d2801b053c0068010802b23140eb4011813a150c05680110209004e2a1809d015a06e4008c109014e34140b240098006241c4848005121624344888031121d000e0018908800f0fd41b840038006001c3f28902800f000c00a80191222002c014890d120a11f4487827309ce004400d86770cf2240c2068901120e1a7c00580290ba2243413880170012004c019829f00f6001c043401b9202000c38787f31205006648083c50ede0124481401783f20a5200ac003000a241a007c0191201001e4818357103e0dfc1e44003800e2444485801b03c22c7c68c89011206187454e8a8705ba00e418680171612018c08f8b9b0f1a0724005802906323414273800f0172207c1e285c5121a0a540128c750b0a0f241c8836f036a016c2c6890f000608741808015184a30e46598042803724344888901000e0f14005800f01721b74481881f00521714485882905a21ecc36684310d96241c48784a1009d005e005800700520c6448884e712020f1400780b90dba) (q (ReplayFast.packedGroup 3 0x24042e8870f0d3e02a2004c9050fca240a002c0050052002a000c001120d001e0058007121200a4002400780062444486890f0062241a002c90312120014480871d001600244888915028a1a9446f85c51052005404480e7017219d410686f10eb61584007861b0c3203c42da889704c5001648680031212002c00489111a0a245435283cb11be24040258a8705ba2a74481861d00720c345ac85bd057e243c1808c39191224145858065032a01f463a87950586072412e87e3120e00140d78b9b000e01bc03c81c3002214ac65986cf163e06443bc877519221974006807309a500464808009122a242402586a50016) (ReplayFast.packedGroup 1 0x9090002243c00180071215000e00280030012149c0054009800600244838155121a00141cd89108017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800500000804000000000000000000000a000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800500000804000000000000000000000a000000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800500000804000000000000000000000a000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 85, 87, 174, 183, 204, 206, 219, 228, 235, 250] 0x40008100800500000804000000000000000000000a000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
